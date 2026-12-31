# 宏系统与信任模型

对应代码：`kernel/macro.py`、`kernel/theory.py`（宏注册）、`core/macro/registry.py`、`core/macro/simp.py`、`core/macro/z3.py`、`core/verify.py`。

宏（Macro）把常用的多步原语推导封装成单条证明步骤。

## 1. 为什么需要宏

原始推理规则（15 条原语）是逻辑根基，但直接手写极其冗长。例如用已证定理 `conj_i`（`A ⟶ B ⟶ A ∧ B`）推导 `A ∧ B`，需要取定理、匹配、替换、两次 `implies_elim`，共 4 步原语。

宏把这类模式封装为一步：在 `export` 后的线性证明中只占一条 `ProofItem`，在校验时再按需展开为完整原语流。这既保持证明文件紧凑，又不放弃独立校验。

## 2. `Macro` 基类（`kernel/macro.py`）

```python
class Macro:
    name = None        # 注册名，由 register_macro 填入（level-0 oracle 用于 oracle_thm 标签）
    level = None       # 信任级别（见 §4）
    sig = None         # 参数签名
    limit = None       # 可用性闸门定理名（子类可选设置，见 §5）

    def eval(self, args, prevs) -> Thm:
        """直接求值：返回宏的结果定理（不产生证明）。"""

    def get_proof_term(self, args, prevs) -> ProofTerm:
        """展开：返回完整的证明项。"""

    def expand(self, prefix, args, prevs) -> Proof:
        """展开为线性证明（默认：调 get_proof_term 后 export）。"""
```

`eval` 的默认实现把 `prevs` 包成 `ProofTerm.sorry`，再调 `get_proof_term` 取 `.th`，所以普通宏只需实现 `get_proof_term`（且仓库不变量测试 `core/tests/test_macro_invariant.py` 约束普通宏不要擅自覆盖 `eval`）。

`expand` 的默认实现把 `prevs` 包成 `ProofTerm.atom`，调 `get_proof_term` 后 `export(prefix)`。

## 3. 宏的两种校验方式

| 方式 | 行为 | 信任度 |
|---|---|---|
| **展开（expand）** | 用 `get_proof_term` 展开为原语流再重放 | 最高（宏实现有 bug 会在重放时暴露） |
| **求值（eval）** | 直接调 `eval` 算出结论，产出 `oracle` 假设行 | 依赖实现/外部求解器正确性 |

## 4. 信任级别（`level`）

| `level` | 含义 | 行为 |
|---|---|---|
| `None`（未指定） | 永远展开 | 每次校验都展开（如 `auto_close` 展开为 `reference` + 可选替换） |
| `0` | oracle / 不可展开 | 只调 `eval`，结果通过 `oracle_thm` 以 `oracle` 假设行进入扁平流；**必须**在 `trust` 集中具名放行，否则硬失败 |
| `1` | 标准宏 | 有完整 `get_proof_term`，验证时展开为原语流 |
| `10` | 领域计算 | 有 `get_proof_term`，通常依赖某个 `limit` 定理存在 |

`core/verify.py::verify(prf, rpt=None, *, no_gaps=False, trust=frozenset(), ...)` 是唯一的校验入口：
- `level == 0` 的宏（如 `z3`、`nat_eval`、`int_eval`、`real_eval`、`real_norm`、`sympy`）不展开，`rule in trust` 才允许求值并落一条 `oracle` 行；
- 其余宏（`level` 为 `None`、`1`、`10`）一律经 `get_proof_term` 展开为临时扁平原语流（不改写原证明行），交给 `kernel/replay.py` 独立重放；
- `no_gaps=True` 时遇到 `sorry` 直接拒绝。

没有旧的 `check_level=N` 开关。基础库验证通过 `core/verify.py::COMPUTATION_ORACLES`（11 个计算 oracle：`nat_eval`、`int_eval`、`int_const_ineq`、`real_eval`、`real_norm`、`real_const_eq`、`real_compare`、`real_const_ineq`、`real_eq_comparison`、`sympy`、`z3`）统一传递默认放行集；`validate_library.py` 和后端 IDE 共用这一口径。

## 5. `limit` 字段

`limit` 是一个定理名。`has_macro(name)` 除了检查宏已注册，还检查 `macro.limit is None or thy.has_theorem(macro.limit)`。

这用于领域宏依赖特定定理存在的场景。例如 `nat_norm` 的 `limit = 'nat_nat_power_def_1'`，`int_norm` 的 `limit = 'int_mul_1_l'`，`real_norm` 的 `limit = 'real_neg_0'`，只有相应定理已加载时才可用。

## 6. 宏的注册

```python
from kernel.theory import register_macro

@register_macro('my_macro')
class my_macro(Macro):
    def __init__(self):
        self.level = 1
        self.sig = Term
        self.limit = None

    def get_proof_term(self, args, pts):
        # args: 宏参数; pts: 输入证明项列表
        ...
        return pt  # ProofTerm
```

- `register_macro(name)` 把 `Macro` 实例存入 `theory.global_macros` 并设置 `macro.name = name`。
- **幂等**：重复注册同一名字是 no-op（支持理论重载）。
- 注册时不检查 `limit`，只在 `has_macro` 时检查。

## 7. `ProofTerm` 如何调用宏

`ProofTerm(rule, args, prevs, th)` 构造时：
1. 若 `rule` 是 `atom` / `sorry` / `variable` / `theorem` 或在 `primitive_deriv` 中，走对应路径。
2. 否则查 `theory.get_macro(rule)`：若 `th` 已提供则直接使用；若未提供则通过 `eval_macro`（调用 `macro.eval`）算出 `th`。

`ProofTerm` 构造阶段总是先算出 `th` 供后续步骤引用；展开校验发生在 `core/verify.py::verify` 阶段。

## 8. 核心宏目录

`core/macro/registry.py` 末尾用 `theory.global_macros.update({...})` 一次性登记全部 **29** 个领域无关宏：

| 宏名 | `sig` | `level` | 功能 |
|---|---|---|---|
| `intros` | `List[Term]` | `1` | 引入变量、假设与存在消除 |
| `resolve_theorem` | `Tuple[str, Term]` | `1` | 用否定形定理（`~A` / `A⟶false` / `A=false`）+ 事实 `A` 证任意目标 |
| `beta_norm` | `None` | `1` | β 归一化 |
| `apply_theorem` | `str` | `1` | 应用定理（自动匹配实例化） |
| `apply_theorem_for` | `Tuple[str, Inst]` | `1` | 应用定理（显式实例化） |
| `apply_theorem_inst` | `Tuple[str, Inst]` | `1` | 按给定 `Inst` 实例化定理（`accept` 回退使用） |
| `accept` | `Tuple[str, Inst, List[Term]]` | `1` | 用定理直接闭合目标（结论匹配、前提由假设满足） |
| `simp` | `Term` | `1` | `hint_rewrite` 无前提定理定点重写 + β 归一 |
| `unfold` / `unfold_sym` | `Tuple[str, Term]` | `1` | 展开 / 折叠定义（`top_conv` + β） |
| `rewrite_goal` / `rewrite_goal_sym` | `Tuple[str, Term]` | `1` | 用定理正向 / 反向重写目标 |
| `rewrite_goal_loc` / `rewrite_goal_loc_sym` | `Tuple[str, str, Term]` | `1` | 在目标指定 `loc` 位置重写（支持条件 `prevs`） |
| `rewrite_goal_with_prev` / `rewrite_goal_with_prev_sym` | `Term` | `1` | 用已有事实正向 / 反向重写目标 |
| `rewrite_fact` / `rewrite_fact_sym` | `str` | `1` | 用定理正向 / 反向重写事实 |
| `rewrite_fact_loc` / `rewrite_fact_loc_sym` | `Tuple[str, str]` | `1` | 在事实指定 `loc` 位置重写 |
| `rewrite_fact_with_prev` | `None` | `1` | 用一个事实重写另一个事实 |
| `apply_induct` | `Tuple[str, Term, Term]` | `1` | 应用归纳原理 |
| `apply_fact` | `None` | `1` | 前向应用 `∀`/`⟶` 事实 |
| `apply_fact_for` | `List[Term]` | `1` | 前向应用（显式实例化） |
| `forall_elim_gen` | `Term` | `1` | 通用全称消除 |
| `eq_apply` | `Term` | `1` | 对函数等式事实两边同时应用参数 |
| `eq_abs` | `None` | `1` | 把 `!x. A x = B x` 抽象为 `(%x. A x) = (%x. B x)` |
| `trivial` | `Term` | `1` | 目标已在蕴含假设链中时直接闭合 |
| `auto_close` | `None` | `None` | 显式自动闭合行（展开为 `reference` + 可选 `subst_type`/`substitution`） |

其余常用宏：
- `auto`（`core/auto.py`，`level=1`）：`norm` + `solve` + `simp_sweep` 不动点闭环（上限 10 轮）。
- `z3`（`core/macro/z3.py`，`level=0` oracle）：通过 `Z3Backend` 注入槽调用求解器，避免 `core/macro` 直接 import `solvers/`。
- `theories/logic/macro.py`：`imp_conj`、`imp_disj`、`resolution`（`level=1`，`limit='resolution_right'`）。
- `theories/{nat,integer,real,function,expr}/macro.py`：`nat_norm`（`level=10`）、`int_norm`（`level=10`）、`real_norm`（`level=0` oracle）、`nat_const_ineq` / `nat_const_less` / `nat_const_less_eq`（`level=10`）、`nat_eval` / `int_eval` / `int_const_ineq` / `real_eval` / `real_compare` / `real_const_eq` / `real_const_ineq` / `real_eq_comparison`（`level=0` oracle）、`fun_upd_eval` / `prove_avalI`（`level=10`）等。
- `imperative/imp.py`：`eval_Sem`（`level=10`）、`vcg`（`level=10`）。

## 9. `apply_theorem` 流程

`apply_theorem` 的 `get_proof_term` 流程：

1. 取定理 `th = theory.get_theorem(name)`。
2. 分解 `th.prop` 为 `(As, C)`（假设列表与结论）。
3. 对 `prevs` 与 `As` 做一阶匹配，得到 `inst`。
4. 检查所有类型变量已实例化。
5. `pt = ProofTerm.theorem(name).subst_type(inst.tyinst).substitution(inst)`。
6. 若定理非一阶模式，对 `pt` 做 `beta_norm`。
7. `pt.implies_elim(*pts)` 消除假设。
8. 对剩余未匹配的 schematic 变量做 `forall_intr`。

`apply_theorem_for` 多接受一个 `Inst`，用于自动匹配不足时显式提供实例化。`core.logic.apply_theorem(th_name, *pts, concl=None, inst=None)` 是包装函数：无 `concl`/`inst` 时调 `apply_theorem` 宏，否则调 `apply_theorem_for`。

## 10. `rewrite_goal` 流程

`rewrite_goal_macro` 的 `get_proof_term` 流程：

1. 取等式定理 `eq_pt = ProofTerm.theorem(name)`。
2. 若 `len(pts) == len(eq_pt.assums)`，全部 `pts` 用作条件 `conds`；否则 `len(pts) == len(eq_pt.assums) + 1`，`pts[1:]` 用作 `conds`、`pts[0]` 为原目标。
3. 用 `rewr_conv(eq_pt, sym=self.sym, conds=...)` 构造转换，再组合 `cv = then_conv(top_sweep_conv(rewr_cv), beta_norm_conv())`。
4. `pt = cv.get_proof_term(goal)` 得到 `goal = new_goal`，再 `pt = pt.symmetric()` 得到 `new_goal = goal`。
5. 若 `new_goal` 已是自反等式（`t = t`），用 `pt.equal_elim(refl(t))` 直接闭合；否则用 `pt.equal_elim(pts[0])` 接回原目标缺口。

## 11. 编写宏的范式

```python
@register_macro('my_macro')
class my_macro(Macro):
    def __init__(self):
        self.level = 1           # 可展开验证
        self.sig = Term          # 参数类型
        self.limit = None

    def get_proof_term(self, args, pts):
        # 必须返回合法的 ProofTerm
        ...
```

要点：
- `get_proof_term` 是核心，返回值必须能导出为合法原语流。
- 普通宏不要自定义 `eval`（走基类默认实现，保证求值与展开一致）。
- `sig` 用于参数签名校验与序列化。
- 宏内部可调用其他宏，但不得 import `tactic`（由 `core/tests/test_import_direction.py` 检查）。

## 12. 与 HOL Light 的对比

HOL Light 没有独立宏层：
- HOL Light 的“证明”是 OCaml 运行时的函数调用序列，不默认序列化为可重验对象。
- pyHOL 引入宏、`level` 和扁平化展开，目的是让线性证明足够短、支持序列化存储和独立重放，并服务于 Web IDE 的单步交互。

## 13. 信任模型小结

- **普通/领域宏（`level` 为 `None`/`1`/`10`）**：校验时全部展开为 15 条原语 + 已有定理，宏实现本身不在 TCB 内。
- **oracle（`level == 0`）**：`z3`、`sympy`、数值求值及 `real_norm` 等不可展开，必须在 `trust` 集合中具名放行并记入信任报告 `rpt.oracles`。
- **定义与公理**：`fun` 与 `datatype` 在加载期经 `core/defcheck.py` 做结构递归/严格正性检查，并由 `core/datgen.py`、`core/fungen.py` 在支持范围内从良基递归推导等式；超出当前展开范围或显式声明的 `axiom` 通过 `mk_axiom` / `Thm.axiom` 装载，并记入信任报告 `rpt.axioms`。

---

**下一章**：[`04_conv_matcher.md`](04_conv_matcher.md) — 转换与匹配。
