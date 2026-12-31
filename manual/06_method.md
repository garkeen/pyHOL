# 方法层与证明状态

对应代码：`core/method.py`（`Method` 基类、注册表与元数据）、`method/methods/core.py`（`ProofState` 与核心方法）、`method/methods/z3.py`（`z3`）、`method/stable_state.py`（`StableProofState`）。

方法（Method）是面向用户与 IDE 的接口，每条 `.pyhol` 证明步骤调用的就是一个方法。方法本身不引入逻辑规则，只把策略/宏封装成带参数、搜索建议与显示文本的操作。

## 1. `Method` 基类与元数据（`core/method.py`）

```python
class Method:
    list_params = set()     # 逗号分隔变长列表参数（类属性）
    priority = 100          # 面板排序权重，越小越靠前
    directions = ('backward',)  # 'backward' / 'forward' / 两者兼有
    is_auto = False         # 是否为自动/计算方法
    inst_params = False     # 是否支持 param_* 显式实例化参数
    description = ''        # 悬停说明

    def search(self, state: ProofState, id, prevs):
        """搜索该步可用的参数建议。"""

    def apply(self, state: ProofState, id, data, prevs):
        """执行操作，更新 proof state。"""

    def display_step(self, state: ProofState, data):
        """返回这一步的可读描述。"""
```

`core/method.py` 位于 `core/` 而非 `method/`，是为了让 `theories/*/method.py` 与 `imperative/imp.py` 直接向 `global_methods` 注册，而不反向依赖 `method/`。`get_method_meta()` 汇总当前理论可用方法的 `sig`、`list_params`、`directions`、`params`（`param_specs`）、`inst_params`、`is_auto`、`priority`、`description`，下发给前端渲染平铺策略面板。

## 2. `ProofState` 与 `StableProofState`

```python
class ProofState:
    vars: List[Var]       # 上下文变量
    prf: Proof            # 线性证明
    rpt: ProofReport      # 校验报告
    trust: frozenset      # 会话 oracle 信任集（默认空）
```

### 2.1 `StableProofState`（`method/stable_state.py`）

`StableProofState` 包装 `ProofState`：
- 稳定 ID（`#[N]`，int）通过 `th → sid` 映射追踪，不随插入/删除漂移。
- goal 转为 fact 时稳定 ID 不变。
- `apply_method_dict(step)`：接受带稳定 ID 的步骤字典，按依赖规则（`ItemID.can_depend_on`）校验后翻译为位置 ID 调用底层 `ProofState`。
- 位置 ID 操作（`add_line_before`、`remove_line`、`replace_id`）仅在内部使用，不暴露给外部 API。

### 2.2 `apply_tactic` 流程

`state.apply_tactic(id, tactic, args, prevs)`：
1. 取当前 `sorry` 行的目标 `cur_item.th`。
2. `pt = tactic.get_proof_term(args=args, prevs=[ProofTerm.atom(id, cur_item.th)] + prevs)`（goal 作为 `prevs[0]`）。
3. 调用 `_finish_backward(id, pt)`：
   - 若 `pt.rule == 'atom'` 且能证明目标，目标行改写为可见 `auto_close` 行（`prevs=[fact_id]`）。
   - 否则 `pt.export(prefix=id, subproof=False)` 插入新行（最后一条覆盖原 goal 行）。
4. `state.verify(compute_only=True)` 增量校验（带 `_verify_dirty` 结果缓存；完整独立重放另走 `verify()`）。
5. 对新 `sorry` 行尝试 `_find_and_close`（匹配先行行则落可见 `auto_close` 行）及 `trivial`（成功则落可见 `trivial` 行）。

## 3. 四种分发模式

### 模式 A：策略路径（向后推理）
```
method.apply → state.apply_tactic(tactic) → tactic.get_proof_term → ProofTerm
```
典型：`rule`、`resolve`、`apply_prev`、`accept`、`cases`、`type_cases`、`rewrite`（goal 模式）、`inst`（goal 模式）、`induct`、`refl`、`eq_intro`、`trans`、`unfold`、`beta`、`simp`、`assumption`、`vcg`。

### 模式 B：受检宏调用（领域计算与 oracle）
```
method.apply → state.apply_macro(id, name, args, prevs) → 宏注册表/limit 检查 → ProofTerm
```
宏一律走 `apply_macro`（无 `MacroTactic` 逃生门），展开结果经 `verify` 校验。典型：`auto`、`norm`、`z3`（`method/methods/z3.py`，level-0 oracle 自我授权）、`nat_norm`、`real_norm`、`int_norm`、`nat_const_ineq`、`nat_const_less`、`nat_const_less_eq`、`eval_Sem`、`prove_avalI`。

### 模式 C：正向策略路径（向前推理）
```
method.apply → state.apply_forward(id, ftac, args, prevs)
            （或直接调用正向策略 + add_line_before/set_line）
```
正向方法不走 `apply_tactic`（不需要 `sorry` 目标），而是推导后在 `id` 前插入可见事实行。`rewrite` 的 fact 模式已使用受检入口 `state.apply_forward`；`forward`、`inst`（fact）、`rewrite_fact_with_prev`、`eq_apply`、`eq_abs` 仍直接调用 `add_line_before` + `set_line`（随后 `verify(compute_only=True)`）。

### 模式 D：直接操作
```
method.apply → 直接重排/插入结构行或 subproof 行，随后 verify(compute_only=True)
```
典型：`cut`、`var`、`elim`、`intro`。其中 `intro` 用 `tactic.intros().get_proof_term(...)` 得到证明项后，把目标行直接改写为 `subproof` 行（`cur_item.rule = "subproof"; cur_item.subproof = pt.export(prefix=id)`），再对子目标做显式自动闭合。

> **行不可变约束**：`thin` / `sym` / `revert_intro` / `drule` 等改写已有行的旧方法已删除。fact 与 goal 一旦生成不可改写：向后推理用证明项展开覆盖 goal 行、以新 `sorry` 行产生子目标；正向推理只插入新事实行。

## 4. 方法目录（共 35 个）

方法来自 `method/methods/core.py`、`method/methods/z3.py`、`imperative/imp.py` 及预加载的领域包。`rewrite` 与 `inst` 是**双模式**方法，由状态形状推断模式（显式 `target`/`source` 标记可覆盖）：
- 目标行是缺口 → goal 模式；否则 fact 模式。
- 带 `theorem` 参数 → 定理来源；否则用选中的事实。
- 对缺口位置做 fact 改写须显式传 `target='fact'`。

### 4.1 逻辑与结构方法

| 方法 | `priority` | 参数 | 分发 | 说明 |
|---|---|---|---|---|
| `cut` | 10 | `[cut_goal]` | D | 插入中间目标（`have`） |
| `rewrite` | 10 | `[theorem, sym]` + 可选 `loc` | A / C | 双模式：goal 与 fact 均支持 `loc`（`""`/`"0"`/`"1"`/`"b"`）；无 `theorem` 时用选中事实重写 |
| `forward` | 15 | `[theorem]` | C | 正向推新事实：带 `theorem` 为定理模式，不带为 fact-on-facts 模式 |
| `elim` | 20 | `[names]` | D | 消除存在量词事实（引入新变量 + 假设） |
| `rule` | 20 | `[theorem]` | A | 向后应用定理分解目标（尾匹配，未匹配前提变子目标）；不闭合未 `intro` 的蕴含目标 |
| `intro` | 30 | `[names]` | D | 引入变量与假设（`names` 为逗号分隔列表），写为 `subproof` 行 |
| `var` | 30 | `[name, type]` | D | 声明新变量 |
| `inst` | 40 | `[s]` | A / C | 双模式：goal 模式用见证实例化存在目标，fact 模式实例化全称事实 |
| `apply_prev` | 50 | `[]` | A | 向后应用已有事实（可带 `param_*` 实例化） |
| `eq_apply` | 50 | `[s]` | C | 对函数等式事实两边同时应用参数 `s` |
| `cases` | 60 | `[case]` | A | 布尔分情况 `A⟶C` 与 `¬A⟶C`（默认 `classical_cases`） |
| `eq_abs` | 60 | `[]` | C | 由 `!x. A x = B x` 推导 `(%x. A x) = (%x. B x)` |
| `induct` | 70 | `[theorem, var]` | A | 结构归纳 |
| `type_cases` | 80 | `[case]` | A | 数据类型分情况：使用 `<tyname>_cases`，每个构造子一个分支（无归纳假设） |
| `resolve` | 90 | `[theorem]` | A | 消解（`~A` / `A=false` / `A⟶false` + 事实 `A` → 任意目标） |
| `trans` | 95 | `[s]` | A | 传递性：证 `s = t` 时指定中间项 `u`，拆 `s = u` 与 `u = t`；自反一侧自动跳过 |
| `refl` | 100 | `[]` | A | 证明 `t = t` |
| `accept` | 105 | `[theorem]` | A | 直接用定理闭合，无子目标；对未 `intro` 的蕴含目标走 C6 整条命题回退 |
| `unfold` | 110 | `[theorem, sym]` | A | 展开定义（`top_conv` + β）；`sym='true'` 即折叠 |
| `eq_intro` | 120 | `[]` | A | 证明 `A = B`（拆为两个方向） |
| `assumption` | 130 | `[]` | A | 用自身假设关闭目标 |

### 4.2 自动化与领域方法

| 方法 | `priority` | 分发 | 说明 |
|---|---|---|---|
| `auto` | 10 | B | 关门：`auto_macro`（level 1）经 `apply_macro` 单行记录，成功零 gap；内置 `simp_sweep` 子程序 |
| `simp` | 20 | A | 全体 `hint_rewrite` 无前提定理定点迭代重写 + β 归一，must-change |
| `z3` | 30 | B | Z3 SMT 求解器（level-0 oracle 宏，经 `apply_macro` 自我授权落 `oracle` 行） |
| `norm` | 40 | B | 归一化：按目标类型经 `norm_registry` 分发到 `nat_norm` / `real_norm` / `int_norm` |
| `beta` | 50 | A | 对目标做 β 归一化（走 `rewrite_goal_with_conv(beta_norm_conv())`），must-change |
| `eval_Sem` | 80 | B | 命令式程序小步语义 `Sem com st st2`（`limit='sem_assign_v'`） |
| `int_norm` | 80 | B | 整数归一化（`limit='int_mul_1_l'`） |
| `nat_const_ineq` | 80 | B | 自然数常量不等式（`limit='bit1_neq_one'`） |
| `nat_const_less` | 80 | B | 自然数常量小于比较（`limit='bit1_neq_one'`） |
| `nat_const_less_eq` | 80 | B | 自然数常量小于等于比较（`limit='bit1_neq_one'`） |
| `nat_norm` | 80 | B | 自然数归一化（`limit='nat_nat_power_def_1'`） |
| `prove_avalI` | 80 | B | 数组访问求值（`limit='aval_i_times'`） |
| `real_norm` | 80 | B | 实数归一化（level-0 oracle，`limit='real_neg_0'`） |
| `vcg` | 100 | A | Hoare 逻辑 VCG：分解 `Valid P c Q` 为验证条件（`limit='while_rule'`） |

## 5. 属性系统

方法依据定理属性决定搜索候选：

| 属性 | 作用 | 使用者 |
|---|---|---|
| `hint_rewrite` | 可用于重写 | `simp`, `rewrite` |
| `hint_rewrite_sym` | 可反向重写 | `rewrite(sym=true)` |
| `hint_backward` | 向后推理搜索 | `rule` |
| `hint_backward1` | 需 ≥1 个事实的向后推理 | `rule` |
| `hint_forward` | 向前推理搜索 | `forward` |
| `hint_resolve` | 消解搜索 | `resolve` |
| `var_induct` | 归纳原理 | `induct` |

在 `.pyhol` 中，`fun` 的每条规则自动带 `hint_rewrite`，`def.pred`（归纳谓词）的规则带 `hint_backward`，`datatype` 的归纳定理带 `var_induct`。

## 6. `.pyhol` step 格式

`syntax/pyhol.py` 仅解析与导出稳定 `#[N]` ID 格式（旧 `0: method` 位置兼容已移除）：

```
[← |→ ] method_name [positional_args] [key=value ...] goal=N [facts=[N,...]]
  #[N] proposition          # 派生注解（replay 不验证命题文本）
```

| 部分 | 说明 | 示例 |
|---|---|---|
| `←` / `→` | 方向标注 | `←`（逆向，消耗 goal），`→`（正向，消耗 fact） |
| `method_name` | 方法名 | `rule` |
| `positional_args` | 位置参数 | `conj_i` |
| `goal=N` | 操作的 goal / fact 稳定 ID | `goal=0`, `goal=3` |
| `facts=[N,...]` | 引用事实的稳定 ID | `facts=[3]`, `facts=[1,2]` |
| `#[N]` | 派生 item 注解 | `#[1] A ∧ B` |

- `#0` 表示要证明的定理（隐含，不写出）；`#[N]`（`N ≥ 1`）表示方法产生的 fact 或 subgoal。
- 方向箭头按 `method/stable_state.py` 的集合导出：
  - `BACKWARD`：`accept`、`apply_prev`、`assumption`、`auto`、`beta`、`cases`、`eq_intro`、`eval_Sem`、`induct`、`inst`、`int_norm`、`intro`、`nat_const_ineq`、`nat_const_less`、`nat_const_less_eq`、`nat_norm`、`norm`、`prove_avalI`、`real_norm`、`refl`、`resolve`、`rewrite`、`rule`、`simp`、`trans`、`type_cases`、`unfold`、`vcg`、`z3`
  - `FORWARD`：`eq_abs`、`eq_apply`、`forward`、`inst`、`rewrite`
  - 未列出的 `cut`、`var`、`elim` 导出时无箭头。
- `fixes` 变量已在上下文中，无需 `#[N]`。
- replay 时按 `#[N]` 映射引用关系，不信任注解里的命题文本。

示例：
```
proof
  ← rule iffI goal=0
    #[1] A ∧ B ⟶ B ∧ A
    #[2] B ∧ A ⟶ A ∧ B
  ← intro goal=1
    #[3] A ∧ B
    #[4] B ∧ A
  ← rule conjI goal=4
    #[5] B
    #[6] A
  ← rule conjD2 goal=5 facts=[3]
  ← rule conjD1 goal=6 facts=[3]
qed
```

## 7. 自动搜索（`backward-search` / `forward-search`）

搜索由前端触发、经 `backend/ide_v2.py` 调用 `method/stable_state.py` 执行：

- `rule.search`：经模式网（`candidates_for`）取带 `hint_backward` / `hint_backward1` 属性的候选定理，逐条试跑 `tactic.rule().get_proof_term`，成功则记录子目标。
- 全局精确匹配通道（C1）：`stable_state.search_backward` 调用 `core/search.py::exact_match_theorems(goal_prop)`，不看 `hint_*` 属性，对命中者试跑并产出 **`accept`** 建议（`_exact: True`）。
- 双模式方法在搜索层同时贡献两种模式结果，以 `target`/`source` 标记区分；`search_forward` 对 `rewrite`/`inst` 过滤 `target == 'fact'`。
- 自动闭合（显式）：每步应用后对新缺口按 `first_order_match` + 假设子集查找先行行，命中落可见 `auto_close` 行；未命中尝试 `trivial`，成功落 `trivial` 行。
- 排列控制：有 `no_order = True` 的方法只按原始事实顺序搜索；其余方法额外生成其他排列与子集（从大到小）作为模糊结果。
- 搜索结果保留 `closes` 与 `N subgoals` 两类，前端按 `_goal` 是否为空展示。

### 7.1 模式网络（`core/search.py`）

- **全局精确匹配网**（不看属性）：对当前理论全部定理建网，查询可统一者由 `exact_match_theorems` 返回，供 `stable_state.search_backward` 试跑生成 `accept` 建议。
- **分类别网**：`hint_rewrite` / `hint_backward` / `hint_forward` / `hint_resolve` 等按结论 head 骨架分桶（常数/自由变量抽象为 key），查询时按 goal/fact 子项取候选集，再做精确匹配与试跑。
- `hint_*` 属性只影响搜索建议，不影响逻辑与依赖。

## 8. `loc` 位置特定重写

`rewrite` 方法的 **goal 模式与 fact 模式**均支持 `loc` 参数，按点分路径对目标或事实的指定子项重写（不传 `loc` 时维持原整项 `top_sweep_conv` 行为）：

- `""`：根项本身
- `"0"`：函数部分（`fun_conv`）
- `"1"`：参数部分（`arg_conv`）
- `"b"`：抽象体（`abs_conv`，进入 `λ`/`∀`/`∃` 等绑定体）
- 组合路径如 `"0.1"`（函数的参数）、`"1.b"`（量词体内部）

底层由 `core/conv/core.py::loc_conv` 把路径转为 conv 组合子，`subterm_at(t, loc)` 取出对应子项；前端子项选择器（`SubtermPicker.vue`）调用 `syntax/loc_ast.py` 与 `/api/v2/subterm-ast`、`/api/v2/subterm-rewrites` 按需展开子项与候选重写。

## 9. 方法的注册

```python
from core.method import Method, register_method

@register_method('my_method')
class my_method(Method):
    list_params = set()   # 类属性：逗号分隔变长列表参数（前端渲染 +/- 动态字段）
    priority = 100        # 面板排序权重，越小越靠前
    directions = ('backward',)

    def __init__(self):
        self.sig = ['param1', 'param2']
        self.limit = None        # 可用性闸门（None 或定理名）
        self.no_order = False    # search 时是否禁止排列 prevs
```

当前仅 `intro` 与 `elim` 使用 `list_params = {'names'}`。后端通过 `get_method_list_params()` 与 `get_method_meta()` 序列化到 proof state。`register_method(name)` 幂等，重复注册跳过；`has_method(name)` 同时校验 `limit` 定理存在。

## 10. 信任模型衔接

- 方法不新增逻辑内容，最终都落到策略/宏并展开为 15 条原语 + 已证定理。
- 搜索建议只提供交互便利，证明是否成立取决于 `core/verify.py::verify` + `kernel/replay.py::replay`。
- **计算 oracle 与 `trust` 集合**：level-0 宏（`z3`、`nat_eval`、`real_eval`、`real_norm` 等）不可展开，`verify` 要求其名字在 `trust` 集合中，否则硬失败。两条放行路径：
  1. **显式受检调用即授权**：经 `ProofState.apply_macro` 应用 level-0 宏时，会把宏名加入会话 `self.trust`，因此显式 `← z3` / `real_norm` 等步骤自我授权。
  2. **调用方传 `trust`**：宏展开内部发出的 oracle 节点（如 `norm` / `auto` 折叠数值常量时调用 `*_eval_conv`）不经过 `apply_macro`，只能靠调用方在 `trust` 中具名放行。默认集合为 `core/verify.py::COMPUTATION_ORACLES`（11 个）。

## 11. 设计红线

### 11.1 分层契约

| 层 | 允许 | 禁止 |
|---|---|---|
| `Method` | 解码参数、`search` 试跑；向后经 `apply_tactic` / `apply_macro`；正向经 `apply_forward`（当前 `rewrite` fact 模式已接入；`forward`/`inst` fact/`rewrite_fact_with_prev`/`eq_apply`/`eq_abs` 仍直接 `add_line_before` + `set_line` 后 `verify`）；结构操作（`cut`/`var`/`elim`/`intro`）只重排/插入受检内容 | 直接构造证明内容的 `ProofTerm`、动态宏名字符串、绕过校验的隐式消缺口 |
| `Tactic` | 组合原语与宏字面量、调用 conv | 动态宏名字符串 |
| `apply_macro` | 注册表与 `limit` 检查后执行单条宏（唯一宏入口） | — |

### 11.2 不可变行模型

- **行不可变**：goal / fact 生成后不可改写（`thin`/`sym`/`revert_intro`/`drule` 已删除）。
- **must-change**：应用定理、重写或 `beta` 必须产生变化，无效果 no-op 报错。
- **显式自动闭合**：自动关闭缺口必须落为可见的 `auto_close` / `trivial` 行。
- **method 级无控制组合子**：不提供 `THEN`/`ORELSE`/`REPEAT`；迭代下沉到宏内部（`auto`/`simp` 定点），顺序组合外化为线性步骤，选择外化为建议与用户点击。
- **代价**：无 fact 消费（事实只增不减）、无假设就地改写/`thin`。

---

**下一章**：[`07_system.md`](07_system.md) — 系统组织总览。
