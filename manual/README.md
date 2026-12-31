# pyHOL 手册

项目主页见 [`../README.md`](../README.md)，架构与依赖约束见 [`../arch.md`](../arch.md)，
当前债务与进度见 [`../debt.md`](../debt.md)。

## 目录

| 文件 | 内容 |
|---|---|
| [`01_hol_logic.md`](01_hol_logic.md) | HOL 逻辑基础：类型、项、λ 抽象、sequent、原始规则、命题/谓词逻辑、归纳类型与递归定义 |
| [`02_kernel.md`](02_kernel.md) | 内核实现：`Type`/`Term`/`Thm`、15 条原语与 3 条假设规则、`Proof`/`ProofTerm`、`Theory`、`Extension`、`Report`、`replay`、`bootstrap` |
| [`03_macro.md`](03_macro.md) | 宏系统：`Macro` 基类、信任级别、`limit`、注册与展开、核心宏目录、信任模型 |
| [`04_conv_matcher.md`](04_conv_matcher.md) | 转换与匹配：`Conv` 组合子、遍历语义、`loc_conv`/`subterm_at`、`rewr_conv`、`inst_theorem`、`first_order_match` |
| [`05_tactic.md`](05_tactic.md) | 策略系统：`Tactic` 接口、向后/正向策略目录、`rule`/`intro`/`accept` 柯里化语义、受检宏入口 |
| [`06_method.md`](06_method.md) | 方法层与证明状态：`Method`、`ProofState`/`StableProofState`、四种分发模式、35 个方法、属性、`.pyhol` 步骤格式、搜索与 `loc` 重写 |
| [`07_system.md`](07_system.md) | 系统组织：三层架构、`.pyhol` 条目、领域包、自动化与求解器、语法层、Flask/Vue/REPL、目录索引与数据流 |
| [`08_naming_structure.md`](08_naming_structure.md) | 命名与结构规范：后缀规则、静态 lint、canonical/companion 归属、单向 import、派生断言改名表 |

## 阅读路线

- **入门（从 HOL 到 pyHOL）**：按 `01` → `02` → `03` → `04` → `05` → `06` → `07` → `08` 顺序阅读。
- **按主题查阅**：
  - 证明可信度与重放链路：`01` → `02` → `03`
  - 自动证明与重写机制：`04` → `05` → `03`
  - `.pyhol` 证明格式与方法交互：`06` → `07`
  - 理论加载与验证流水线：`07`
  - 新增理论、引理或 API：`08`（先查后缀规则与 canonical 归属表）

## 速查

### 封闭重放规则集（`kernel/replay.py`）

- **15 条推理原语**：`assume` / `implies_intr` / `implies_elim` / `reflexive` / `symmetric` / `transitive` / `combination` / `equal_intr` / `equal_elim` / `subst_type` / `substitution` / `beta_conv` / `abstraction` / `forall_intr` / `forall_elim`
- **3 条假设规则**（记入信任报告 `holes`）：`sorry` / `axiom` / `oracle`
- 另有结构行：`theorem` / `variable` / `reference` / `subproof`

### 核心宏

`core/macro/registry.py` 注册 29 个领域无关宏：

`intros` / `resolve_theorem` / `beta_norm` / `apply_theorem` / `apply_theorem_for` / `apply_theorem_inst` / `accept` / `simp` / `unfold` / `unfold_sym` / `rewrite_goal_loc` / `rewrite_goal_loc_sym` / `rewrite_fact_loc` / `rewrite_fact_loc_sym` / `apply_induct` / `apply_fact` / `apply_fact_for` / `rewrite_goal` / `rewrite_goal_sym` / `rewrite_goal_with_prev` / `rewrite_goal_with_prev_sym` / `rewrite_fact` / `rewrite_fact_sym` / `rewrite_fact_with_prev` / `forall_elim_gen` / `eq_apply` / `eq_abs` / `trivial` / `auto_close`

其余常用宏：`auto`（`core/auto.py`，level 1）、`z3`（`core/macro/z3.py`，level 0 oracle）、`imp_conj` / `imp_disj` / `resolution`（`theories/logic/macro.py`）、`nat_norm` / `int_norm`（level 10）、`real_norm`（level 0 oracle）、`eval_Sem` / `vcg`（`imperative/imp.py`，level 10）。

### 内置策略（`tactic/steps.py`）

- **向后**：`rule` / `resolve` / `var_induct` / `datatype_cases` / `intros` / `rewrite_goal` / `rewrite_goal_with_conv` / `rewrite_goal_with_prev` / `rewrite_goal_loc` / `apply_prev` / `cases` / `inst_exists_goal` / `assumption` / `reflexive` / `equal_intr` / `trans` / `unfold` / `simp` / `trivial` / `accept` / `elim_exists`
- **正向**：`apply_theorem_forward` / `rewrite_fact_forward` / `rewrite_fact_loc_forward` / `apply_fact_forward` / `rewrite_fact_with_prev_forward` / `forall_elim_forward`

### 方法分发模式

- **A 策略路径**：`rule` / `resolve` / `apply_prev` / `accept` / `cases` / `type_cases` / `rewrite`（goal）/ `inst`（goal）/ `induct` / `refl` / `eq_intro` / `trans` / `unfold` / `beta` / `simp` / `assumption` / `vcg`
- **B 受检宏调用**：`auto` / `norm` / `z3`（oracle，`apply_macro` 放行）/ 领域宏方法（`nat_norm` / `real_norm` / `int_norm` / `nat_const_ineq` / `nat_const_less` / `nat_const_less_eq` / `eval_Sem` / `prove_avalI`）
- **C 正向路径**：`forward` / `rewrite`（fact，走 `apply_forward`）/ `inst`（fact）/ `eq_apply` / `eq_abs`
- **D 直接操作**：`cut` / `var` / `elim` / `intro`

> 行不可变：fact / goal 生成后不可改写。

### 定理属性

`hint_rewrite` / `hint_rewrite_sym` / `hint_backward` / `hint_backward1` / `hint_forward` / `hint_resolve` / `var_induct`

### 宏信任级别

| level | 含义 | `core/verify.py` 行为 |
|---|---|---|
| `None` | 永远展开 | 展开为原语流（`auto_close` 展开为 `reference` + 可选替换） |
| `0` | oracle（不可展开） | 只调 `eval`，须在 `trust` 集中具名放行，否则硬失败 |
| `1` | 标准宏 | 经 `get_proof_term` 展开为原语流校验 |
| `10` | 领域计算 | 经 `get_proof_term` 展开为原语流校验，通常带 `limit` 定理闸门 |
