# pyHOL 债务与目标

> **总目标**：让 pyHOL 同时具备两件事：
>
> 1. **一个可与其他 HOL 系统对照的定理库**——相对 HOL Light、Isabelle/HOL、
>    Mathlib，把基础理论从"能写"推进到"定义化、可重放、少公理"。
> 2. **完整移植 auto2 的 `Program_Verification`**——把那份开发里的 30 个
>    `.thy`、941 个声明在 pyHOL 里写出来并独立重放通过，而不是只把地基库补齐。
>
> 本文是债务、覆盖率与优先级的唯一口径。架构见 `arch.md`，手册见 `manual/`。

## 0. 口径

进度必须同时看三个维度，不能用一个"完成/未完成"概括：

| 维度 | 回答的问题 | 证据 |
|---|---|---|
| **机制** | 这类定义/证明现在写得出来吗？ | 样本理论 + 测试 |
| **内容** | 目标库/目标文件覆盖了多少？ | 文件数、声明数、定理数 |
| **验证** | 现有内容真的能独立重放吗？ | `validate_library.py` / `.cache` 快照 |

状态词固定为：

- **未开始**：没有机制也没有内容。
- **机制可用**：能写、能证，但目标内容还没铺开。
- **内容进行中**：目标文件/理论正在逐条落地。
- **内容完成**：目标文件/理论全部落地。
- **有缺口**：能写一部分，但已知形状会诚实失败或退回公理。

两条债务轴 + 两条支撑轨道：

| 轨道 | 含义 | 编号 |
|---|---|---|
| **L** | 相对参考 HOL 库的定理库债务 | `L-P0` … `L-P4` |
| **A** | 相对 auto2 `Program_Verification` 的移植债务 | `A1` … `A6` |
| **F** | `fun` 前端对齐 Isabelle Function 包（A5/A6 的使能器） | `F1` … `F9` |
| **D** | 实现质量/可信度债务（审计登记） | `D1` … `Dn` |

F 和 D 不是第三、第四条债务轴：F 是"能不能写"的机制前提，D 是"写出来的东西
可不可信"的质量前提。

## 1. 当前状态看板

> 数据日期：2026-12-28。静态统计来自当前工作区；全库 `VALID/UNPROVED`
> 整库快照仍缺，定向重放状态见下方与 §8。

| 轨道 | 机制 | 内容覆盖 | 验证 |
|---|---|---|---|
| **L** | 基础逻辑/集合/序/数系/列表/良基可用；仍缺 HOL Light `new_basic_type_definition` | 98 个 `.pyhol`；5,209 条 theorem（3,007 有 proof，2,202 无 proof）；4 条显式 axiom；775 个 z3 步分布在 21 个文件；并发分支 `integral`/`realintegral`、`filter`/`metric`、`topology`/`metric` 的合并/迁移未做 | 基础/数论与核心实数/分析 13 文件（`real`..`transcendentals`、`trig_*`）均 `0 STEP_FAILED`；实数/分析 `DEP_FAILED` 下尚余 7 条隐藏未过证明（见 §2.4）；全库整库快照仍缺 |
| **A** | 堆模型、分离逻辑基座与 12 个实例声明已铺开；`partial_function` 未实现（用显式 fuel） | A5：9 个专用文件 268 条 theorem 0 条 proof（前置 5 文件共 42/134 有 proof，`lists_ex` 剩 15、`arrays_ex` 19、`mapping_str` 40、`interval` 18 无 proof）；A6 基础设施 6 文件 31/124 有 proof（`hoare` 含 2 z3），13 个 `*_impl` 文件 168 条 theorem 0 条 proof | 仅前置 `relation`（20）、`lists_ex`（18）、`arrays_ex`（4）、`heap`/`mem`/`hoare`（31）有重放结果；A5 专用与 A6 实现 436 条目标 theorem 仍未证明 |
| **F** | 家族 datatype 递归 `fun`（跨成员下降/家族 size）与 ≥3 层嵌套 binder 调用未实现；F7 缺命令层/布尔特化；F8/F9 为长期项 | `mutual_*` 与单函数样本已覆大部分结构模式 | 单项样本重放通过，剩余缺口见 §4.1 |
| **D** | §5.1 的剩余可信度缺口 | 见 §5 | 全量 `python -O` 套件未跑 |

**当前仍未清验证债**：

- 全库仍有 **775 个显式 z3 步，分布在 21 个文件**（5,209 条 theorem 中 389 条使用 z3，2,202 条无 proof）；`z3_audit.py --check` 当前仍为红灯。
- 定向验证现状：`nat`（342 VALID）、`int`（235 VALID）、`rat`（226 VALID）、`list`（260 VALID）、`multiset`（67 VALID）全绿；`gcd`（84 VALID / 6 UNPROVED）、`lcm`（31 VALID / 3 DEP_FAILED）、`prime`（94 VALID / 13 UNPROVED / 35 DEP_FAILED）均为 0 `STEP_FAILED`；实数与分析 13 文件（`real` 397 VALID / 23 UNPROVED / 39 DEP_FAILED、`realset`、`sums`、`products`、`realanalysis`、`realderivative`、`realseries`、`realintegral`、`transcendentals`、`trig_*`）合计 450 `VALID` / 868 `UNPROVED` / 881 `DEP_FAILED` / 0 `STEP_FAILED`，其中 `DEP_FAILED` 掩盖层尚余 7 条未完/坏命题证明（见 §2.4）；其余下游理论与 A5/A6 尚未在最新改动后整库重放。

## 2. 债务 L：相对参考 HOL 库

### 2.1 参考边界

| 参考库 | 边界 |
|---|---|
| HOL Light | `hol_lib.ml` 的 `loads` 列表 |
| Isabelle/HOL | `src/HOL/Main.thy` 的 import 闭包 |
| Mathlib | `Mathlib/` 的基础代数/序/数据结构层 |
| HOL Zero | 最小可信 HOL 的对照（用于 TCB 审查） |

### 2.2 类型定义机制

仍缺 HOL Light `new_basic_type_definition` 的对应机制，`quotient` 只覆盖商类型。

### 2.3 未证内容：z3 步

全库当前 **775 个显式 z3 步，分布在 21 个文件**。这些是"当年找不到的引理"
的直接证据；基础库禁用 `simp`/`auto`/`norm`/`z3`，每一步都要换成手写证明。
`nat.pyhol` 已经是 0，可作为替换范式。

| 文件 | 步数 | 文件 | 步数 |
|---|---:|---|---:|
| `transcendentals` | 193 | `trig_series` | 76 |
| `realseries` | 60 | `prime` | 54 |
| `realderivative` | 53 | `real` | 52 |
| `trig_atn` | 42 | `sums` | 37 |
| `trig_exp_log` | 37 | `realintegral` | 32 |
| `metric` | 25 | `gcd` | 20 |
| `lcm` | 18 | `realanalysis` | 18 |
| `products` | 14 | `iterate` | 12 |
| `misc` | 12 | `trig_sin_cos` | 11 |
| `realset` | 6 | `hoare` | 2 |
| `floor` | 1 | | |
| | | **合计** | **775** |

替换时用仓库根目录的 `z3_audit.py` 做静态审计：它不注入 z3 后端，只扫描
`library/*.pyhol` 中的显式 `← z3` 步并按文件计数；`python z3_audit.py --check`
在任何 z3 步存在时 exit 1，否则 exit 0，`--file` 可限定单个文件。注意
`validate_theory(trust=...)` 对显式 `← z3` 步无效（显式 level-0 宏步自我授权），
静态审计只统计债，不替代重放。实验后要清理 `.cache/*.json`，避免把状态污染成
`STEP_FAILED`。

### 2.4 当前剩余缺口

- `list`/`multiset`：仍缺 `mset_map` 的完整等式（需要 `sum over set`）、
  `mset_take/drop` 的逐项形式，以及 `foldr_map`/`concat_rev`/`zip_append` 等可选 list 引理。
- `int`：`int_power_1` 已删除，int 指数幂仍无定义（z3rec 中保持 XFAIL）。
- `real`：仍缺实数层算术/序手写证明、有理数嵌入引理与 52 个 `z3` 步、23 条 `UNPROVED`（含 `real_rel_*` 等下游 `DEP_FAILED` 根因）。
- 实数与分析层中被 `DEP_FAILED` 掩盖、穿透重放仍失败的 7 条未完/坏命题证明：
  - `realset.real_inf_exists`（1 open goal：`real_inf s = b`；只假设任意下界 `b` 就试图直接关闭 `real_inf s = b`，缺下确界完备性/存在引理）；
  - `sums.sum_pos_lt`（1 open goal：`∃x. x ∈ s ∧ 0 < f x`；命题前提错写为 `∃x. x ∈ s ⟶ 0 < f x`，空真蕴含无法推出存在交集元素，需改命题陈述或补充存在性）；
  - `realanalysis.reallim_unique`（1 open goal：`trivial_limit net`；停在 `disj_e` 分支，需改用 `eventually_and` 与 `abs (l1 - l2) / 2` 完成矛盾证明）；
  - `realintegral.real_integral_restrict`（1 open goal：`has_real_integral f (THE y. has_real_integral f y s) s`；命题未带 `real_integrable_on f s` 前提却使用 `real_integral_unique`，需改为展开 `real_integral_def` 后在 `THE` 下重写）；
  - `transcendentals.real_exp_le_x`（1 open goal：停在 `exp_def` 展开后的 `1 + x ≤ real_infsum (from 0) (λn. x ^ n / of_nat (fact n))`）；
  - `transcendentals.log_ge_zero`（3 open goals：半截草稿，停在 `x ≤ 0`、`log 1 ≤ log x` 及 `1 ≤ x ⟶ 0 ≤ log x`）；
  - `transcendentals.sin_eq_0`（2 open goals：半截草稿，停在 `iff_i` 拆出的双向子目标）。
- `filter` / `metric` / `topology`：`metric` 是 canonical 的网/滤子/拓扑分析 API；
  `filter`/`topology` 是 standalone prototype（当前无 importer），合并/迁移未做。
- `integral` / `realintegral`：`integral` 是 canonical 的紧区间/Riemann 积分；
  `realintegral` 是测度式 companion，合并/迁移未做。

### 2.5 优先级

| 编号 | 内容 | 验收 |
|---|---|---|
| **L-P0** | 落实 `integral`/`realintegral`、`filter`/`metric`、`topology`/`metric` 的 canonical 归属（§10.3） | companion 不再新增 canonical 引理；重复引理完成迁移/去重 |
| **L-P1** | 补 `list`/`multiset` 的剩余可选引理（`mset_map` 完整等式、`mset_take/drop` 逐项、`concat`/`zip` 组合律） | 定义 + 基本引理 + 测试 |
| **L-P2** | 剩余代数/欧氏环律与 `real` 的算术/序引理（`real` 去 z3/补 unproved；`binomial`/`algebra`/`cardinal`/`floor` 补证） | 类实例可被泛型定理使用；无 `UNPROVED` |
| **L-P3** | 跨理论命名冲突与并列连续/导数规范收口（§10.3–§10.5） | 无跨理论同名冲突，无未定义类实例 |

**L 的总验收**：基础理论（逻辑、集合、序、数系、列表）不再有"因为缺引理"
而留下的 z3 步；所有公理要么消掉，要么在文档里写清为什么必须保留；每次
改动都有 `.cache` 快照与零退化对比。

## 3. 债务 A：auto2 `Program_Verification` 移植

### 3.1 目标规模

auto2 的 `HOL/Program_Verification/` 共 **30 个 `.thy`、941 个声明**：

| 部分 | 文件数 | 声明数 |
|---|---:|---:|
| Functional | 14 | 522 |
| Imperative | 16 | 419 |
| **合计** | **30** | **941** |

声明类型包括 `datatype`、`definition`、`fun`、`abbreviation`、`function`、
`partial_function`、`instantiation`、`typedef`、`inductive`、`lemma`、`theorem`。
**不要求**移植 auto2 的证明自动化（约 1.5 万行 ML 的饱和式证明器）；要求的是
定义与命题写得出来，并且证明能独立重放。

### 3.2 阶段模型 A5–A6（剩余）

| 阶段 | 内容 | 状态 |
|---|---|---|
| **A5** | Functional 领域库：`Mapping_Str`、`Interval`、`Arrays_Ex`、`Lists_Ex`、`Union_Find`、`Indexed_PQueue`、Quicksort、BST/RBTree/Interval_Tree/Dijkstra/Connectivity… | 专用 9 个文件共 268 条 theorem、0 条 proof；前置 5 个数据/关系文件共 134 条 theorem 中 42 条已有 proof（`relation` 20/20、`lists_ex` 18/33、`arrays_ex` 4/23，`mapping_str` 0/40、`interval` 0/18） |
| **A6** | Imperative：堆模型 + 分离逻辑基座 + 12 个实例 | 13 个实现文件（`arrays_impl`…`gcd_impl`）共 168 条 theorem、0 条 proof；`heap`/`mem`/`hoare`/`sep_logic`/`sep_logic_base`/`sep_examples` 6 文件共 124 条 theorem、31 条 proof（`sep_logic` 0/84、`sep_logic_base` 0/2、`mem` 3/4、`hoare` 11/17 含 2 z3） |

A5 专用与 A6 实现文件合计 **436 条目标 theorem，当前 0 条 proof**；加上前置 A5 未证与 A6 基础设施未证，A5/A6 当前尚余 **621 条未证 theorem**。


### 3.3 已知实现差异

- **`partial_function`**：长期项，现在不做；A6 的递归堆程序统一用显式 fuel
  参数总化（`lim h` 作为界），声明层与定理语句已写出，终止性证明留给后续。
- **堆模型**：已用 `library/heap.pyhol` 的带类型 ref/array、`lim`、`return`/
  `bind`/`execute` 替代 Isabelle 的 `Imperative_HOL`。
- **分离逻辑**：`assn` 用 `datatype assn_raw = Assn (pheap ⇒ bool)` 表示，
  以 `proper` 作为显式前提；`Abs_assn`/`Rep_assn` 是恒等嵌入，不是商类型。
  因此目标中的 `proper_Rep_assn` 在 pyHOL 里带 `proper P` 前提。
- **递归节点类型**：链表节点用 `nat option` 存下一个地址，避免
  `'a node ref option` 的自嵌套正性检查；其它树节点同样存 `nat option`。
- **类型类 `heap`**：pyHOL 用可重载的 `to_val`/`from_val` 与 `class heap`，
  不照搬 Isabelle 的序列化类。
- **自动化胶水不在范围内**：`sep_steps.ML`（824 行）、`assn_matcher.ML`
  （324 行）不要求移植；`sep_auto` 的规则已并入 `sep_logic`。

### 3.4 A 的总验收

- 30 个目标文件的 941 条声明全部写出；
- 每条证明独立重放 `VALID`，不新增 auto2 本身没有的公理/oracle；
- `partial_function` 与分离逻辑至少各有一个非堆/堆样本走通。该条与 F8 的
  “`partial_function` 长期项/不做”冲突：当前决策是 A6 用显式 fuel 总化样本
  作为递归堆程序的验收路径，`partial_function` 仍为长期项、不计入当前完成条件；
  该条保留，待 F8 落地后再按原样验收，分离逻辑样本待 `heap`/`sep_logic` 的
  证明落地后验收。
- 不允许"生成器内部异常 → 静默退回公理"的路径。

## 4. 支撑轨道 F：`fun` 前端对齐

这不是独立的债务轴，而是 A5/A6 的机制前提。编号固定为 F1–F9，不再使用
"阶段 6"这类会和 auto2 撞车的叫法。

| 编号 | 内容 | 状态 |
|---|---|---|
| **F7** | `f.cases` / `f.elims` / `fun_cases` | 可用部分完成：`<c>_cases`/`<c>_elims` 已发射；Isabelle 的 `fun_cases` 是命令层，pyHOL 的库内等价是 `<c>_cases`；布尔特化未用于 A5/A6，登记为超出范围 |
| **F8** | `partial_function` | 长期项，现在不做：A6 用显式 fuel 总化；真正的部分函数语义和域谓词不在当前范围 |
| **F9** | `size_change`（scnp） | 长期项，现在不做完整 scnp：保留单函数 `size_change` 接入 measure/size 搜索（`wfrec_example/sc_drop` 重放 0 gap）；多调用组合图、互递归大小变化未实现 |

F6 的库样本（每个都要求整文件重放 `VALID`）：

| 文件 | 覆盖 | 条数 |
|---|---|---:|
| `mutual_example.pyhol` | `even2`/`odd2`，用一次互归纳 | 22 |
| `mutual_examples.pyhol` | 三函数（和树两层）+ 双调用；双参数；两种结果类型；参数类型不同；块级 `measure` | 115 |
| `mutual_completion.pyhol` | 洞（补 `undefined`）与重叠（相减） | 48 |
| `mutual_relation.pyhol` | 组自己的 `relation`：`swapf`/`swapg` | 31 |

### 4.1 F 的已知缺口

- **家族上的递归 `fun`**：`datatype … and …` 已能写、能注册，但家族的
  subterm 关系与 size 没生成；跨成员下降不是单个成员上的结构递归。
  递归 `fun` 落在家族类型上现在会明确抛 `FunGenError`，不再走公理；家族
  subterm/size 本身仍未实现。
- **binder 下的递归调用**：单 binder（lambda 体就是调用，或调用位于依赖
  该 binder 的上下文中）与两层 binder 的调用已生成；`bst_impl` /
  `int_tree_impl` 的 `*_def_2`、`rbtree_impl` 的 `btree_combine_fuel_def_2`
  重放 0 gap。三层及以上嵌套 binder 仍明确抛 `FunGenError`，未实现。

## 5. 支撑轨道 D：实现质量与可信度

这些是审计登记的问题，不是"库内容债"，但会直接影响 L/A 的验收可信度。
原则：**先修可信度，再谈覆盖率**。

### 5.1 静默失败与可信度债

- `core/basic.py` 的 size 族未生成项记录在 `cache['size_pending']`（`size_expected` 过滤家族后尚无失败）；家族 size 仍按 §4.1 未实现；
- `core/datgen.py` 内部部分失败仍 `return False/None`（跳过位置与原因记入 `cache['datatype_errors']`）；
- 全量 `python -O` 套件尚未跑（仅跑过 `-O` 定向回归，见 §8）。

### 5.2 D 的验收

- 每个严重项有"之前失败、现在能过"的回归测试；
- z3 不可用时必须诚实失败，不能返回 oracle 定理；
- 生成器异常不得静默降级成公理；要么成功，要么 `FunGenError`；
- 死代码删除或标注；过时 docstring 同步；
- 特判项按 §0 的规则逐条登记，清掉才算完成。

## 6. 路线图

1. **补机制**：`THE`/`SOME` 的下游前提（清理 `metric`/`realanalysis` 中无前提的使用）；HOL Light `new_basic_type_definition`。
2. **落实并列分支归属决定**：`integral`/`realintegral`、`filter`/`metric`、
   `topology`/`metric` 的重复引理合并/迁移（§10.3、`manual/08_naming_structure.md`）。
3. **F 剩余缺口**：家族 `datatype` 上的递归 `fun`（跨成员下降与家族 size）、≥3 层嵌套 binder 调用、F7 命令层与布尔特化；F8/F9 保持长期项。
4. **清 775 个 z3 步**：基础库与分析层的 z3 步逐条换成手写证明；用根目录
   `z3_audit.py --check` 做可重复 gate。
5. **最后处理 2,202 条无 proof 语句**：按理论/依赖顺序逐条补证明并重放。

## 7. 总验收

同时满足以下条件才算"两条债务都清"：

### L

- 基础理论（逻辑、集合、序、数系、列表）不再有"因为缺引理"留下的 z3 步；
- 剩余公理只有 4 条 TCB（`classical`/`eta_conversion`/`some_ax`/`set_equal_iff`）；
- `real` 的算术/序引理与全库剩余 `UNPROVED` 补齐并重放 `VALID`；
- 每次改动有 `.cache` 快照与零退化对比。

### A

- 30 个文件、941 条声明全部写出；
- 每条证明独立重放 `VALID`；
- 不新增 auto2 本身没有的公理/oracle；
- `Lists_Ex` 等前置与 A5/A6 全部 621 条未证 theorem 重放 `VALID`（当前 `lists_ex` 剩 15、`arrays_ex` 19、`mapping_str` 40、`interval` 18、A5 专用 268、A6 基础设施 93、A6 实现 168）。

### F

- 家族上的递归 `fun` 闭合（不再抛 `FunGenError`），≥3 层嵌套 binder 调用不再受限；
- F7/F8/F9 与互递归/单函数样本全量重放 `VALID`。

### D

- §5 的静默失败清单逐条关闭或登记为"有意为之"；
- 全库验证不再依赖"异常 → 公理"的旁路。

## 8. 验证与证据

```powershell
# Validate the whole library (very expensive; incremental cache by default)
python validate_library.py
python validate_library.py --force     # ignore cached proof status
python validate_library.py --selfcheck # re-derive every cached line

# Static audit of explicit z3 steps (never injects the solver backend)
python z3_audit.py
python z3_audit.py --check
python z3_audit.py --file hoare

# No per-theory/per-item CLI is checked in.  Day-to-day targeted replay is
# done in-process with StableProofState (see library/tests/ and core/tests/).

# Resident REPL (loads a theory once; restart on a new port after editing .pyhol)
python -m repl.repl --serve --port 8854 --theory <theory>
python -m repl.client --port 8854 "<command>" "<command>"
```

- `repl` 的 `check`/`VALID` 是 `compute_only`，不做独立重放；最终必须用
  `validate_library.py`（或进程内 `validate_theory`）复核。
- 单条命令/单个测试/单次验证 ≤ 1 分钟；超时算错。
- `.cache` 命中即跳过重放；实验后清理被污染的 JSON。
- 2026-12-28 仍缺：最新改动后的全库 `VALID/UNPROVED` 整库快照、其余下游分析理论与 A5/A6 的复检，以及全量 `python -O` 套件。

## 9. 附录：已知移植坑（节选）

以下是从已完成的 auto2 地基移植中沉淀的、会直接影响"写得出来/重放得过"的
坑。完整配方以实际代码与测试为准。

1. **`#[N]` 注解是文档**：replay 不验证命题；`goal=`/`facts=` 的数字才是硬约束。
2. **稳定 ID 数的是命题，不是行**：同一命题第二次出现不占新号；重复命题会
   共享 sid，可能封死跨分支引用。
3. **依赖按位置判定**：同分支且位置在前才可用；兄弟 `cases` 分支的事实、
   被 `cut`/`rule` 展开后位于其后的行，都用不了。
4. **`cut "P" goal=N` 的 N 必须是开口目标**；指到事实会 `check` 过但完整
   重放报 `output does not match`。
5. **`rewrite` 不带 `loc` 会替换全部同形项**；只想动一处要写 `loc=...`。
6. **`loc` 按项树算**：`A ⟷ B` 的左/右是 `0.1`/`1`，`f a` 的参数是 `1`。
7. **重写必须有效果**，否则 `InvalidDerivationException`；展开链有顺序约束。
8. **对事实重写时，事实里的变量必须在上下文里声明**；`intro`/`elim` 引进的
   变量会让重写失败。
9. **`rule` 匹配的是定理结论**；带前提的引理先 `intro` 成结论形态，再给
   `facts=[前提...]`。
10. **否定式定理**配事实用 `resolve`；`rule` 会报 `too many previous facts`。
11. **∀-形式的命题不是重写规则**；用 `forward` → `inst` → `apply_prev`。
12. **∀ + 蕴含的定理 `forward` 也用不了**；`cut` 原命题 → `accept` →
    `cut` 实例 → `apply_prev`。
13. **`forward` 的 facts 要按定理前提顺序给全**，否则 matcher 拿错前提。
14. **`induct` 必须作用在整条蕴含上**；先 `intro` 会让 ih 退化成
    "结论 ⇒ 结论"。
15. **自由变量分情况用 `type_cases`**，不是 `rule <ty>_cases`；`type_cases`
    后子目标常带 `!x.` 前缀。
16. **`type_cases` 不代入已 `intro` 出来的事实**；带守卫的引理要先把守卫
    折回目标。
17. **索引驱动的递归函数**（`take`/`drop`/`nth`/`list_update`）的一般引理
    只能是 ∀-形式；另证展开特化引理供重写。
18. **集合等式先降到成员层**；直接对集合等式归纳会让命题级推理翻倍。
19. **分支里引入的变量名要挑没出现过的**；同名同类型就是同一条稳定 ID。
20. **只有 `and` 能续块**：`fun` 与 `datatype` 都是；两个连着写的
    `datatype` 是两个独立类型。
21. **生成的规则语句里，自由变量与子句模式变量同名会被捕获**；手写这类
    语句时同理。
22. **家族规则（互递归 datatype 的 `<ty>_induct`）不能自动匹配**；要
    `rule <ty>_induct param_P1=... param_P2=... param_x=...` 手写实例化。
23. **`type_cases … cases_thm=` 的分割要在 `intro` 之前**；已 `intro` 出来的
    事实不代入分支。
24. **`intro` 的多个变量用逗号分隔**；空格写会被当成一个名字。
25. **链式 `=` 是右结合**；`a = b = c` 解析成 `(a = b) = c`，要写括号。

## 10. 库结构审计（基线快照）

本节是“先定义、后证明”阶段的库级审计基线。方法：逐文件抽取 `def`/`fun`/
`datatype`/`typeabbrev`/`quotient`/`class`/`inductive`/`axiom`，计算 import
闭包内的同名冲突，并对受影响的闭包做 `str(prop)` 与构造子/签名抽查。

### 10.1 规模与分层

当前 `library/` 共 **98 个 `.pyhol`**，静态抽取到 **6,249 条项**（不含 143 条 `header`）：

| 类别 | 数量 |
|---|---:|
| `theorem` | 5,209 |
| `def` | 675 |
| `fun` | 271 |
| `datatype` | 43 |
| `typeabbrev` | 13 |
| `const` | 14 |
| `inductive` | 12 |
| `axiom` | 4 |
| `class` | 5 |
| `quotient` | 3 |

其中 `theorem` 里 **3,007 条有 `proof`（2,618 条无 z3，389 条含 z3），2,202 条没有**；
另有 **775 个 `← z3` 步**。这说明“定义层完成”不等于“内容可验证”，证明债仍然是主体。

按职责可分成八组（每组文件数相加为 98）：

| 组 | 数量 | 文件 |
|---|---:|---|
| 逻辑/类型/序/格 | 16 | `logic_base` `logic` `class` `prod` `option` `either` `wf_base` `wf` `nat` `order` `set` `relation` `closure` `lattice` `filter` `topology` |
| 数系/代数 | 11 | `int` `rat` `real` `floor` `realset` `cardinal` `gcd` `lcm` `prime` `binomial` `algebra` |
| 列表/数据结构 | 11 | `list` `lists_ex` `multiset` `tree` `record` `mapping_str` `arrays_ex` `string` `interval` `prod_size` `option_size` |
| 分析 | 18 | `iterate` `sums` `products` `metric` `realanalysis` `transcendentals` `realderivative` `realintegral` `integral` `realseries` `realgamma` `interval_arith` `interval_sum` `trig_atn` `trig_exp_log` `trig_series` `trig_sin_cos` `misc` |
| A5 Functional | 9 | `bst` `rbtree` `quicksort` `interval_tree` `rect_intersect` `connectivity` `dijkstra` `union_find` `indexed_pqueue` |
| A6 Imperative | 19 | `heap` `mem` `hoare` `sep_logic` `sep_logic_base` `sep_examples` `arrays_impl` `dynamic_array` `linked_list` `bst_impl` `rbtree_impl` `interval_tree_impl` `indexed_pqueue_impl` `union_find_impl` `quicksort_impl` `connectivity_impl` `dijkstra_impl` `rect_intersect_impl` `gcd_impl` |
| 语言/示例 | 12 | `function` `expr` `gcl` `german` `mutual_completion` `mutual_datatype` `mutual_ex` `mutual_example` `mutual_examples` `mutual_relation` `rules_example` `wfrec_example` |
| 求解器支持 | 2 | `sat` `smt` |

这个分层目前只存在于 import 关系中，目录仍是扁平的 `library/`。因此“数学库”、
“auto2 功能层”、“auto2 命令式层”、“示例/测试”会共享一个全局命名空间。

### 10.3 P1：语义重复/并行实现（剩余）

| 簇 | 文件 | canonical 归属/登记 | 剩余工作 |
|---|---|---|---|
| 积分 | `integral` / `realintegral` | `integral` = canonical 紧区间/Riemann 积分；`realintegral` = 测度式 companion，不在错误层新增引理 | 合并/迁移未做：两套 API 仍并存，重复引理未去重 |
| 连续/导数 | `integral.continuous(_on)` / `realanalysis.real_continuous(_on)` / `realderivative.has_real_derivative` | 本轮明确留待，不在 `manual/08_naming_structure.md` §3 的 canonical 表；登记前不得新增第三套 | 命名重叠仍在；`integral.has_v_derivative` 与 `has_real_derivative` 也重叠 |
| 滤子/网 | `filter` / `metric` | `metric` = canonical 网/滤子/拓扑分析 API；`filter` = standalone prototype（无 importer），不作 canonical | 合并/迁移未做；`filter` 在获得 importer 前保持冻结 |
| 拓扑 | `topology` / `metric` | `metric` = canonical 网/滤子/拓扑分析 API；`topology` = standalone prototype（无 importer），不作 canonical | `metric` 的 `real_open`/`real_closed`/`real_compact` 尚未由一般拓扑接管 |
| 记录/积 | `prod` / `record` | `prod` = canonical 积；`record` = 建立在 `prod` 上的 convenience layer | convenience layer `record`（14/14 有 proof）继续保留在 `prod` 之上 |

数据结构/命令式层不是并列分支：`list`/`multiset` 是 canonical 数据结构，
`heap`/`sep_logic` 是 canonical 命令式/分离逻辑层；A5 规格与 A6 实现按
`规格 ← 实现` 单向依赖（如 `bst ← bst_impl`）。

### 10.4 P1：命名规范（剩余）

- 手写声明的 snake_case 已由 `library/tests/naming_test.py` 静态约束（5 个测试）。
- `_imp` 已统一为“只用于蕴含引理”，程序（`heap_monad`）不得使用；`_impl` 只用于实现侧，`theorem` 不得以 `_impl` 结尾；`_fun` 只用于纯函数模型，不得返回 `heap_monad`（`_to_fun`/`_comp_fun` 等复合词除外）。
- `_assn` 规则已定义：派生断言带 `_assn`，主干结构谓词可省略；本轮已把 5 个派生断言改名（`btree_map_assn`、`dyn_array_assn`、`idx_pqueue_map_assn`、`int_tree_set_assn`、`int_tree_of_set_assn`，见 `manual/08_naming_structure.md`）。
- 只剩断言层例外：`in_range_assn`（`pheap ⇒ bool`）等断言层谓词/关系，不再算“后缀未统一”；`_assn` 类型规则已由 `testAssnSuffixedDeclarationsAreAssertions` 强制，`in_range_assn` 是显式登记例外。

### 10.5 P1：划分与遗留

- 无导入环（`get_import_order` 可完成）；问题不是循环，而是**并列分支**。
- 无 importer 的文件：`filter`、`topology`、`record` 暂时没有消费者。按 §10.3
  的归属，`filter`/`topology` 是 standalone prototype（canonical 为 `metric`），
  `record` 是 `prod` 之上的 convenience layer（canonical 为 `prod`）；三者都不是
  新内容的 canonical 层，未登记 importer 前不扩展。`option_size` 已由
  `heap`/`mapping_str` 导入，`prod_size` 已由 `mutual_examples` 导入；`mem` 由
  `imperative/programs/ll_while.imp` 使用；`sat`/`smt` 是求解器支持，不是数学库。
- `sep_examples` 作为 umbrella 导入全部 A6；命名修复后可作为“A6 完整可加载”的证据。

### 10.6 机制使用

- **4 条公理**：`classical`、`eta_conversion`、`some_ax` 是 HOL 地基，
  `set_equal_iff` 是谓词/集合外延（kernel 没有 funext 原语）；四条都是 TCB。
  算术公理已清零，没有发现“用 axiom 直接声明一个常量/类型定义”的情况。
- **14 个 `const`**：3 个是内部原语（`Some`、`undefined`、`_VAR`），
  2 个是堆编码类方法（`to_val`/`from_val`），9 个是算术/序重载
  （`zero`/`one`/`of_nat`/`plus`/`minus`/`times`/`power`/`less_eq`/`less`）。
  算术重载都有具体类型定义；堆编码类的 6 条 `heap_encode` 实例定理已证明。
- **3 个 quotient**：`int`/`rat`/`real` 用了商类型机制，这是对的；
  `set`/`topology`/`filter`/`multiset` 用 `typeabbrev`
  是透明别名，不是带不变量的子类型。
- **5 个 class**：`ord`/`preorder`/`order`/`linorder` 是谓词化的序类，
  `nat`/`int`/`real`/`rat` 有实例定理；`rat` 的五条序实例已证明，
  表示层已修；`heap` 的 6 条 `heap_encode` 实例定理已证明。
- **`THE`/`SOME`/`undefined`**：`gcd`、`dist`、`integral`、`real_integral`、
  `floor`、`netlimit`、`log`、`pi`、`sqrt`、`lattice` 的 `sup_set`/`inf_set`、
  `itset` 等都用选择算子总化；`bst.del_min Tip`、`interval_tree.it_del_min Tip`
  和动态数组填充用 `undefined`。这些是“总函数 + 任意值”的定义方式，不是公理，
  但需要存在/唯一性定理和前置条件，否则规格会空洞。

### 10.7 清理顺序

1. **补机制**：`THE`/`SOME` 的存在唯一性前置条件（清理 `metric`/`realanalysis` 中无前提的用法）；HOL Light `new_basic_type_definition`。
2. **落实并列分支的归属决定**：`integral`/`realintegral`、`filter`/`metric`、
   `topology`/`metric` 的重复引理合并/迁移（§10.3、`manual/08_naming_structure.md`）。
3. **清 775 个 z3 步**：基础库与分析层的 z3 步逐条换成手写证明。
4. **最后处理 2,202 条无 proof 语句**：按理论/依赖顺序逐条补证明并重放。
