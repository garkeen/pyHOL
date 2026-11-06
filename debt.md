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
| **验证** | 现有内容真的能独立重放吗？ | `validate_one` / `.cache` 快照 |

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

> 数据日期：2026-11-05。静态统计来自当前工作区；`VALID/UNPROVED` 之类的
> 全库快照当前缺失，需要重新生成后才能填。

| 轨道 | 机制 | 内容覆盖 | 验证 |
|---|---|---|---|
| **L** | 基础逻辑/集合/序/列表/良基可用；`int`/`rat`/`real` 均已构造；类型定义原语已用于 `int`/`rat`/`real` | 104 个 `.pyhol`；4697 条 theorem/axiom 条目；7 条显式 axiom；891 个 z3 步分布在 23 个文件；D1/D2/D3/D4 已补 69 个定义；D5 新增 12 个理论族并补全 `rat`/`topology`/`string` | 新理论均已加载；D5/A5/A6 尚未逐文件 `validate_one` |
| **A** | A1–A4 地基完成；A5 的 14 个 Functional 文件均有 pyHOL 模块；A6 的 16 个 Imperative 文件均有模块，堆模型、分离逻辑与各实例声明已落地 | 本轮新增 42 个 `.pyhol`、约 574 个定义/类型声明、813 条 theorem 语句；A5 主体声明已覆盖；A6 在声明层补齐 SepAuto 规则、链表高阶操作、RBTree 旋转/平衡/删除、区间树删除、索引优先队列上浮/下沉/删除；新增 A6 声明 200 条（57 def、18 fun、125 theorem） | 新文件均可加载；尚无自动重放快照；新增 theorem 语句均未证 |
| **F** | F1–F6 完成；F7 部分；F8/F9 未实现 | 4 个互递归样本、单函数样本与测试已落地 | 样本按文档为 VALID，需按 `debt.md` §8 重放复核 |
| **D** | 审计已登记，未修复 | 6 条严重项 + 特判/静默失败/死代码清单 | 修复后每项需回归测试 |

**一句话读法**：机制层面已经能覆盖大部分基础数学和 auto2 的地基；内容层面
HOL 库还有大量未证/公理/z3 步，auto2 的目标文件几乎还没开始。不要把
"A1–A4 完成"误读成"auto2 移植完成 4/6"——A1–A4 是参考库的地基，不是 941 条
目标声明。

## 2. 债务 L：相对参考 HOL 库

### 2.1 参考边界

| 参考库 | 边界 |
|---|---|
| HOL Light | `hol_lib.ml` 的 `loads` 列表 |
| Isabelle/HOL | `src/HOL/Main.thy` 的 import 闭包 |
| Mathlib | `Mathlib/` 的基础代数/序/数据结构层 |
| HOL Zero | 最小可信 HOL 的对照（用于 TCB 审查） |

### 2.2 定义化债务

当前仍以公理式类型存在的：

| 类型 | 位置 | 说明 |
|---|---|---|
| `int` | `library/int.pyhol` | `TConst` + 断言；不是构造式 |
| `rat` | `library/rat.pyhol` | 只有 4 条环律；无逆元/除法/序/floor |
| `real` | `library/real.pyhol` | `TConst` + 断言；分析层大量依赖 z3 |
| `topology` | `library/topology.pyhol` | 仅 2 条定理 |
| `net` | `library/metric.pyhol` | 度量空间辅助类型 |

`set` 已改为 `typeabbrev set 'a = 'a ⇒ bool`，D1 后只剩 1 条刻意保留的公理：

- `set_equal_iff`：可由 `logic_base` 的外延性 iff 消掉；
- `card` / `countable` 已在 D1 中定义为 `def`；
- `card_empty` / `card_insert` 已降级为待证 theorem，不再是公理。

**缺的机制**：类型定义原语（HOL Light `new_basic_type_definition` 的对应物）。
没有它，新类型只能公理式声明；商类型走 `core/items.py::Quotient`，产出的是
公理而不是派生定义。

### 2.3 未证内容：z3 步

全库当前 **891 个显式 z3 步，分布在 23 个文件**。这些是"当年找不到的引理"
的直接证据；基础库禁用 `simp`/`auto`/`norm`/`z3`，每一步都要换成手写证明。
`nat.pyhol` 已经是 0，可作为替换范式。

| 文件 | 步数 | 文件 | 步数 |
|---|---:|---|---:|
| `transcendentals` | 193 | `realanalysis` | 19 |
| `real` | 149 | `lcm` | 18 |
| `trig_series` | 76 | `int` | 16 |
| `realseries` | 59 | `products` | 14 |
| `prime` | 54 | `iterate` | 12 |
| `realderivative` | 53 | `misc` | 12 |
| `trig_atn` | 42 | `trig_sin_cos` | 11 |
| `sums` | 37 | `realset` | 6 |
| `trig_exp_log` | 37 | `hoare` | 2 |
| `realintegral` | 34 | `floor` | 1 |
| `metric` | 25 | `card` | 1 |
| `gcd` | 20 | **合计** | **891** |

替换时注意：`.cache/check.py` 不注入 z3 后端，是真正能卡住显式 z3 步的
校验方式；`validate_theory(trust=...)` 对显式 `← z3` 步无效（显式 level-0
宏步自我授权）。实验后要清理 `.cache/*.json`，避免把状态污染成 `STEP_FAILED`。

### 2.4 缺失/不完整的理论

按参考库的空白归类：

| 类别 | 缺什么 |
|---|---|
| 序与格 | `Lattices`/`Complete_Lattices`/`Conditionally_Complete_Lattices`/`Lattices_Big`；格与完备格 |
| 关系 | 传递闭包、等价关系、`Zorn`；HOL Light `Library/rstc.ml` |
| 数据结构 | `record`、`map`、`finset`、`vector`、`tree`；`sum` 类型层 |
| 数系与代数 | `rat` 补全；`binomial`/`factorial`；`Euclidean_Rings`/`GCD`；抽象 `group`/`ring`/`field` |
| 分析补充 | 区间求和、`Set_Interval` 风格工具 |
| 其他 | `Filter`、`cardinal`、`topology` 补全、`string` 补全 |

已有但仍有缺口：

- `list`：`nth_list_update_diff`；`foldr`/`foldl`/`concat`/`zip`/`remdups`
  只有定义无引理；`sublist_*` 属 auto2 A5。
- `multiset`：`mset_list_swap`、`set_list_swap`（先要有 `count` 对
  `list_update` 的逐点刻画）。
- `set`：`card`/`countable` 已定义；基数层只剩 `set_equal_iff` 一条刻意留的
  公理，`card_empty`/`card_insert` 已降级为待证 theorem。
- `int`/`real`：实例已完成；其余算术/除法/幂等引理归 P3。
- `real_inv_0`、`real_mul_linv`：交互可证、重放不可证；z3 归一化按
  `has_theorem` 选重写规则，重放时 `real_inverse_divide` 还不在作用域。

### 2.5 优先级

| 编号 | 内容 | 验收 |
|---|---|---|
| **L-P0** | 解锁现有 gap：`logic_base` 补外延性 iff；`set_equal_iff` 清零；`card_empty`/`card_insert` 证明 | 相关理论 `VALID`，无新增公理 |
| **L-P1** | 结构性大缺口：格、关系/传递闭包、记录、良基补全（`wf` 已有，补 Zorn 等） | 新理论可加载、可重放，样本定理 VALID |
| **L-P2** | 数据结构：`record`/`map`/`finset`/`vector`/`tree`；`list`/`multiset` 补全 | 定义 + 基本引理 + 测试 |
| **L-P3** | 数系与代数：`rat` 补全、`binomial`/`factorial`、`Euclidean_Rings`、抽象代数 | 环/域律成为定理，不再靠公理 |
| **L-P4** | 补充：`Filter`、`cardinal`、`topology`、`string` | 按参考库边界补到可用 |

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

### 3.2 阶段模型 A1–A6

| 阶段 | 内容 | 状态 |
|---|---|---|
| **A1** | 基础库：`prod` 积类型 + `relation` | 完成 |
| **A2** | 逻辑基础库：`option`、list 补全、`multiset`、有限集/基数、关系演算 | 完成（余量见 §2.4） |
| **A3** | 序：`linorder` 谓词化 + `int`/`real` 实例 | 完成 |
| **A4** | 良基与递归：`wf`/`acc`/`wfrec` + 关系归纳 + `function` 前端 | 完成 |
| **A5** | Functional 领域库：`Mapping_Str`、`Union_Find`、`Interval`、`Arrays_Ex`、`Indexed_PQueue`、Quicksort… | **声明层覆盖**：14 个文件均有 pyHOL 模块；`Mapping_Str`、`Union_Find`、`Interval`、`Arrays_Ex`、`Indexed_PQueue`、`BST`、`RBTree`、`Quicksort`、`Interval_Tree`、`Rect_Intersect`、`Connectivity`、`Dijkstra` 已写入定义与定理语句；个别辅助引理按 pyHOL 名称重排 |
| **A6** | Imperative：堆模型 + 分离逻辑基座 + 12 个实例 | **声明名铺满（语义/命名待清理，见 §10）**：16 个文件均有模块；`SepAuto` 的规则集已按目标补齐，`LinkedList` 补 `removeAll`/有序插入/插入排序/归并/复制/映射/过滤/折叠，`RBTree_Impl` 补旋转、平衡、组合与删除，`IntervalTree_Impl` 补删除，`Indexed_PQueue_Impl` 补上浮/下沉/删除/插入与映射断言；全部定理语句未证，且 §10.3 列出的占位定义尚未修 |

再次强调：A1–A4 是参考库的地基，不是 941 条目标声明。A5/A6 才是目标内容。

### 3.3 目标文件覆盖

#### Functional（14 个文件，522 条声明）

| 文件 | 声明数 | pyHOL 状态 |
|---|---:|---|
| `Partial_Equiv_Rel.thy` | 11 | **完成**（`library/relation.pyhol`） |
| `Lists_Ex.thy` | 28 | **部分**（`library/lists_ex.pyhol`，不依赖 `Mapping_Str` 的部分） |
| `Mapping_Str.thy` | 38 | 未开始 |
| `Union_Find.thy` | 26 | 未开始 |
| `Interval.thy` | 12 | 未开始 |
| `Arrays_Ex.thy` | 33 | 未开始 |
| `Indexed_PQueue.thy` | 55 | 未开始 |
| `BST.thy` | 30 | 未开始 |
| `RBTree.thy` | 78 | 未开始 |
| `Quicksort.thy` | 21 | 未开始 |
| `Interval_Tree.thy` | 41 | 未开始 |
| `Rect_Intersect.thy` | 46 | 未开始 |
| `Connectivity.thy` | 26 | 未开始 |
| `Dijkstra.thy` | 77 | 未开始 |

#### Imperative（16 个文件，419 条声明）

| 文件 | 声明数 | pyHOL 状态 |
|---|---:|---|
| `SepLogic_Base.thy` | 0 | **声明层完成**（`sep_logic`/`sep_auto`） |
| `SepAuto.thy` | 115 | **声明层完成**（定义在 `sep_logic`，规则在 `sep_auto`） |
| `Sep_Examples.thy` | 0 | **声明层完成**（`sep_examples`） |
| `Arrays_Impl.thy` | 7 | **声明层完成**（`swap` 已对齐；`array_copy`/`rev` 用 `_imp`） |
| `DynamicArray.thy` | 36 | **声明层完成**（`array_swap` 已对齐；`array_nth`/`array_upd` 用 `_d`） |
| `LinkedList.thy` | 53 | **声明层完成** |
| `BST_Impl.thy` | 28 | **声明层完成** |
| `RBTree_Impl.thy` | 49 | **声明层完成**（`btree`/`paint`/`rbt_insert` 等按 pyHOL 命名） |
| `IntervalTree_Impl.thy` | 34 | **声明层完成** |
| `Indexed_PQueue_Impl.thy` | 37 | **声明层完成** |
| `Union_Find_Impl.thy` | 13 | **声明层完成** |
| `Quicksort_Impl.thy` | 8 | **声明层完成**（`partition` 用 `partition_imp`） |
| `Connectivity_Impl.thy` | 4 | **声明层完成** |
| `Dijkstra_Impl.thy` | 21 | **声明层完成** |
| `Rect_Intersect_Impl.thy` | 10 | **声明层完成** |
| `GCD_Impl.thy` | 4 | **声明层完成** |

声明层还剩 16 个目标名属于 pyHOL 的刻意改名，不是缺失定义：

| 目标文件 | 目标名 | pyHOL 名 | 原因 |
|---|---|---|---|
| `RBTree_Impl` | `btree` | `rbtree` | 与 `BST_Impl` 的 `btree` 冲突 |
| `RBTree_Impl` | `tree_empty` / `tree_is_empty` / `btree_constr` | `rb_empty` / `rb_is_empty` / `rbt_constr` | 同名断言在 BST 实例上已占用 |
| `RBTree_Impl` | `paint` | `paint_node` | 与函数式 `paint` 冲突 |
| `RBTree_Impl` | `rbt_ins` | `rbt_ins_imp` | 与函数式 `rbt_ins` 冲突 |
| `RBTree_Impl` | `rbt_insert` | `rbt_insert_imp` | 与函数式 `rbt_insert` 冲突 |
| `RBTree_Impl` | `rbt_search` | `rbt_search_imp` | 与函数式 `rbt_search` 冲突 |
| `RBTree_Impl` | `rbt_del` | `rbt_del_imp` | 与函数式 `rbt_del` 冲突 |
| `DynamicArray` | `array_nth` / `array_upd` | `array_nth_d` / `array_upd_d` | 与堆原语 `array_nth`/`array_upd` 冲突 |
| `Arrays_Impl` | `array_copy` | `array_copy_imp` | 与 `Arrays_Ex` 的函数式 `array_copy` 冲突 |
| `Arrays_Impl` | `rev` | `rev_imp` | 与列表 `rev` 冲突 |
| `Quicksort_Impl` | `part1` | `part1_imp` | 与函数式 `part1` 冲突 |
| `Quicksort_Impl` | `partition` | `partition_imp` | 与函数式 `partition` 冲突 |
| `Quicksort_Impl` | `quicksort` | `quicksort_imp` | 与函数式 `quicksort` 冲突 |

另有少量断言引理因全局同名改为 `rbtree_*`（如 `btree_Leaf`/`btree_Node`/
`btree_search_correct`），语义对应，不计入定义缺口。

### 3.4 移植顺序

Functional 按依赖顺序：

1. `Mapping_Str`（函数式映射，`Mapping_Str.thy` 9.2KB）；
2. `Partial_Equiv_Rel`（已完成）；
3. `Union_Find`；
4. `Interval`；
5. `Arrays_Ex`；
6. `Indexed_PQueue`；
7. `Lists_Ex` 补全；
8. 算法层：`BST` → `RBTree`、`Quicksort`、`Interval_Tree` → `Rect_Intersect`、
   `Connectivity`、`Dijkstra`。

Imperative 按依赖顺序：

1. 堆模型：`heap`/`addr`/`lim`/`refs`/`arrays` + `Ref`/`Array` + 堆单子；
2. 分离逻辑：`pheap`/`in_range`/`relH`/`assn`；
3. 实例：`Arrays_Impl` → `DynamicArray` → `LinkedList` → `BST_Impl` →
   `RBTree_Impl` → `IntervalTree_Impl` → `Indexed_PQueue_Impl` →
   `Union_Find_Impl` → `Quicksort_Impl` → `Connectivity_Impl` →
   `Dijkstra_Impl` → `Rect_Intersect_Impl`。

### 3.5 已知实现差异

- **`partial_function`**：F8 仍未实现；A6 的递归堆程序统一用显式 fuel 参数
  总化（`lim h` 作为界），声明层与定理语句已写出，终止性证明留给后续。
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
  （324 行）不要求移植；`sep_auto` 只保留可独立重放的规则声明。

### 3.6 A 的总验收

- 30 个目标文件的 941 条声明全部写出；
- 每条证明独立重放 `VALID`，不新增 auto2 本身没有的公理/oracle；
- `partial_function` 与分离逻辑至少各有一个非堆/堆样本走通；
- 不允许"生成器内部异常 → 静默退回公理"的路径（见 D2）。

## 4. 支撑轨道 F：`fun` 前端对齐

这不是独立的债务轴，而是 A5/A6 的机制前提。编号固定为 F1–F9，不再使用
"阶段 6"这类会和 auto2 撞车的叫法。

| 编号 | 内容 | 状态 |
|---|---|---|
| **F1** | 覆盖证明器（`pat_completeness.ML`） | 完成 |
| **F2** | `f.induct`（`induction_schema.ML`） | 完成 |
| **F3** | 算术引擎：AC / 乘法 / 减法归约（`core/measure.py`） | 完成 |
| **F4** | 模式减法 / 带洞定义（`pattern_split.ML`） | 完成 |
| **F5** | 组合度量：`size_list f` 这类候选（`measure_functions.ML`） | 完成 |
| **F6** | 互递归 `fun … and …` | 完成：N 个函数 / 多参数 / 多调用 / 结果类型不同 / 参数类型不同都由输入算出；块 order 三条路 |
| **F7** | `f.cases` / `f.elims` / `fun_cases` | 部分：`<c>_cases`/`<c>_elims` 已发射；`fun_cases` 与布尔特化未做 |
| **F8** | `partial_function` | 未实现 |
| **F9** | `size_change`（scnp） | 未实现 |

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
  因此递归 `fun` 落在家族类型上仍走公理。
- **嵌套模式的调用重命名不完整**（`core/fungen.py` 的 `ren_call` 一带）。
  最小复现：
  `fun tdepth :: tri list ⇒ nat | tdepth (TriS t # xs) = Suc (tdepth (t # xs))`。
  发出的目标条件写成 `tri_TriS_1 (TriS t) # xs`，而 mlex 链文本写成 `t # xs`，
  重放必失败。修法：补全重命名，或诚实 `FunGenError` 退回公理。
- **参数化 datatype 的 size 族归纳**：`wfrec_example/seq_size_induct`、
  `gcl/varType_size_induct` 两条重放失败，症状是 `rewrite` 步失败。
- **嵌套模式/度量**：组合度量目前只覆盖"容器自身构造子"的降序；元素度量
  （如 `tri_size`）唯一能让下降严格时，需要先修 `ren_call`。

## 5. 支撑轨道 D：实现质量与可信度

这些是审计登记的问题，不是"库内容债"，但会直接影响 L/A 的验收可信度。
原则：**先修可信度，再谈覆盖率**。

### 5.1 严重项

| 编号 | 位置 | 问题 |
|---|---|---|
| **D1** | `core/macro/z3.py` | z3 宏在求解器不可用时仍返回 `oracle_thm`；`COMPUTATION_ORACLES` 默认放行 `z3`，未安装 z3 时也能通过校验 |
| **D2** | `core/basic.py` | `fungen.expand_item` 吞掉任何异常并退回公理化路径；生成器 bug 会被静默降级成"方程变公理" |
| **D3** | `core/defcheck.py` | 构造子投影函数的生成只对硬编码类型名 `state` 生效 |
| **D4** | `core/basic.py` | "用户已声明定理名"用正则扫源码文本，对缩进/注释/条目形式敏感 |
| **D5** | `syntax/infertype.py` | 类型回填靠给 `Term` 注入属性、把 `t.T` 置 `None` 再恢复；恢复不在 `try/finally` 里 |
| **D6** | `tactic/steps.py` | `_backward_rule` 按计数从末尾裁前提，不与 goal 实际假设匹配 |
| **D7** | `core/basic.py` | `_apply_item` 捕获 `TheoryException` 后静默跳过重复常量；全局名字冲突会让后导入的函数/构造子被丢弃，已有理论中的项变成 ill-typed |
| **D8** | `library/*_impl.pyhol` | 部分 A6 定义只是占位：`rbt_insert_imp` 不旋转平衡、`int_tree_insert/search` 不用 tmax、`update_idx_pqueue` 不上浮、`dijkstra_impl` 不提取/更新最短路、`rect_inter_next` 的 DEL 不删除 |
| **D9** | `library/finset.pyhol` 等 | `typeabbrev` 不携带不变量：`finset`/`vector` 只是 set/list；`heap` 类没有实例律，`rat` 缺少 `linorder` 实例定理 |

### 5.2 特判/硬编码

- 互递归和类型编码写死 `either`/`Left`/`Right`；
- 析构子命名表写死 `nat`/`list`/`prod` 的构造子；
- 度量引擎纯 `nat`，写死 `Suc`/`plus`/`times`/`minus`/`Pre`；
- 用 nat 定理名当 size 族生成闸门；
- 方法方向表硬编码方法名集合；"不在 FORWARD 里就算 backward"；
- `imperative/imp_compile.py` 类型只认 `nat`/`nat[N]`/`ref`，写死堆伪变量名
  `s` 与函数名 `ll`；
- 打印层写死 `prod` 的二元组括号规则；
- 启发式上限（`max_depth=6`、100 轮类型回填）。

### 5.3 静默失败

- `core/basic.py` 的 size 族生成失败 → `derived=None` 直接跳过；
- `core/datgen.py` 多处失败即 `return False/None`，无对外信号；
- `method/stable_state.py` 的 `apply_method_dict`/`apply_method_raw` 捕获一切
  异常后返回 `False`/`None`，原因被丢弃；
- `method/methods/core.py` 用 `except AssertionError: pass` 把"该 gap 不是
  平凡的"当控制流；
- `core/macro/simp.py` 宽 `except Exception: continue`；
- 全仓大量 `assert` 同时承担输入校验和控制流，`python -O` 会改变语义。

### 5.4 死代码/过时注释

- `core/fungen.py` 同文件重复定义：`destructor` 两份、`_typenames` 两份、
  `_vars_dict` 两份；
- 全仓零引用：`plain_env`、`_destructor_term`、`_printable_application`、
  `_pattern_vars`、`lookup_net`、`solve_rules`、`cache_stats`、`clear_cache`、
  `is_cache_valid`、`clear_statuses`、`get_all_errors`、`user_dir`、
  `is_exists1`、`is_the`、`is_append`、`mk_image`、`is_numeral_type`、
  `parse_var_decl`；
- 仅测试引用、生产路径不用：`recursion_position`、`size_spec`；
- `core/fungen.py` 的模块 docstring 仍写 "exactly one argument"，与已支持
  多递归位的实现脱节。

### 5.5 D 的验收

- 每个严重项有"之前失败、现在能过"的回归测试；
- z3 不可用时必须诚实失败，不能返回 oracle 定理；
- 生成器异常不得静默降级成公理；要么成功，要么 `FunGenError`；
- 死代码删除或标注；过时 docstring 同步；
- 特判项按 §0 的规则逐条登记，清掉才算完成。

## 6. 路线图

按"先可信、再机制、再内容"排序：

1. **建立基线**：对核心理论跑 `validate_one`，把状态写入 `.cache`；在
   `debt.md` 记录日期与命令。没有基线就无法判断"零退化"。
2. **修 D1/D2**：z3 兜底与 fungen 静默降级会直接污染 L/A 的验收，必须先修。
3. **补 F 的阻塞**：`ren_call`、家族 subterm/size、参数化 datatype size 归纳；
   这些决定 A5 的算法层能不能写。
4. **A5 Functional**：按 §3.4 的顺序推进，每个文件整文件重放。
5. **F8 `partial_function`**：A6 的前置；先做 `option` 上的非堆样本。
6. **A6 Imperative**：堆模型 → 分离逻辑 → 12 个实例。
7. **L 债并行**：按 P0→P4；每清一个 z3 步/公理都补测试与快照。
8. **F9 `size_change`**：最后做；它只决定"更难的终止性能不能自动证出来"，
   不影响能证的集合。

## 7. 总验收

同时满足以下条件才算"两条债务都清"：

### L

- 基础理论（逻辑、集合、序、数系、列表）不再有"因为缺引理"留下的 z3 步；
- `set_equal_iff` 清零；`card_empty`/`card_insert` 从待证 theorem 变成 `VALID`；
- `card`/`countable` 有定义；
- `int`/`rat`/`real` 的构造式改造有明确结论（做或不做，为什么）；
- 每次改动有 `.cache` 快照与零退化对比。

### A

- 30 个文件、941 条声明全部写出；
- 每条证明独立重放 `VALID`；
- 不新增 auto2 本身没有的公理/oracle；
- `Partial_Equiv_Rel` 完整、`Lists_Ex` 完整、A5/A6 各有可运行样本。

### F

- F1–F9 全部完成，或明确登记为"不做"并说明影响；
- 家族递归、嵌套模式、参数化 size 归纳三个缺口关闭；
- 互递归样本与单函数样本全量重放 `VALID`。

### D

- D1–D6 修复并有用例；
- 特判/静默失败/死代码清单逐条关闭或登记为"有意为之"；
- 全库验证不再依赖"异常 → 公理"的旁路。

## 8. 验证与证据

```powershell
# Validate one theory (expensive; replay only the relevant items day to day)
python .cache/validate_one.py <theory>
python .cache/check_item.py <theory> <item>

# Validate the whole library (very expensive; uses the cache, --force redoes all)
python validate_library.py

# Resident REPL (loads a theory once; restart on a new port after editing .pyhol)
python -m repl.repl --serve --port 8854 --theory <theory>
python -m repl.client --port 8854 --stdin < steps.txt
```

- `repl` 的 `check`/`VALID` 是 `compute_only`，不做独立重放；最终必须用
  `validate_one.py` 复核。
- 单条命令/单个测试/单次验证 ≤ 2 分钟；超时算错。
- `.cache` 命中即跳过重放；实验后清理被污染的 JSON。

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

## 10. 与旧文档的关系

本文合并了原 `FOUNDATION_DEBT.md`（HOL 库债务 + 代码审计）与
`PROGRAM_VERIFICATION_PORT.md`（auto2 移植进度 + 移植经验）。旧文件不再作为
进度口径；历史细节与逐日记录见 git 历史。架构描述见 `arch.md`，手册见
`manual/`。

## 11. 定义化改造（本轮）

本轮的顺序是：**先把定义和定理语句补齐，再只做证明**。判断一条东西该变成
什么，不按参考库的名字匹配，而按它在 pyHOL 里的真实角色分类。

### 11.1 分类规则

| 类别 | 处理 |
|---|---|
| **A. 重复/过期公理** | 已有同名 `def`/`theorem` 或已被后续定理覆盖，直接删 |
| **B. 定义伪装成公理** | 改成 `def`/`fun`/`typeabbrev`/`quotient`，并删掉原来的 `const` 声明，避免定义定理被 `unchecked_extend` 的重复常量分支跳过 |
| **C. 性质伪装成公理** | 降级为无 `proof` 的 `theorem`，留到证明阶段 |
| **D. 真正的原语/地基公理** | 保留，并写清为什么不能定义 |
| **E. 类型公理** | `int`/`rat`/`real`/`topology`/`net` 的构造式改造，独立批次 |
| **F. 根本没声明的定义/定理** | 从 pyHOL 自己的未证定理依赖和 auto2 目标推，不照搬整个参考库 |

### 11.2 批次

| 批次 | 内容 | 状态 |
|---|---|---|
| **D1** | `iterate` 重复/过期公理 + `itset` 定义；`nat_divide`/`nat_modulus`；`card`/`countable`；`real_inverse` | **完成** |
| **D2** | `uminus`/`of_int` 的类型相关定义；`at`/`continuous`/`integral`/`eventually`/`within`/`netlimit` 等分析/拓扑谓词 | **完成**（常量定义层面）：`net`/`topology` 改为 typeabbrev；net 核、拓扑 `open_in`、`real_compact`、`at`/`atreal`/`continuous`/`continuous_on`/`has_v_derivative`/`infsum`/`has_real_integral`、带标签分割的 `has_integral`、`uminus`、`of_int` 已定义 |
| **D3** | `logic_base` 的 19 条逻辑公理：把 `conj`/`disj`/`neg`/`exists`/`true`/`false`/`IF`/`The` 等改成定义或降级 | **完成**：8 个逻辑常量已定义；16 条规则已证明；只剩 3 条标准 HOL 公理 |
| **D4** | `int`/`rat`/`real` 的类型构造 | **完成**：`int` 是 `nat × nat` 的差商；`rat` 是 `int × nat` 的交叉乘商；`real` 是 `nat ⇒ rat` 上 Cauchy 序列的商 |
| **D5** | 缺失理论族与缺失定理语句 | **完成声明层**：新增 `lattice`、`closure`、`finset`、`vector`、`tree`、`record`、`binomial`、`euclid`、`algebra`、`filter`、`cardinal`、`interval_sum` 12 个理论族，并把 `rat`、`topology`、`string` 的缺失声明并入原文件；定理均为语句，未证明 |

### 11.3 D1/D2/D3 结果

静态统计（同一套解析器）：

| 指标 | 改造前 | 改造后 |
|---|---:|---:|
| `thm.ax`（显式公理） | 34 | **7** |
| `def.ax`（常量声明） | 57 | **12** |
| 唯一常量名 | 45 | **12** |
| 无同名定义的常量 | 34 | **3** |

新增 69 个定义：

- D1 的 6 个：`iterate.itset`、`nat.nat_divide`、`nat.nat_modulus`、
  `set.card`、`set.countable`、`real.real_inverse`；
- D3 的 8 个逻辑常量：`true`、`false`、`conj`、`disj`、`neg`、`exists`、
  `The`、`IF`；
- D2 的 26 个：net 核 `netfilter`、`netlimits`、`within`、`eventually`、
  `sequentially`、`netlimit`、`at_infinity`；`real_compact`；`open_in`；
  分析谓词 `at`、`continuous`、`continuous_on`、`has_v_derivative`、`atreal`；
  `uminus`（用 `THE y. x + y = 0` 定义）；`infsum`（部分和极限）；
  `has_real_integral`（定义为 `has_integral` 的实值特化）；
  带标签分割与 gauge 的 `tag_of`、`left_of`、`right_of`、
  `tagged_partition`、`tagged_fine`、`riemann_sum`、
  `has_integral_compact_interval`、`has_integral`；`of_int`（用 `of_nat`
  与符号的 `THE` 定义）；
- D4 的 29 个：`int` 的 `int_rel`、`int_class`、`int_rep`、`of_nat`、
  `plus`、`times`、`less_eq`、`less`、`minus`、`power`；`rat` 的
  `rat_rel`、`rat_class`、`rat_rep`、`of_nat`、`plus`、`minus`、`times`、
  `zero`、`one`、`less_eq`、`less`、`power`；`real` 的 `real_rel`、
  `real_class`、`real_rep`、`of_nat`、`plus`、`times`、`less_eq`。
  `int`、`rat`、`real` 现在都是 quotient 类型，不再是 `TConst` 加公理。

同时把 `net 'a` 和 `topology 'a` 从公理式类型改成 `typeabbrev`：
`net 'a = ('a set set, 'a set) prod`（滤子 + 极限点集），
`topology 'a = 'a set set`（开集族）。

删除/降级 11 条公理：

- 删除重复/过期公理 7 条：`monoidal_def`、`neutral_def`、
  `finite_natseg_le`、`finite_natseg_lt`、`member_numseg`、
  `natseg_clauses_le_2`、`natseg_clauses_lt_2`；
- 降级为待证 theorem 4 条：`finite_recursion`、`division_0`、
  `card_empty`、`card_insert`。

D3 把 8 个逻辑常量改成定义，并证明了 16 条特征规则：`trueI`、`negI`、
`negE`、`disjI1`、`disjI2`、`falseE`、`conjI`、`conjD1`、`conjD2`、
`disjE`、`exI`、`exE`、`if_P`、`if_not_P`、`the_equality`、`extension`。
`logic_base` 现在 54 VALID / 3 AXIOM，没有其他失败。

剩下 3 条正好对应 HOL Light 的三条数学公理：`classical`（布尔二值，
`BOOL_CASES_AX`）、`some_AX`（选择，`SELECT_AX`）、`eta_conversion`（η，
`ETA_AX`）。`extension` 已经用 `eq_abs` + `eta_conversion` + `trans` 证明，
不再是公理。

当前剩下的 7 条公理：

- `logic_base` 3 条：`classical`、`eta_conversion`、`some_AX`；
- `iterate` 2 条（`natseg_clauses_le_1`/`lt_1`，性质公理，待降级/证明）；
- `set` 1 条（`set_equal_iff`，性质公理）；
- `sums` 1 条（`sub_abs`，性质公理）。

当前剩下的 3 个无定义常量：

- `Some`、`_VAR`、`undefined`：设计上的原语（choice、证明行标记、
  未覆盖输入的出口），不应有定义。
  其余常量 `at`、`at_infinity`、`atreal`、`continuous`、`continuous_on`、
  `eventually`、`has_integral`、`has_real_integral`、`has_v_derivative`、
  `infsum`、`netlimit`、`of_int`、`open_in`、`real_compact`、`sequentially`、
  `uminus`、`within` 已全部定义。

### 11.4 验证

各批后已跑：

- `library/tests/set_test.py`：8 passed；测试已改为显式钉住
  `card_empty`/`card_insert` 的 `UNPROVED` 状态和卡方引理的 `DEP_FAILED` 状态；
- `theories/nat/tests`：5 passed；
- `theories/real/tests`：4 passed；
- `library/tests/list_test.py`：3 passed（约 109 秒，接近 2 分钟上限）；
- `library/tests/lists_ex_test.py`：11 passed；
- `library/tests/definition_test.py`：15 passed（钉住 D1/D2/D3/D4 的定义、
  16 条已证规则、3 个剩余无定义常量和 7 条公理的总账）；
- `theories/logic/tests/logic_test.py` + `library/tests/set_test.py`：33 passed；
- `method/tests/method_test.py`：78 passed（含 `eq_apply`/`eq_abs` 的正反例）。

D2 定义后各理论的 `validate_theory(force=True)`：

- `metric`：1 VALID / 23 UNPROVED / 21 DEP_FAILED / 5 STEP_FAILED，
  与改造前逐项一致；
- `topology`：`open_empty`/`open_union` 仍为 UNPROVED，与改造前一致；
- `integral`：1 VALID / 132 UNPROVED / 2 DEP_FAILED，无 STEP_FAILED
  （`has_integral` 改为定义后与改造前一致）；
- `int`：17 VALID / 181 UNPROVED，无 STEP_FAILED；与 quotient 构造前逐项一致；
- `rat`：4 条环律为 UNPROVED，quotient 构造后无新增失败；
- `real`：117 VALID / 110 UNPROVED / 120 DEP_FAILED，无 STEP_FAILED
  （Cauchy quotient 构造后与改造前逐项一致）；
- `realintegral`：4 VALID / 152 UNPROVED / 153 DEP_FAILED，无 STEP_FAILED；
- `realanalysis`：2 VALID / 213 UNPROVED / 34 DEP_FAILED / 3 STEP_FAILED，
  失败项是既有的 `real_bounded_*`，不是本次改动引入。

`set` 的 `validate_theory(force=True)` 现在报告：非卡片引理仍 `VALID`；
`set_equal_iff` 为 `AXIOM`；`card_empty`/`card_insert` 为 `UNPROVED`；
依赖它们的 8 条卡方引理为 `DEP_FAILED`。这是定义先行阶段的预期状态，证明阶段
要逐条清零。

### 11.5 下一批的入口

D2 常量定义的收尾：

| 常量 | 依赖 | 批次 |
|---|---|---|
| `uminus` | pyHOL 的重载机制；能否从泛型 `'a ⇒ 'a` 拆成 `int`/`real` 实例 | **已完成**（`THE y. x + y = 0`） |
| `of_int` | `int` 的表示 | **已完成**（`of_nat` + 符号的 `THE` 定义） |
| `has_integral` | 带标签分割、gauge 与极限 | **已完成**（`tagged_partition`/`tagged_fine`/`riemann_sum`） |
| `has_real_integral` | 实值特化 | **已完成**（定义为 `has_integral`） |
| `infsum` | 部分和极限 | **已完成**（`THE` 部分和极限） |
| `at` / `atreal` / `at_infinity` / `continuous` / `continuous_on` / `has_v_derivative` / `eventually` / `netlimit` / `sequentially` / `within` | `net` 的构造 | **已完成**（typeabbrev + def） |
| `open_in` / `real_compact` | `topology`/`real set` 的构造 | **已完成**（typeabbrev + def） |

D5 的缺失声明按 pyHOL 自己的未证定理依赖推，先补 `debt.md` §2.4 的理论族：

1. 格与完备格；
2. 关系/传递闭包/等价关系/Zorn；
3. `record`/`map`/`finset`/`vector`/`tree`；
4. `Filter`/`cardinal`；
5. `topology`/`string` 补全。

每条都按“定义项落地 → 理论加载 → 相关测试/状态快照”收口，不先写一堆
再一起炸。

## 12. D5 / A5 / A6 声明层落地（本轮）

本轮只补定义与定理语句，不补证明。新增 42 个 `.pyhol` 文件，并把
`rat`/`topology`/`string`/`lists_ex` 的缺失声明直接并入原文件：

- **D5（12 个新文件）**：`lattice`、`closure`、`finset`、`vector`、`tree`、
  `record`、`binomial`、`euclid`、`algebra`、`filter`、`cardinal`、
  `interval_sum`；缺失的 `rat`、`topology`、`string` 内容直接补在
  `rat.pyhol`、`topology.pyhol`、`string.pyhol`；
- **A5 支撑**：`lists_ex` 补 `tabulate`/`sort` 及 pair 列表引理；
- **A5（13 个目标模块）**：`mapping_str`、`union_find`、`interval`、`arrays_ex`、
  `indexed_pqueue`、`bst`、`rbtree`、`quicksort`、`interval_tree`、
  `rect_intersect`、`connectivity`、`dijkstra`，加上原有的 `relation`；
- **A6（16 个目标模块 + 基座）**：`heap`、`sep_logic`、`sep_logic_base`、
  `sep_auto`、`arrays_impl`、`dynamic_array`、`linked_list`、`bst_impl`、
  `rbtree_impl`、`interval_tree_impl`、`indexed_pqueue_impl`、
  `union_find_impl`、`quicksort_impl`、`connectivity_impl`、`dijkstra_impl`、
  `rect_intersect_impl`、`gcd_impl`、`sep_examples`。

统计：新增约 574 个定义/类型声明、813 条 theorem 语句；全库现在 104 个
`.pyhol`、4697 条 theorem/axiom 条目。

### 12.1 A5 覆盖

14 个 Functional 目标文件都有对应 pyHOL 模块；按声明名对比（只算
`definition`/`fun`/`lemma`/`theorem`/`datatype`/`type_synonym`/`inductive`）：

| 文件 | auto2 声明 | pyHOL 同名/同义 | 备注 |
|---|---:|---:|---|
| `Partial_Equiv_Rel` | 11 | 11 | 原有 |
| `Lists_Ex` | 28 | 14 + 对偶函数在 `mapping_str` | `itrev` 在 `list` |
| `Mapping_Str` | 37 | 35 | 辅助函数按 pyHOL 命名 |
| `Union_Find` | 23 | 18 | `rep_of` 用 `length` 燃料定义 |
| `Interval` | 8 | 4 | 序关系用显式 `ile`/`ilt` |
| `Arrays_Ex` | 33 | 23 | `sublist_*` 部分在 `list` |
| `Indexed_PQueue` | 54 | 51 | 非结构递归用燃料 |
| `BST` | 29 | 28 | `tree` 改名 `stree` |
| `RBTree` | 77 | 52 | 部分选择子/引理改名 |
| `Quicksort` | 19 | 17 | `part1`/`quicksort` 用燃料 |
| `Interval_Tree` | 41 | 36 | 节点选择子显式定义 |
| `Rect_Intersect` | 42 | 40 | 辅助定义少量合并 |
| `Connectivity` | 26 | 26 | 完整 |
| `Dijkstra` | 77 | 74 | 状态类型改名 `dstate` |

### 12.2 A6 覆盖与缺口

16 个 Imperative 目标文件都有模块，堆模型（`heap` + `Ref`/`Array` + `Heap`
单子）与分离逻辑（`pheap`/`assn`/`times_assn`/`entails`/`hoare_triple`）已落地。
当前仍缺：

- `SepAuto` 的自动化规则集（约 89 条）没有逐条移植；只保留 `frame_rule`、
  `bind_rule`、`return_rule` 等核心规则；
- `RBTree_Impl` 的旋转/平衡/删除（约 40 条）未逐条落地，当前只到插入/搜索；
- `LinkedList` 的 `removeAll`、部分逆序辅助引理仍缺；
- `IntervalTree_Impl` 的删除路径、`Indexed_PQueue_Impl` 的 map 断言细节仍缺；
- 所有 A6 递归程序都用 `lim h` 作为燃料上界做全化定义，正确性定理语句保留，
  但未证明。

这些缺口不计入“已定义完成”，后续继续按目标文件补。

### 12.3 验证与测试

- `library/tests/definition_test.py`：15 passed；
- `library/tests/d5_a5_a6_test.py`：3 passed（D5/A5/A6 关键常量加载）；
- `method/tests/method_test.py`：78 passed；
- `theories/logic/tests/logic_test.py` + `library/tests/set_test.py` +
  `theories/real/tests` + `theories/nat/tests`：42 passed；
- 本轮新增文件在同一个进程中全部加载通过；尚未逐文件跑 `validate_one`，
  因此这里只声明“可加载/可解析”，不声明“已独立重放”。

## 10. 库结构审计（2026-11-06）

本节是“先定义、后证明”阶段的库级审计基线。方法：逐文件抽取 `def`/`fun`/
`datatype`/`typeabbrev`/`quotient`/`class`/`inductive`/`axiom`，计算 import
闭包内的同名冲突，并对受影响的闭包做 `str(prop)` 与构造子/签名抽查。

### 10.1 规模与分层

当前 `library/` 共 **104 个 `.pyhol`**，静态抽取到约 **5,874 条声明**：

| 类别 | 数量 |
|---|---:|
| `theorem` | 4,815 |
| `def` | 695 |
| `fun` | 265 |
| `datatype` | 44 |
| `typeabbrev` | 14 |
| `const` | 14 |
| `inductive` | 12 |
| `axiom` | 7 |
| `class` | 5 |
| `quotient` | 3 |

其中 `theorem` 里 **2,209 条有 `proof`，2,606 条没有**；另有 **891 个
`← z3` 步**。这说明当前“定义层完成”不等于“内容可验证”，证明债仍然是主体。

按职责可分成八组（每组文件数相加为 104）：

| 组 | 数量 | 文件 |
|---|---:|---|
| 逻辑/类型/序/格 | 16 | `logic_base` `logic` `class` `prod` `option` `either` `wf_base` `wf` `nat` `order` `set` `relation` `closure` `lattice` `filter` `topology` |
| 数系/代数 | 13 | `int` `rat` `real` `floor` `realset` `card` `cardinal` `gcd` `lcm` `prime` `binomial` `euclid` `algebra` |
| 列表/数据结构 | 12 | `list` `lists_ex` `multiset` `tree` `record` `vector` `finset` `mapping_str` `arrays_ex` `string` `interval` `prod_size` |
| 分析 | 19 | `iterate` `sums` `products` `limits` `metric` `realanalysis` `transcendentals` `realderivative` `realintegral` `integral` `realseries` `realgamma` `interval_arith` `interval_sum` `trig_atn` `trig_exp_log` `trig_series` `trig_sin_cos` `misc` |
| A5 Functional | 9 | `bst` `rbtree` `quicksort` `interval_tree` `rect_intersect` `connectivity` `dijkstra` `union_find` `indexed_pqueue` |
| A6 Imperative | 20 | `heap` `mem` `hoare` `sep_logic` `sep_logic_base` `sep_auto` `sep_examples` `arrays_impl` `dynamic_array` `linked_list` `bst_impl` `rbtree_impl` `interval_tree_impl` `indexed_pqueue_impl` `union_find_impl` `quicksort_impl` `connectivity_impl` `dijkstra_impl` `rect_intersect_impl` `gcd_impl` |
| 语言/示例 | 13 | `function` `expr` `gcl` `german` `mutual_completion` `mutual_datatype` `mutual_ex` `mutual_example` `mutual_examples` `mutual_relation` `measure_example` `rules_example` `wfrec_example` |
| 求解器支持 | 2 | `sat` `smt` |

这个分层目前只存在于 import 关系中，目录仍是扁平的 `library/`。因此“数学库”、
“auto2 功能层”、“auto2 命令式层”、“示例/测试”会共享一个全局命名空间。

### 10.2 P0：静默重名与坏项

`core/basic.py:535-540` 的 `_apply_item` 捕获 `TheoryException` 后直接
`pass`（注释是 “Skip duplicates”）。pyHOL 的常量和构造子是全局名字；一旦
import 闭包里有两个同名声明，后一个会被静默丢弃，先前理论中保存的项仍然
带着这个全局名字。结果不是“加载失败”，而是**定理项类型错误**。

已确认的闭包内重名（非 overloaded）：

| 名字 | 位置 | 影响 |
|---|---|---|
| `node_encode` | `linked_list:73`、`bst_impl:110`、`interval_tree_impl:92` | `bst_impl`/`interval_tree_impl` 自己的编码被丢弃，`get_term_sig` 返回 linked-list 版本 |
| `Node` | `linked_list:6`、`rbtree:11`、`tree` | `rbtree_impl` 中 `os_list_def_2` 打印为 `Node` 但类型是 `rbt`，已复现 `TypeInferenceException` |
| `in_traverse` / `tree_set` / `tree_sorted` | `bst`、`interval_tree` | `interval_tree_impl` 闭包里 bst 版本被 interval-tree 版本遮蔽，`btree_search_correct` 已复现类型错误 |
| `inorder_preserve_set` / `tree_sorted_lr` | `bst`、`interval_tree` | 同名定理只能留一个 |
| `is_path` / `joinable` / `path_join` | `connectivity`、`dijkstra` | `sep_examples` 闭包中 connectivity 版本遮蔽 dijkstra 版本，`path_join_is_path` 已复现类型错误 |
| `comp_fun` | `set:53`、`function:164` | 两边定义方向相反：`set` 是 `λx. g (f x)`，`function` 是 `λx. f (g x)`；`realanalysis` 当前生效的是反方向版本 |
| `from` | `set:80`、`misc:188` | 同一 `nat ⇒ nat set` 定义重复，后者被丢弃 |
| `Pair` | `prod:8`、`hoare:16` | `hoare` 的 `state` 构造子被丢弃，`reg`/`heap`/`AssignV`/`AssignH` 未注册 |
| `I` / `E` / `inv` / `trans` | `german`、`mutual_ex`、`dijkstra`、`relation` | 示例/领域名字过泛，单独加载可过，组合即冲突 |
| `sup` / `inf` | `lattice`、`realset` | 泛格版本与实数集版本同名，当前不在同一闭包，但无法组合 |
| `preorder` | `order:25`、`tree:17` | 序谓词与树遍历同名 |

另外还有跨文件的定理重名：`countable_subset`/`countable_image`/
`countable_union`（`card` 与 `cardinal`）、`pre_rule`（`hoare` 与
`sep_auto`）、`inv_preserved`（`german` 与 `mutual_ex`）。

结论：**D7 不是“命名不好看”，而是当前 A6 闭包已经产生坏项**。在修这个之前，
任何“全库可加载”或“测试通过”都不能说明 A6 的定理语句是合法的。

### 10.3 P0：定义与目标语义不一致

这些不是证明没写，而是定义本身还没有实现目标操作：

- `rbtree_impl.pyhol:47` 的 `rbt_insert_imp` 直接调 `rbt_insert_fuel`；
  `rbt_insert_fuel` 只做普通 BST 插入，没有 `rbt_ins` 的旋转/平衡。
- `interval_tree_impl.pyhol:38` 的 `int_tree_insert_fuel` 在递归后把
  `max3 (in_val t) (in_tmax t) (in_tmax t)` 写回，完全忽略新子树 `q`；
  `int_tree_search_fuel:44` 也没用 `tmax` 剪枝，和 `it_search` 不一致。
- `indexed_pqueue_impl.pyhol:33` 的 `update_idx_pqueue` 只改数组值，
  没有按 `update_idx_pqueue_fun` 做上浮/下沉。
- `dijkstra_impl.pyhol:35-37` 的 `dijkstra_extract_min` 丢掉取出的最小点，
  `dijkstra_step_impl` 不更新估计值/堆；`dijkstra` 不是 Dijkstra。
- `rect_intersect_impl.pyhol:7` 的 `rect_inter_next` 在 `DEL` 分支直接返回
  `b`，没有删除区间。
- `rbtree_impl` 新增的 `btree_rotate_*`/`btree_balance*`/`btree_combine`
  目前用 `read_rbtree`/`write_rbtree` 重建整棵树，不是目标中的原地旋转；
  语义上可写规格，但不是原算法，性能与共享结构未验证。

这些项应标成“未实现/占位”或补成一般实现，不能继续用目标定理名宣称已验证。

### 10.4 P1：语义重复/并行实现

| 簇 | 文件 | 判断 |
|---|---|---|
| 基数 | `card` / `cardinal` | `card` 无定义，只重复 `countable_*` 定理；`cardinal` 有 `card_eq`/`card_le`/`countable_set`。应合并，保留一套 `countable` API |
| 堆模型 | `mem` / `heap` | `mem` 是旧的无类型 `nat ⇒ nat` 堆和 `ll`/`reached`；`heap` 是 A6 的类型化堆单子。`mem` 无 importer |
| Hoare | `hoare` / `sep_logic` | `hoare` 是 `.imp` 的命令式语言，`sep_logic` 是堆分离逻辑；不是同一层，但 `hoare` 的 `state` 因 `Pair` 冲突已坏 |
| 极限 | `limits` / `realanalysis` | `limits.has_limit` 是序列极限的单点旧接口；`realanalysis.reallim` 是 net 版。`limits` 无 importer |
| 积分 | `integral` / `realintegral` | `realintegral` 的 `has_real_integral`、`real_integral`、`real_negligible` 分别是 `has_integral`、`integral`、`negligible` 的别名/包装；应统一命名 |
| 级数 | `transcendentals.infsum` / `realanalysis.real_infsum` | 两个无限和定义，前者直接用 epsilon，后者走 `real_sums` |
| 连续/导数 | `integral.continuous(_on)` / `realanalysis.real_continuous(_on)` / `realderivative.has_real_derivative` | 同一分析概念的多套命名；`integral.has_v_derivative` 与 `has_real_derivative` 也重叠 |
| 滤子/网 | `filter` / `metric` | `filter` 有 `filt_eventually`/`filt_tendsto`/`principal`；`metric` 另有一套 `net`/`eventually`/`sequentially`/`within`。没有互相复用 |
| 拓扑 | `topology` / `metric` | `topology` 是一般拓扑；`metric` 里另有 `real_open`/`real_closed`/`real_compact`，没有接到一般拓扑 |
| 有限集/向量 | `set` / `finset` / `vector` | `finset = set`、`vector = list` 都是 `typeabbrev`；`is_finset`/`is_vector` 只是外部谓词，操作本身不携带不变量 |
| 记录/积 | `prod` / `record` | `record` 是两字段 `datatype`，与 `prod` 功能重叠；目前只支持两个字段 |
| 树 | `tree` / `bst` / `rbtree` / `interval_tree` | 通用树与三种专用树并存；专用字段/颜色/tmax 有理由，但 `Node` 构造子和 `tree_*` 名字没有隔离 |
| 恒等/组合 | `logic.id` / `function.id_fun`；`set.comp_fun` / `function.comp_fun` | 前者重复恒等函数；后者是**方向相反**的组合，不只是重复 |
| 上/下确界 | `lattice.sup/inf` / `realset.sup/inf` | 泛格接口与实数集接口同名；`realset` 应改为 `real_sup`/`real_inf` 或接到 `lattice` |
| 旧示例 | `measure_example` / `wfrec_example` | 两个文件各自定义 `tri`、`TriZ`、`TriS`、`wfgen`、`tsum`；示例名进入库命名空间 |

### 10.5 P1：命名规范

- 207 条 theorem 名不是纯 snake_case，主要是 `_I`/`_D`/`_D1`/`_E1`
  后缀、`Sem_AssignV`、`NEGLIGIBLE`、`Sup_upper`、`Pair_fst_snd` 等
  HOL Light/auto2 风格；`_imp`/`_impl`/`_fun`/`_assn` 也没有统一语义。
- `def`/`fun` 里的 CamelCase：`rotateL`、`rotateR`、`balanceR`、`balL`、
  `balR`、`AssignV`、`AssignH`、`Skip`、`Entail`、`Valid`、`Sup`、`Inf`、
  `The`、`IF`、`is_INS`、`is_DEL`、`heapOf`、`addrOf` 等。
- 类型名：多数小写，但 `Heap`、`varType`、`scalarValue` 不是；构造子
  `Node` 出现 3 次、`Pair` 出现 2 次、`TriZ`/`TriS` 各出现 2 次。
- 前缀不统一：`real_*`/`reallim_*`/`has_real_*`/`real_integral` 混用；
  `int_*` 与无前缀 `add_*`/`mult_*` 混用；`filt_*`/`eventually` 混用；
  `fset_*`/`set_*` 混用；`idx_*`/`indexed_*` 混用。
- 泛名过多：`insert`、`delete`、`union`、`image`、`set`、`map`、`from`、
  `inv`、`I`、`E`、`path_join`、`tree_set`、`tree_sorted` 都是全局名字。
- `class` 既是关键字又是理论名；`btree` 同时是 typeabbrev 和函数；
  `idx_pqueue` 同时是 typeabbrev 和断言函数；`dstate` 同时是类型和别名；
  `heap` 同时是 class、datatype 和函数名。类型/项命名空间虽分开，但读代码
  和做全局检查时非常容易混淆。

### 10.6 P1：划分与遗留

- 无导入环（`get_import_order` 可完成）；问题不是循环，而是**并列分支**。
- 无 importer 的文件里，`mem`、`limits`、`class` 是明显的遗留/空壳；
  `filter`、`topology`、`finset`、`vector`、`record` 是 D5 新层，暂时没有
  消费者；`sat`/`smt` 是求解器支持，不是数学库。
- `interval_tree_impl` 为了 `to_addr_opt`/`from_addr_opt` 引入 `bst_impl`，
  连带把 bst 的 `tree_set`/`tree_sorted`/`tree_sorted_lr` 带进闭包；应改为
  直接依赖 `linked_list` 或把地址转换下沉到 `heap`/`sep_logic`。
- `topology` 只为 `bij_on` 引入 `cardinal`；`bij_on` 应放到 `function`/
  `relation` 层，避免一般拓扑依赖基数理论。
- `card` 只为 `countable` 引入 `products` 的整条分析链；应直接依赖 `set`。
- `sep_examples` 作为 umbrella 导入全部 A6，放大了所有重名；在命名修复前
  它不能作为“A6 完整可加载”的证据。
- `typeabbrev` 的 invariant 描述不成立：`finset` 的 description 说
  “carrying their finiteness invariant”，但 `typeabbrev finset = set`；
  `vector` 同理。要么改成带不变量字段/商类型，要么把描述改成“外部谓词”。

### 10.7 机制使用

- **7 条公理**：`classical`、`eta_conversion`、`some_AX` 是 HOL 地基；
  `natseg_clauses_le_1`、`natseg_clauses_lt_1` 是 `{m..n}` 的定义方程，
  `set_equal_iff` 是集合外延，`sub_abs` 是标准不等式。后四条应降为
  theorem；前三条是 TCB。没有发现“用 axiom 直接声明一个常量/类型定义”的
  情况。
- **14 个 `const`**：3 个是内部原语（`Some`、`undefined`、`_VAR`），
  2 个是堆编码类方法（`to_val`/`from_val`），9 个是算术/序重载
  （`zero`/`one`/`of_nat`/`plus`/`minus`/`times`/`power`/`less_eq`/`less`）。
  算术重载都有具体类型定义；堆编码类没有 `heap_encode` 实例律。
- **3 个 quotient**：`int`/`rat`/`real` 用了商类型机制，这是对的；
  `set`/`finset`/`vector`/`topology`/`filter`/`multiset` 用 `typeabbrev`
  是透明别名，不是带不变量的子类型。
- **5 个 class**：`ord`/`preorder`/`order`/`linorder` 是谓词化的序类，
  `nat`/`int`/`real` 有实例定理；`rat` 只有 `less_eq`/`less` 定义，
  没有 `rat_preorder`/`rat_linorder` 实例定理。`heap` 只有类声明，
  没有任何 `heap_encode` 实例证明。
- **`THE`/`SOME`/`undefined`**：`gcd`、`dist`、`integral`、`real_integral`、
  `floor`、`netlimit`、`log`、`pi`、`sqrt`、`lattice` 的 `Sup`/`Inf`、
  `itset` 等都用选择算子总化；`bst.del_min Tip`、`interval_tree.it_del_min Tip`
  和动态数组填充用 `undefined`。这些是“总函数 + 任意值”的定义方式，不是公理，
  但需要存在/唯一性定理和前置条件，否则规格会空洞。

### 10.8 清理顺序

1. **先修 D7**：让 `_apply_item` 对非 overloaded 重名**诚实报错**，并给
   `sep_examples`/`rbtree_impl`/`interval_tree_impl` 加“坏项打印”回归测试。
2. **改 P0 命名**：`Node` 改为 `LNode`/`RBTNode`/`TreeNode`；`Pair`（hoare）
   改为 `State`；`tree_set`/`tree_sorted`/`in_traverse` 按 `bst_`/`itree_`
   前缀；`is_path`/`joinable`/`path_join` 按 `conn_`/`graph_` 前缀；
   `node_encode` 按容器改名。
3. **统一 `comp_fun`**：保留 `function` 的标准组合，改掉 `set` 的反向组合，
   或把两者明确命名为 `comp_fun`/`comp_fun_diagram`；在 `realanalysis` 上
   重放 `comp_fun_def` 和所有用到 `∘` 的定理。
4. **修 A6 占位定义**：红黑树插入平衡、区间树 tmax/搜索、优先队列 update、
   Dijkstra、矩形删除；修不了就明确标成未实现，不能保留目标定理名。
5. **合并重复层**：`card`→`cardinal`，`mem`→`heap`/删除，`limits`→
   `realanalysis`，`integral`/`realintegral` 统一，`filter`/`metric` 统一，
   `topology` 接管 `real_open`；清理 `class` 空壳和示例中的泛名。
6. **再统一命名/目录**：确定一套前缀和 `_imp`/`_impl`/`_assn` 规则，之后
   再做物理目录拆分；否则大规模 rename 会把导入图和验证缓存全部打散。
7. **最后才做证明债**：先把 `natseg`/`set_equal_iff`/`sub_abs` 降为 theorem，
   再处理 7 条公理、891 个 z3 步和 2,606 条无 proof 语句。
