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
| **L** | 基础逻辑/集合/序/数系/列表/良基可用；`int`/`rat`/`real` 已用 quotient，`topology`/`net` 已 typeabbrev | 104 个 `.pyhol`；4,815 条 theorem/axiom；7 条显式 axiom；891 个 z3 步分布在 23 个文件；声明族已铺开，但重复/命名/语义问题见 §10 | 新理论可加载；尚无全库独立重放快照 |
| **A** | A5/A6 的模块和声明名已铺开；堆模型、分离逻辑、各实例已有定义 | A5 14 个 Functional 模块、A6 16 个 Imperative 模块；A6 的语义占位/重名/坏项见 §10.3 | 尚未逐文件 `validate_one`；A5/A6 定理均未证 |
| **F** | F7 部分；F8/F9 未实现 | 互递归样本、单函数样本与测试已存在 | 样本需按 §8 重放复核 |
| **D** | D1–D9 已登记，未修复 | 重名/静默失败/A6 占位定义/机制缺口见 §5、§10 | 修复后每项需回归测试 |

**一句话读法**：机制层面已经能覆盖大部分基础数学和 auto2 的地基；内容层面
HOL 库还有大量未证/公理/z3 步，A5/A6 的语义占位、重名和证明债仍未清。
“有模块/有声明名”不等于“移植完成”。

## 2. 债务 L：相对参考 HOL 库

### 2.1 参考边界

| 参考库 | 边界 |
|---|---|
| HOL Light | `hol_lib.ml` 的 `loads` 列表 |
| Isabelle/HOL | `src/HOL/Main.thy` 的 import 闭包 |
| Mathlib | `Mathlib/` 的基础代数/序/数据结构层 |
| HOL Zero | 最小可信 HOL 的对照（用于 TCB 审查） |

### 2.2 类型定义机制

`int`/`rat`/`real` 已用 quotient 构造，`topology`/`net` 已改成 `typeabbrev`；
不再有“公理式声明类型 + 断言”的条目。仍缺 HOL Light
`new_basic_type_definition` 的对应机制，`quotient` 只覆盖商类型。需要携带子类型
不变量的 `finset`/`vector`/`assn` 目前只能用 `typeabbrev` + 外部谓词表达。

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

### 2.4 当前剩余缺口

- `list`/`multiset`：若干运算只有定义、没有引理；`nth_list_update_diff`、
  `mset_list_swap`、`set_list_swap` 仍缺。
- `rat`：只有域运算和逆元定义，缺 `preorder`/`order`/`linorder` 实例定理。
- `card` / `cardinal`：两套基数/可数 API 重复，尚未合并。
- `filter` / `metric` / `topology`：三套网/滤子/开集接口没有统一。
- `integral` / `realintegral`：实积分是 `integral` 的别名/包装，命名未统一。
- `finset` / `vector`：`typeabbrev` 不携带有限性/长度不变量。
- `member`/`image`/`from`/`sup`/`inf` 等泛名仍有跨理论冲突风险。

### 2.5 优先级

| 编号 | 内容 | 验收 |
|---|---|---|
| **L-P0** | 清 `set_equal_iff`、`natseg`、`sub_abs` 等公理，补 `card_empty`/`card_insert` | 相关理论 `VALID`，无新增公理 |
| **L-P1** | 合并 `card`/`cardinal`、`mem`/`heap`、`limits`/`realanalysis`、`integral`/`realintegral`、`filter`/`metric`、`topology` 重名层 | 每个概念只剩一套 API |
| **L-P2** | 补 `list`/`multiset` 引理；把 `finset`/`vector` 的不变量真正落到类型或显式前置条件 | 定义 + 基本引理 + 测试 |
| **L-P3** | `rat` 的 `preorder`/`order`/`linorder` 实例；剩余代数/欧氏环律 | 类实例可被泛型定理使用 |
| **L-P4** | 命名/分层/机制统一（§10.5–§10.7） | 无跨理论同名冲突，无未定义类实例 |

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
| **A5** | Functional 领域库：`Mapping_Str`、`Union_Find`、`Interval`、`Arrays_Ex`、`Indexed_PQueue`、Quicksort… | 证明未做；声明名已铺开，语义/重名见 §10 |
| **A6** | Imperative：堆模型 + 分离逻辑基座 + 12 个实例 | **声明名铺满（语义/命名待清理，见 §10）**：16 个文件均有模块；`SepAuto` 的规则集已按目标补齐，`LinkedList` 补 `removeAll`/有序插入/插入排序/归并/复制/映射/过滤/折叠，`RBTree_Impl` 补旋转、平衡、组合与删除，`IntervalTree_Impl` 补删除，`Indexed_PQueue_Impl` 补上浮/下沉/删除/插入与映射断言；全部定理语句未证，且 §10.3 列出的占位定义尚未修 |


### 3.3 已知实现差异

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

### 3.4 A 的总验收

- 30 个目标文件的 941 条声明全部写出；
- 每条证明独立重放 `VALID`，不新增 auto2 本身没有的公理/oracle；
- `partial_function` 与分离逻辑至少各有一个非堆/堆样本走通；
- 不允许"生成器内部异常 → 静默退回公理"的路径（见 D2）。

## 4. 支撑轨道 F：`fun` 前端对齐

这不是独立的债务轴，而是 A5/A6 的机制前提。编号固定为 F1–F9，不再使用
"阶段 6"这类会和 auto2 撞车的叫法。

| 编号 | 内容 | 状态 |
|---|---|---|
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

1. **建立基线**：对核心理论跑 `validate_one`，把状态写入 `.cache`；没有基线
   就无法判断“零退化”。
2. **修 D1/D2/D7**：z3 兜底、fungen 静默降级、重名静默跳过会直接污染验收。
3. **修 A6 语义占位**：§10.3 的红黑树插入、区间树 tmax/search、优先队列
   update、Dijkstra、矩形删除；修不了就标成未实现。
4. **修 A5/A6 重名与坏项**：§10.2 的构造子/函数/定理重名，先让 `_apply_item`
   诚实报错，再逐项 rename。
5. **合并重复层**：§10.4 的 `card`/`cardinal`、`mem`/`heap`、`limits`/
   `realanalysis`、`integral`/`realintegral`、`filter`/`metric`、`topology`。
6. **补 F7/F8/F9**：`fun_cases`、`partial_function`、`size_change`。
7. **清 7 条公理与 891 个 z3 步**：先降级 `natseg`/`set_equal_iff`/`sub_abs`，
   再处理基础库的 z3。
8. **最后处理 2,606 条无 proof 语句**：按理论/依赖顺序逐条补证明并重放。

## 7. 总验收

同时满足以下条件才算"两条债务都清"：

### L

- 基础理论（逻辑、集合、序、数系、列表）不再有"因为缺引理"留下的 z3 步；
- `set_equal_iff` 清零；`card_empty`/`card_insert` 从待证 theorem 变成 `VALID`；
- 剩余 `int`/`rat`/`real` 算术/序引理补齐并重放；
- 每次改动有 `.cache` 快照与零退化对比。

### A

- 30 个文件、941 条声明全部写出；
- 每条证明独立重放 `VALID`；
- 不新增 auto2 本身没有的公理/oracle；
- `Lists_Ex` 证明完成，A5/A6 各有可运行样本。

### F

- F7–F9 完成，或明确登记为"不做"并说明影响；
- 家族递归、嵌套模式、参数化 size 归纳三个缺口关闭；
- 互递归样本与单函数样本全量重放 `VALID`。

### D

- D1–D9 修复并有用例；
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
