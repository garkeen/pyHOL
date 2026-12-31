# 命名规则与并列 API 归属

本章为库级规范：后缀规则约束新声明的命名，canonical / companion 表约束新引理的存放位置。可自动检查的部分由 [`library/tests/naming_test.py`](../library/tests/naming_test.py) 强制执行，其余部分靠评审；相关债务口径见 [`../debt.md`](../debt.md) §10.3、§10.4。

## 1. 后缀规则

后缀表达声明的**角色**，不是英文单词的结尾。判定时先看完整复合词（如
`_to_fun`、`_comp_fun`、`_impl_correct`），再看最后一个下划线分段。

### 1.1 `_imp`

**规则**：只用于蕴含引理——命题形如 `A → B`，或关于 `→` 的等价改写；永不用于程序。

**例子**：

- `logic.not_imp`：`¬(A → B) ↔ A ∧ ¬B`，关于 `→` 的等价改写。
- `gcd.divides_le_imp`：`divides m n → (n = 0 → m = 0) → m ≤ n`，蕴含链。
- `metric.eventually_within_imp`：`eventually P (within net s) ↔ eventually (λx. x ∈ s → P x) net`，关于 `→` 的改写。

**例外**：无。`heap_monad` 的 `def`/`fun` 不得以 `_imp` 结尾（`naming_test` 强制）；
`_imp` 不是 `_impl` 的缩写。

### 1.2 `_impl`

**规则**：只用于实现侧——`heap_monad` 命令式程序，或带 `_impl_correct` 的可执行递归实现。

**例子**：

- `gcd_impl`：`nat ⇒ nat ⇒ nat heap_monad`，命令式欧几里得算法。
- `gcd_impl_correct`：`hoare_triple emp (gcd_impl a b) (λr. pure_assn (r = gcd a b))`。
- `interval_tree_impl.search_impl_correct`：可执行递归实现的正确性定理。

**例外**：`theorem` 名不得以 `_impl` 结尾（`naming_test` 强制）；`_impl_correct`、
`_impl_fuel`、`_impl_to_fun` 是复合词，不受此限。纯函数模型不用 `_impl`。

### 1.3 `_fun`

**规则**：只用于纯函数模型——与命令式实现配对，由 `X_to_fun`（或 `X_correct`）
陈述实现、模型与规格之间的关系；声明本身不得返回 `heap_monad`。

**例子**：

- `gcd_fun`：`gcd_impl` 的纯递归模型，由 `gcd_fun_correct` 对上 `gcd`。
- `idx_pqueue_push_fun`：`idx_pqueue_push` 的纯函数模型，由 `idx_pqueue_push_correct` 约束。
- `btree_insert_to_fun`：`btree_insert` 对纯树插入函数 `tree_insert` 的细化定理。

**例外**：`_to_fun`/`to_fun`、`_comp_fun`/`comp_fun` 是复合词，不受 `_fun` 规则约束；
`naming_test` 只拒绝返回 `heap_monad` 的 `_fun` 声明。

### 1.4 `_assn`

**规则**：分离逻辑断言层——派生断言带 `_assn`；主干结构谓词可省略。

**例子**：`btree_map_assn`、`dyn_array_assn`、`idx_pqueue_map_assn`、
`int_tree_set_assn`、`int_tree_of_set_assn`、`rbt_map_assn`、`dstate_assn`。

**例外**：

- 主干结构谓词保留短名，不加 `_assn`：`btree`、`rbtree`、`int_tree`、
  `idx_pqueue`、`os_list`、`is_uf`。
- 断言层谓词/关系不返回 `assn`，也不按派生断言处理：`in_range_assn`
  是 `pheap ⇒ bool` 的堆范围谓词，`entails_ex_assn` 是断言间关系。
- 不要把 `_assn` 加到非断言层的函数或定理上；`naming_test` 强制 `_assn`
  的 `def`/`fun` 类型含 `assn`，`in_range_assn` 是登记的断言层例外。

### 1.5 `_def`

**规则**：生成的或手写的定义方程；snake_case 由 `naming_test` 约束。

**例子**：

- 生成方程：`def` 条目生成 `<cname>_def`，如 `has_real_integral_def`、`open_in_def`；
  `fun` 条目按规则顺序生成 `_def_N`，如 `append_def_1`、`append_def_2`。
- 手写方程：`wfx_def_1`、`wfx_def_2` 把 `wfx_f` 的展开写成显式定理；
  `array_alloc_def` 直接陈述 `alloc_array` 的展开。

**例外**：生成器产出的 `<cname>_def_N` 编号由规则顺序决定，不手改、不跳号；
手写方程用独立的 `_def` 名，避免与生成名冲突。命名为 `_def` 的定理必须是
定义方程，不能是普通引理。

## 2. 静态规则表

`library/tests/naming_test.py` 有 5 个测试，覆盖下表的“已强制”部分：

| 规则 | 是否自动 | 检查/位置 |
|---|---|---|
| 手写声明（`def`/`fun`/`theorem`/`axiom`/`inductive`/`typeabbrev`/`datatype`/`quotient`/`class`/`const` 及 `inductive` 规则名）使用 snake_case；`Some`/`_VAR`/`undefined` 等内核或库固定名除外 | 是 | `testDeclarationsAreSnakeCase` |
| `heap_monad` 的 `def`/`fun` 不得以 `_imp` 结尾 | 是 | `testMonadicDeclarationsAreNotImpSuffixed` |
| `theorem` 不得以 `_impl` 结尾 | 是 | `testTheoremsAreNotImplSuffixed` |
| `_fun` 的 `def`/`fun` 不得返回 `heap_monad`（`_to_fun`/`_comp_fun` 等复合词除外） | 是 | `testFunSuffixedDeclarationsArePure` |
| `_assn` 的 `def`/`fun` 类型必须含 `assn`（`in_range_assn` 为例外） | 是 | `testAssnSuffixedDeclarationsAreAssertions` |
| `_imp` 只用于蕴含引理（命题形状） | 否 | lint 只看声明类型/名字，需评审 |
| `_impl` 只用于实现侧（`def`/`fun`） | 否 | lint 只拦 theorem 名，需评审 |
| canonical/companion 归属 | 否 | 需评审；登记在本章 §3 与 `debt.md` §10.3 |

## 3. canonical API 归属

“canonical”指新内容默认写入的层；“companion”是与 canonical 并列、只承担特定
风格的层；“prototype”是尚无 importer、不得继续扩长的实验层。新增并列 API 前，
必须先把 canonical/companion 登记到本表与 `debt.md` §10.3。

| 概念 | canonical | companion / prototype | 约束 |
|---|---|---|---|
| 积分 | `integral`（紧区间/Riemann 积分） | `realintegral`（测度式 companion） | 区间/Riemann 新引理只进 `integral`；测度式内容只进 `realintegral`；不在错误层新增引理 |
| 网/滤子/拓扑分析 | `metric`（网、滤子、`real_open`/`real_closed`/`real_compact`） | `filter`、`topology`（standalone prototype，当前无 importer） | 新分析内容进 `metric`；`filter`/`topology` 不得作为新内容的 canonical 层，也不扩展 |
| 积 | `prod` | `record`（建立在 `prod` 上的 convenience layer） | 新积引理进 `prod`；`record` 只做两字段便捷层 |
| 数据结构 | `list`、`multiset` | — | 新基础数据结构引理进对应 canonical 文件 |
| 命令式/分离逻辑 | `heap`、`sep_logic` | A6 实例文件是消费者 | 新堆模型/断言/Hoare 规则进 `heap`/`sep_logic`；实例文件不复制基础设施 |

补充说明：

- `integral` 是 canonical，即使 `realintegral` 当前内容更多；判断标准是概念归属，
  不是文件行数或证明数量。
- `filter`、`topology`、`record` 当前没有 importer（见 `debt.md` §10.5），这不等于
  它们是 canonical；`metric` 和 `prod` 才是。
- `heap`/`sep_logic` 是基础设施，不是 A6 某个实例的私有层；`linked_list` 等实例
  只在其上定义自己的结构谓词（如 `os_list`、`is_uf`）。
- 连续/导数的多套命名（`integral.continuous`/`realanalysis.real_continuous`/
  `realderivative.has_real_derivative`）本轮未登记归属，仍是 `debt.md` §10.3 的
  命名重叠债；登记前不得新增第三套。

## 4. 结构规则

1. **单向 import**：层间方向固定为 `kernel ← core ← method/backend`；库内方向是
   规格 ← 实现（如 `bst ← bst_impl`、`interval_tree ← interval_tree_impl`、
   `indexed_pqueue ← indexed_pqueue_impl`）。不得新增反向依赖或环；
   `get_import_order` 必须能完成。
2. **先登记，后新增**：新增并列 API 前，先在本章 §3 和 `debt.md` §10.3 登记
   canonical/companion；未登记就不得新增第二套接口。
3. **不在 companion 层新增 canonical 引理**：companion 只放该层特有的内容或迁移
   shim；通用引理写回 canonical。
4. **无 importer 的文件不扩展**：`filter`、`topology` 是 standalone prototype，
   `record` 是无 importer 的 convenience layer；三者在获得 importer 或明确迁移
   计划前保持冻结，需要新内容时先登记归属。
5. **不制造同名冲突**：新增声明必须通过 `naming_test`，并检查 import 闭包内没有
   同名声明；A5/A6 的规格名与实现名分开，避免 `_impl`/`_fun` 混用。

## 5. 派生断言改名记录

该批调整仅改派生断言名，主干结构谓词与 A5 规格名保持不变：

| 旧名 | 新名 | 文件 |
|---|---|---|
| `btree_map` | `btree_map_assn` | `library/bst_impl.pyhol` |
| `dyn_array` | `dyn_array_assn` | `library/dynamic_array.pyhol` |
| `idx_pqueue_map` | `idx_pqueue_map_assn` | `library/indexed_pqueue_impl.pyhol` |
| `int_itree_tree_set` | `int_tree_set_assn` | `library/interval_tree_impl.pyhol` |
| `int_tree_of_set` | `int_tree_of_set_assn` | `library/interval_tree_impl.pyhol` |

改名后所有引用（定理语句、测试账本）同步更新；`library/tests/naming_test.py`
与 `library/tests/d5_a5_a6_test.py` 共同锁定这些名字。

---

**返回**：[`README.md`](README.md)
