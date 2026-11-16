# pyHOL 架构

> pyHOL 是一个 LCF 风格的 HOL 定理证明器。用户通过点击式方法构造证明；
> 所有定理最终落到内核的 15 条推理原语与 3 条假设规则，并可导出为线性
> Proof 独立重放。本文是架构总览；细节见 `manual/`，债务与进度见 `debt.md`。

## 1. 设计目标与不变量

1. **可信内核最小**：`kernel/` 是唯一能凭空产生定理的地方。重放规则集是
   封闭的，遇到规则集之外的步骤直接报错，没有例外分支。
2. **分层单向依赖**：`kernel < core < tactic < method < 应用层`。每一层都可以
   从顶上剥掉，下面仍然是完整可用的子系统。
3. **证明可序列化**：`ProofTerm`、线性 `Proof`、`.pyhol` 文本、JSON 四者可以
   互相转换；每一段都能独立重验。
4. **证明行不可改写**：一步应用要么原子写入完整行，要么一行不写；没有
   `thin`/`sym` 这类行改写。
5. **失败是契约**：`auto`/`solve`/`simp` 关不掉目标就诚实失败，不留半截证明，
   不改 gap 计数。
6. **用户不写证明语言**：`Method` 是用户接口，操作 `ProofState`（goals + facts），
   经受检通道调用 tactic/macro，不直连内核。
7. **内容与机制分离**：机制在 Python 包内；领域内容写成 `.pyhol` 理论，通过
   `domains` 激活领域扩展包。

## 2. 全局分层

```
┌─────────────────────────────────────────────────────────────┐
│ frontend/ (Vue 3)   backend/ (Flask)   repl/ (交互/脚本/常驻) │
└───────────────────────────┬─────────────────────────────────┘
                            │ Method 通道
┌───────────────────────────▼─────────────────────────────────┐
│ method/    Method / ProofState / StableProofState / methods  │
└───────────────────────────┬─────────────────────────────────┘
                            │ apply_tactic / apply_macro
┌───────────────────────────▼─────────────────────────────────┐
│ tactic/    Goal（唯一定义点）+ 逆向翻译：形状 → 宏名 + 参数  │
└───────────────────────────┬─────────────────────────────────┘
                            │ Macro 调用
┌───────────────────────────▼─────────────────────────────────┐
│ core/      Conv / Macro / Matcher / Auto / Search / Items /  │
│            Defcheck / Verify / Basic                         │
└───────────────────────────┬─────────────────────────────────┘
                            │ 15 条原语 + 3 条假设规则
┌───────────────────────────▼─────────────────────────────────┐
│ kernel/    Type / Term / Thm / Theory / ProofTerm / Replay   │
└─────────────────────────────────────────────────────────────┘

旁路与内容：
  syntax/    解析、打印、.pyhol 格式（依赖 kernel + util）
  solvers/   纯算法核（SAT/Tseitin/Congc/Omega/Z3/Sympy）
  theories/  领域扩展包（logic/nat/real/integer/function/expr）
  library/   104 个 .pyhol 理论（内容，不参与机制）
  imperative/ Hoare 逻辑程序验证（独立垂直切片）
  util/      纯工具（name/typecheck/unionfind）
```

## 3. 信任模型

### 3.1 封闭规则集

重放器 `kernel/replay.py` 只认 18 条规则：

- **15 条推理原语**：`assume`、`implies_intr`、`implies_elim`、`reflexive`、
  `symmetric`、`transitive`、`combination`、`equal_intr`、`equal_elim`、
  `subst_type`、`substitution`、`beta_conv`、`abstraction`、`forall_intr`、
  `forall_elim`。
- **3 条假设规则**：`axiom`、`oracle`、`sorry`。

三条假设规则是"洞"：`axiom` 声明一条命题为真，`oracle` 记录外部求解器的判定，
`sorry` 记录未完成的目标。它们必须出现在信任报告里，由验证方决定是否放行。

### 3.2 Thm 构造通道

`kernel/` 之外的生产代码不得裸调 `Thm(...)`。允许的命名构造器只有：

| 通道 | 用途 | 守门 |
|---|---|---|
| `Thm.sorry` | 开洞 / 未完成目标 | `tactic/goal.py` 或语法前门 |
| `Thm.axiom` | 公理装载 | `core/defcheck.mk_axiom` |
| `kernel.thm.oracle_thm` | level-0 oracle 宏结果 | 具名 oracle + 信任集 |
| `ProofTerm.export().th` | 正常推导结果 | 必经验证/重放 |

### 3.3 宏信任级别

| level | 含义 | 展开行为 |
|---|---|---|
| `None` | 永远展开 | 验证时展开到原语 |
| `0` | oracle | 不可展开；必须由信任集具名放行 |
| `1` | 标准宏 | 可展开；展开后仍是合法证明 |
| `10` | 领域计算 | 可展开；带证明项的计算 |

`core/verify.py` 负责宏展开、信任集、信任报告与四态判定；`kernel/replay.py`
只跑原语。这样"验证器认识宏"与"内核不认识宏"被严格分开。

### 3.4 验证状态

| 状态 | 语义 |
|---|---|
| `VALID` | 完整无洞，oracle 在信任集内 |
| `DEP_FAILED` | 本证明完整，但依赖了失败态定义/定理 |
| `STEP_FAILED` | 重放某步失败，或关洞后仍有 open goals |
| `UNPROVED` | 根本没有证明 |
| `AXIOM` | 显式声明的公理（没有证明） |

`AXIOM` 只属于 axiom 条目，不是 theorem 的第五态；theorem 的四态是
`VALID`/`DEP_FAILED`/`STEP_FAILED`/`UNPROVED`。

状态表住在 `core/basic.py`；`core/verify.py` 产出本理论的 `(statuses, errors)`；
`method/` 只提供注入的重放函数，不参与状态判定。

## 4. 各层职责

### 4.1 kernel/

| 文件 | 职责 |
|---|---|
| `type.py` / `term.py` / `term_ord.py` | 类型、项、项序 |
| `thm.py` | 定理对象与 15 条原语；构造通道私有化 |
| `theory.py` | 签名、定理表、属性、重载表 |
| `proofterm.py` / `proof.py` | 证明日志与线性 Proof |
| `replay.py` | 只认 18 条规则的独立重放 |
| `macro.py` | `Macro` 基类与 `global_macros` |
| `extension.py` | `TConst`/`Constant`/`Theorem`/`Attribute`/`Overload` |
| `report.py` | 信任报告（axioms/oracles/gaps） |

内核不 import 任何项目模块；`kernel + syntax` 已经可以正向证定理。

### 4.2 core/

| 模块 | 职责 |
|---|---|
| `conv/` | 等式的组合构造；不搜索、不发射宏名、前提定理显式传入 |
| `macro/` | 命名的正向一步；注册表、`simp`、`z3` oracle 宏 |
| `matcher.py` | 精确匹配（两步匹配的第二步） |
| `search.py` | 候选检索（模式网，两步匹配的第一步） |
| `auto.py` | `global_autos`/`global_autos_neg` 分发、`solve`、`norm` |
| `items.py` | `.pyhol` 条目模型与 `get_extension()` |
| `defcheck.py` | 结构递归检查、严格正性检查、公理装载 |
| `verify.py` | 宏展开、信任集、四态判定 |
| `basic.py` | 理论加载、缓存、状态表 |
| `context.py` / `logic.py` / `method.py` | 上下文、逻辑工具、注册表 |

### 4.3 tactic/

`tactic/goal.py` 是 `Goal` 概念的全系统唯一定义点。`tactic/steps.py` 把 goal
形状翻译成"宏名 + 参数（+ 显式子目标）"；它不做推导、不做搜索，也没有
`THEN`/`ORELSE`/`REPEAT` 组合子。组合只发生在证明文本的显式行/分支里。

### 4.4 method/

- `ProofState` 保存 goals + facts；前向（forward/rewrite-fact/inst）与后向
  （rule/cases/rewrite-goal/induct）分开。
- `Method` 是用户接口；`apply_tactic`/`apply_macro` 是受检通道。
- `stable_state.py` 维护稳定 `#[N]` ID、行树、gap 计数与依赖规则
  (`ItemID.can_depend_on`)。
- `methods/` 注册具体方法；`init.py` 解析初始状态。

### 4.5 syntax/

`parser.py`（lark + Hindley-Milner 类型推断）、`printer.py`、`pprint.py`、
`operator.py`、`settings.py`、`pyhol.py`（`.pyhol` 解析/导出）、
`numeral.py`/`logicops.py`（数字与逻辑常量语法糖）、`*_tools.py`。

生产代码不 import `core`/`method`/`theories`/`solvers`；语法糖靠显式 import
装载，不靠 import 副作用把方法挂到 `Term` 上。

### 4.6 theories/

领域垂直切片：`logic/`、`nat/`、`real/`、`integer/`、`function/`、`expr/`。
每个包按需包含 `conv.py`、`macro.py`、`method.py`，通过
`@register_macro`/`@register_method` 注册（幂等）。

`.pyhol` 头部 `domains <name>` 决定加载哪个包；`core/basic.py` 在加载理论时
`importlib.import_module('theories.<name>')`。`method/methods/__init__.py`
预加载常用包，确保 IDE 方法列表在任何理论加载前就可用。

### 4.7 solvers/

纯算法核：`sat.py`、`tseitin.py`、`congc.py`、`fologic.py`、`omega.py`、
`sympywrapper.py`、`z3wrapper.py`。它们不 import `theories`/`tactic`/`method`；
证明装配在 `theories/<domain>/` 或 `core/macro/` 里完成。

### 4.8 library/ 与 imperative/

- `library/`：104 个 `.pyhol` 理论，按 `imports` 组成 DAG；`basic.load_metadata()`
  扫描、拓扑排序、逐条加载。除基础库外，当前包含 D5 的格/闭包/有限集/树/代数/
  Filter/基数等理论族，以及 A5/A6 的 `mapping_str`、`bst`、`rbtree`、`heap`、
  `sep_logic`、`arrays_impl`、`linked_list` 等程序验证模块。
- `imperative/`：`.imp` 语言的解析/编译、Hoare 逻辑与 VCG，是独立垂直切片；
  `vcg` 方法注册到 method 层。

### 4.9 应用层

- `backend/`：Flask 薄壳。`backend/__init__.py` 导入单例 `app` 并注册
  `ide`/`ide_v2`/`imperative`/`manual` 路由。`ide_v2` 用稳定 `#[N]` ID
  对接 `StableProofState`。
- `frontend/`：Vue 3 + Vite。`/` 首页、`/ide` 证明 IDE、`/program` 程序验证、
  `/manual` 手册。
- `repl/`：自洽 REPL，交互/脚本/常驻三模式，只依赖 `kernel/core/method/syntax`。

## 5. 核心数据流

### 5.1 理论加载

```
.pyhol 文本
  → syntax/pyhol.parse_pyhol
  → core/items.parse_item
  → Item.get_extension()
  → theory.unchecked_extend
  → theory.thy.data 更新
     (type_sig / term_sig / theorems / attributes / overloads)
```

`load_metadata()` 先扫描所有 `.pyhol` 建立依赖图并拓扑排序；`load_theory()`
按序加载依赖，再逐条扩展。`unchecked_extend` 不校验证明；显式公理直接信任，
`fun`/`datatype` 在解析时另有合法性检查。

### 5.2 证明构造

```
用户点击 / REPL 步进
  → method.apply_method
  → Tactic（goal 形状分析）或 Macro（正向一步）
  → Macro.eval / get_proof_term
  → ProofTerm（记录行、参数、前提、稳定 ID）
```

每一步生成一行；行不可改写。`StableProofState` 把 `.pyhol` 里的 `#[N]`
翻译成位置 ID，并按依赖规则拒绝非法的跨分支引用。

### 5.3 独立验证

```
ProofTerm.export()
  → 线性 Proof
  → core/verify.verify（宏按 level 展开/求值、信任集、报告、四态）
  → kernel/replay.replay（只跑 18 条规则）
  → 最终 Thm + 信任报告（axioms / oracles / gaps）
```

`verify(compute_only=True)` 是方法层的增量校验：每行都重推，但跳过最后的
独立原语重放；完整 `verify()` 才跑 `kernel/replay`。

### 5.4 增量验证

`core/verify.validate_theory` 按源文件哈希 + 依赖理论哈希缓存到 `.cache/*.json`：
源文件改动只从首个改动条目起重放，依赖改动则整文件重验，`force=True` 全量。
全库验证很贵，日常只重放相关条目。

## 6. 扩展点

| 要加什么 | 入口 |
|---|---|
| 新理论 | 写 `library/<name>.pyhol`，声明 `imports`/`domains` |
| 新领域宏 | `theories/<domain>/macro.py`，`@register_macro` |
| 新方法 | `method/methods/`，注册并声明方向 |
| 新求解器 | 纯算法放 `solvers/`，证明装配放 `theories/` 或 `core/macro/`，再注册 `global_autos` |
| 新 `.pyhol` 条目 | `core/items.py` + `syntax/pyhol.py` + 后端/前端编辑器 |
| 新内核原语 | 需要同时改 `kernel/thm.py`、`kernel/proofterm.py`、`kernel/replay.py`，并补重放测试；属于 TCB 变更 |

## 7. 依赖律

以下规则由 lint 断住，白名单为空：

1. `kernel` 不 import 任何项目模块；`kernel + syntax` 独立即可正向证定理。
2. `core/` 任何文件不得出现 `Goal` 类型；`tactic/` 之外不存在 goal 概念。
3. `core/conv` 不得搜索、不得出现宏名；前提定理永远显式传入。
4. `core/macro` 不得 import `tactic`。
5. `tactic` 可用一切正向资产；正向层永远不 import `tactic`。
6. 领域对框架的唯一入口是 `core/basic.py` 的 `.pyhol` 元数据动态加载 +
   注册表按名解析。
7. `kernel/replay` 只识 15 原语与 3 假设规则；`core/verify` 是唯一认识宏展开的
   验证入口。
8. `Thm` 构造白名单（见 §3.2）。
9. `repl`/`backend`/`frontend` 不含逻辑，只走 method 通道。
10. `solvers` 不 import `theories`/`tactic`/`method`。
11. `syntax` 生产代码不 import `core`/`method`/`theories`/`solvers`。
12. `util` 不 import 任何项目模块（`kernel`/`syntax`/`theories`/`core`/`method`/`solvers`）。

对应 lint 测试：

| 测试 | 断住 |
|---|---|
| `kernel/tests/thm_priv_test.py` | kernel 外无裸 `Thm(` 构造 |
| `core/tests/test_import_direction.py` | 跨层 import 方向 |
| `util/tests/test_util_pure.py` | `util` 不 import kernel 以上 |
| `core/tests/test_macro_invariant.py` | 宏不得自定义 `eval`；宏模块 pyflakes 干净 |
| `syntax/tests/pyhol_test.py` | `pyhol` 不 import method/core/theories；方向表不漂移 |
| `kernel/tests/replay_test.py` | `import kernel` 不拉 framework |

## 8. 目录索引

| 目录 | 职责 |
|---|---|
| `kernel/` | 逻辑内核（Type/Term/Thm/原语/Proof/ProofTerm/Theory/Macro/Extension/Report） |
| `core/` | 逻辑层基础设施（Conv/Macro/Matcher/Auto/Search/Items/Defcheck/Verify） |
| `tactic/` | 逆向翻译层（Goal + rule/cases/induct/...） |
| `method/` | 方法层与证明状态（ProofState/StableProofState/methods） |
| `theories/` | 领域扩展包（logic/nat/real/integer/function/expr） |
| `syntax/` | 解析、打印、设置、`.pyhol` 格式 |
| `solvers/` | 外部求解器与自动证明（Z3/Omega/Simplex/Tseitin/SAT/Congc/Sympy） |
| `backend/` | Flask 后端 API |
| `frontend/` | Vue 3 前端 |
| `library/` | 理论库（`.pyhol` 文件） |
| `imperative/` | Hoare 逻辑程序验证（`.imp` 格式） |
| `repl/` | 自洽 REPL（交互/脚本/常驻） |
| `util/` | 纯工具函数 |
| `manual/` | 架构手册（7 章） |

## 9. 测试与验证

- **测试跟模块走**：`kernel/tests/`、`core/tests/`、`theories/<t>/tests/` 等；
  跨层集成测试按被测模块归位。
- **两种测试**：主动 `test_*` 防回归；被动 assert 标非法输入。每个新入口至少
  一个"必须失败"的用例。
- **宏**用 `test_macro`（同时验 eval、get_proof_term、check_proof）；
  方法用 `test_method` 或 `StableProofState`（验关门、gap 数、行记录）。
- **时间上限**：单条命令、单个测试、单次验证不超过 2 分钟。
- **全库验证**走 `.cache/` 缓存；日常只跑相关回归，`--force` 才全量重验。

常用命令：

```powershell
python -m pytest core/tests/ theories/logic/tests/ -q
python -m pytest method/tests/method_test.py -q
python validate_library.py            # 缓存
python validate_library.py --force    # 全量重验
# 单条目重放：用 StableProofState 在进程内回放（见 library/tests/）
```

## 10. 边界与已知限制

- `fun` 支持结构递归、度量链、`relation` + `wf` + `descent`、互递归块；
  `partial_function` 与 `size_change` 未实现。
- 递归 `fun` 落在互递归 datatype 家族上仍走公理；家族缺 subterm/size 关系。
- 度量路径里嵌套模式的调用重命名不完整，部分形状会诚实退回公理。
- 参数化 datatype 的 size 族归纳有两条已知重放失败。
- `int`、`rat`、`real` 均已改为 quotient 构造（`nat × nat` 的差、
  `int × nat` 的交叉乘、`nat ⇒ rat` 上 Cauchy 序列的商）；
  `topology`/`net` 已改为 typeabbrev（开集族、滤子 + 极限点集）。
- `logic_base` 的 `true`/`false`/`conj`/`disj`/`neg`/`exists`/`The`/`IF`
  已定义；19 条特征规则中 16 条已证明，只剩 `classical`、`eta_conversion`、
  `some_AX` 三条地基公理（对应 HOL Light 的三条数学公理）。
- `set` 只剩 `set_equal_iff` 一条刻意保留的公理；`card`/`countable` 已定义，
  `card_empty`/`card_insert` 是待证 theorem。
- `library/heap.pyhol`/`sep_logic.pyhol` 已提供带类型堆、分离逻辑与堆单子；
  A6 的声明层已铺开，`partial_function` 仍未实现，递归堆程序以显式 fuel 总化。

详细债务、覆盖率和优先级见 `debt.md`。

## 11. 进一步阅读

- `manual/01_hol_logic.md` — HOL 逻辑基础
- `manual/02_kernel.md` — 内核实现
- `manual/03_macro.md` — 宏与信任模型
- `manual/04_conv_matcher.md` — 转换与匹配
- `manual/05_tactic.md` — 策略系统
- `manual/06_method.md` — 方法层与证明状态
- `manual/07_system.md` — 系统组织与数据流
- `manual/08_naming_structure.md` — 命名规则与并列 API 归属
- `repl/repl-client.md` — REPL 客户端与 `.pyhol` 条目导出
- `frontend/FRONTEND_API.md` — 前端 API
- `debt.md` — 债务、覆盖率与路线图
