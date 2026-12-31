# 系统组织总览

本章对应当前仓库的模块组织、加载与校验流程、求解器、前后端接口与数据流。

## 1. 三层架构

```
kernel/          逻辑内核（Type/Term/Thm/原语/ProofTerm/Theory/Replay/Bootstrap）
  │   15 条原语 + 3 条假设规则，封闭重放集合
  ▼
core/            逻辑层（Conv/Macro/Matcher/Auto/Search/Items/Defcheck/
  │                      Datgen/Fungen/Measure/Verify/Incremental/Method 注册表）
  ▼
method/ + backend/ + frontend/ + repl/
                 应用层（ProofState/StableProofState/Flask API/Vue 3 IDE/REPL）
```

单向依赖由 `core/tests/test_import_direction.py`、`kernel/tests/replay_test.py` 等 lint 测试断住。

## 2. 理论组织

### 2.1 `.pyhol` 文件格式

`library/` 下目前共 **98** 个 `.pyhol` 理论文件，格式由 `syntax/pyhol.py` 双向解析与导出：

- 头部：`theory <name>`、`imports <list>`、`domains <list>`（可选）、`description "<text>"`。
- 条目：共 12 类（见下表）。`theorem` 条目可带 `proof ... qed` 块，步骤使用稳定 `#[N]` ID 格式。

### 2.2 Item 类型（`core/items.py::item_table`）

| 关键词（`ty`） | 说明 |
|---|---|
| `header`（`header`） | 章节标题 |
| `const`（`def.ax`） | 常量声明（可选 `overloaded`） |
| `type`（`type.ax`） | 公理类型（新增 `TConst`） |
| `typeabbrev`（`type.abbrev`） | 类型同义词：解析期直接展开，不新增类型或公理 |
| `class`（`class`） | 类型类糖声明（供 `'a::C` 展开为前提；无理论扩展，注册解析器状态） |
| `quotient`（`type.quot`） | 商类型：由表示类型与等价关系构造，产出 `abs`/`rep` 常量与商公理 |
| `datatype`（`type.ind`） | 归纳类型（支持互递归家族） |
| `def`（`def`） | 非递归定义 |
| `fun`（`def.ind`） | 递归函数定义（词典序结构递归、度量链、互递归块） |
| `inductive`（`def.pred`） | 归纳谓词 |
| `axiom`（`thm.ax`） | 公理 |
| `theorem`（`thm`） | 定理（可含证明） |

`typeabbrev` 写法为 `typeabbrev <name> [<args>] = <type>`；`quotient` 写法为 `quotient <name> (<abs>, <rep>) <relation> [domain=<pred>]`；`class` 写法为 `class <name> = <pred> (<op> :: <type>, ...)`。参见 [`../debt.md`](../debt.md) §2.2。

### 2.3 理论加载流程

1. `core/basic.py::load_metadata()`：扫描 `library/` 全部 `.pyhol`，建依赖图并拓扑排序。
2. `get_import_order(filenames)`：按拓扑序返回加载列表。
3. `load_theory(filename)` / `load_theory_cache(filename)`：按序加载依赖、导入 `domains` 领域包与 `sympywrapper`，逐条执行 `get_extension()` + `unchecked_extend`（以及 `datgen` / `fungen` 展开钩子）。

### 2.4 `Extension`

五种 `Extension`（见 [`02_kernel.md`](02_kernel.md) §9）：`TConst`、`Constant`、`Theorem`、`Attribute`、`Overload`。`unchecked_extend` 按类型分发到理论表，不重放证明。

### 2.5 自动生成的定理与派生项

- `datatype`：distinct（`_neq`）、inject（`_inject`）、归纳定理（`_induct` + `var_induct` 属性）、分情况定理（`_cases`）；加载期 `core/datgen.py` 生成 `<T>_wf_subterm`、构造子解构函数 `<T>_<C>_<n>` 与 `<T>_size` 族。
- `fun`：每条方程一条 `_def_N` 定理（带 `hint_rewrite`）；`core/fungen.py` 支持时还会生成 `<c>_H`、`<c>_rel`、`<c>_in`、`<c>_rel_wf`、`_exhaustive`、`_cases`、`_elims`、`_induct` 并推导方程。
- `inductive`：每条引入规则（带 `hint_backward`）+ `_cases` / `_induct`。
- `def`：生成 `<cname>_def` 定理。

### 2.6 定义合法性检查与推导（`core/defcheck.py` / `core/measure.py` / `core/fungen.py`）

- `fun`（`def.ind`）：`check_fun_recursion` 检查词典序结构递归（允许一个或多个参数带构造器模式，递归调用须在某模式位置传入直接构造器子项且之前位置保持不变，同一构造器不得重复）。`core/measure.py` 做度量矩阵推理，`core/fungen.py` 在支持范围内由良基递归 `wfrec_h` 推导等式（含多调用与互递归块），超出范围时抛出 `FunGenError` 并退回 `mk_axiom` 路径。
- `datatype`（`type.ind`）：`check_datatype_positivity` 与 `check_family_positivity` 检查严格正性（类型自身不得出现于函数定义域或嵌套于其他归纳类型）。

## 3. 领域扩展机制（`theories/`）

- `.pyhol` 头部 `domains <name>` 声明要加载的领域包；`core/basic.py` 在加载理论时执行 `importlib.import_module('theories.' + domain_name)`。
- 各领域包按需提供 `conv.py`、`macro.py`、`method.py` 等，通过 `@register_macro` / `@register_method` 幂等注册：
  - `theories/logic/`：`conv.py`、`macro.py`、`logic.py`
  - `theories/nat/`：`conv.py`、`macro.py`、`method.py`、`interval.py`、`util_nat.py`
  - `theories/integer/`：`conv.py`、`macro.py`、`method.py`、`omega.py`、`util_integer.py`（加载时注册 omega 的 `auto` 过程）
  - `theories/real/`：`conv.py`、`macro.py`、`method.py`、`simplex.py`、`simplex_strict.py`（后两者不在 `__init__.py` 中导入，按需懒加载）
  - `theories/function/`：`conv.py`、`macro.py`（无 `method.py`）
  - `theories/expr/`：`macro.py`、`method.py`、`util_expr.py`（无 `conv.py`）
- `theories/` 顶层另有跨域模块 `poly.py` 与 `z3rec.py`。
- `method/methods/__init__.py` 启动时预加载 `nat`、`real`、`function`、`expr`、`method.methods.z3` 与 `imperative.imp`（注册 `vcg`），保证 IDE 方法列表在加载任何理论前就可用；`logic` 与 `integer` 由 `.pyhol` 的 `domains` 激活。

## 4. 自动化与求解器

### 4.1 `core/auto.py`

`solve(goal, pts=None, depth=0)`：
1. 若 `goal` 匹配某条件 `pt.prop`，直接返回。
2. 若某条件为合取/析取，分解后递归。
3. 逻辑连接词分解（合取、析取、蕴含、全称）。
4. 先调 `norm(goal, pts)` 归一化；若变为合取则递归。
5. 按 `goal.head`（及否定目标的 `goal.arg.head`）查询 `global_autos` / `global_autos_neg`（无前提时按 `(id(theory.thy), goal)` 查缓存 `solve_record`）。
6. `solve_hints`：基于 `hint_backward` 模式网回链（深度上限 `6`），再试假设中蕴涵的 MP；失败抛 `TacticException`。

`norm(t, pts)` 按 head 查询 `global_autos_norm`。

`auto` 宏（`level=1`，可展开）在 `norm` 规范形比较、`solve` 与 `simp_sweep` 间交错迭代（上限 10 轮），成功零 gap，失败抛错。

求解器注册数量由 `core/tests/auto_test.py` 锁定：`len(global_autos) == 12`（8 sympy + 4 omega）、`len(global_autos_neg) == 6`（2 sympy + 4 omega）。其中 `sympywrapper` 随 `core/basic.py::load_theory_cache` 默认导入，omega 随 `theories/integer` 加载注册。

### 4.2 Z3（`solvers/z3wrapper.py` + `core/macro/z3.py`）

- `solvers/z3wrapper.py` 提供 `convert`、`norm_term`、`solve`，并在加载时把 `(z3_loaded, check_z3, solve)` 注入 `core/macro/z3.py::backend`（`Z3Backend`），避免 `core/macro/` 直接 import `solvers/`。
- `z3` 宏（`level=0` oracle）不可展开；`method/methods/z3.py` 通过 `state.apply_macro` 自我授权落 `oracle` 行。

### 4.3 其他求解器与算法核

| 模块 | 职责 |
|---|---|
| `solvers/omega.py` | 整数线性算术（Omega Test）纯算法核 |
| `theories/integer/omega.py` | omega 的证明装配与 `auto` 注册 |
| `theories/real/simplex.py` / `simplex_strict.py` | Simplex 算法与证明装配 |
| `solvers/tseitin.py` | Tseitin 编码（命题公式 → CNF） |
| `solvers/sat.py` | DPLL SAT 求解 |
| `solvers/congc.py` | 同余闭包（congruence closure） |
| `solvers/sympywrapper.py` | sympy `solveset` 实数/自然数区间判定 |
| `solvers/fologic.py` | 一阶逻辑简化 |
| `solvers/auto.py` | 旧 best-first search 实现 |
| `theories/z3rec.py` | Z3 proof reconstruction（跨域） |

### 4.4 方法层自动化分工

- `simp`：只化简，不关门；全体无前提 `hint_rewrite` 定点重写 + β 归一，must-change。
- `auto`：关门；`auto_macro` 经 `apply_macro` 单行记录，内置 `simp_sweep`。
- `norm`：只证等式；按目标类型经 `core/method.py::norm_registry` 分发到 `nat_norm`（level 10）/ `real_norm`（level 0 oracle）/ `int_norm`（level 10）。

## 5. 语法层（`syntax/`）

| 模块 | 职责 |
|---|---|
| `parser.py` | 基于 lark 的类型/项/定理解析器，类注释 `'a::C` 糖展开；配合 `infertype.py` 做类型推断 |
| `lark_error.py` | 解析错误翻译（区分未定义符号、变量不在上下文、括号未闭合等） |
| `printer.py` | 漂亮打印 |
| `pprint.py` | 高亮打印 AST 表示 |
| `loc_ast.py` | 与 `pprint` 语法一致的位置标注 AST（供前端子项选择器生成 `loc` 路径） |
| `operator.py` | 运算符优先级与结合性表 |
| `settings.py` | 全局设置（`unicode`、`highlight`、`line_length`） |
| `pyhol.py` | `.pyhol` 格式解析与导出（仅稳定 `#[N]` ID 格式） |
| `logicops.py` | 逻辑常量（`true`/`false`/`neg`/`conj`/`disj`/`exists`）的 Python 侧构造函数与普通识别函数（引用 `logic_base.pyhol` 中的定义，不属于内核） |
| `numeral.py` | `NatType`/`IntType`/`RealType`、二进制数字、算术常量构造器与 `Term` 运算符重载糖（不属于内核） |
| `function_tools.py` / `list_tools.py` / `set_tools.py` / `string_tools.py` | 集合、列表、字符串、函数记号工具 |

## 6. 应用层

### 6.1 Flask 后端（`backend/`）

- `backend/app.py`：应用工厂 `create_app()` 与模块级单例 `app = create_app()`。
- `backend/__init__.py`：导入单例 `app` 后依次加载 `ide`、`ide_v2`、`imperative`、`manual`，将全部 23 条路由注册到单例上；`backend/__main__.py` 为启动入口。
- `backend/ide.py`（10 条）：`/api/item-schema`、`/api/find-files`、`/api/load-json-file`、`/api/save-file`、`/api/check-modify`、`/api/remove-file`、`/api/rename-file`、`/api/validate-theory`、`/api/theorem-search`、`/api/theory-status`。
- `backend/ide_v2.py`（7 条）：`/api/v2/init-saved-proof`、`/api/v2/apply-method`（含 `history_entry`）、`/api/v2/trust-report`、`/api/v2/backward-search`、`/api/v2/forward-search`、`/api/v2/subterm-ast`、`/api/v2/subterm-rewrites`。对接 `StableProofState`；请求体可传 `trust`，省略时默认用 `core/verify.py::COMPUTATION_ORACLES`。
- `backend/imperative.py`（4 条）：`/api/imp-list`、`/api/imp-load`、`/api/imp-save`、`/api/imp-compile`。
- `backend/manual.py`（2 条）：`/api/manual-list`、`/api/manual-load`。

> 测试或嵌入应使用 `from backend import app` 获取单例；再次调用 `create_app()` 返回的是未注册路由的新实例。

### 6.2 前端（`frontend/`）

Vue 3 + Vite 单页应用，路由（`src/router.js`）：
- `/` → `Index.vue`（首页）
- `/ide` → `Editor.vue`（HOL 证明 IDE）
- `/program` → `ProgramIDE.vue`（程序验证 IDE）
- `/manual` → `Manual.vue`（手册阅读）

开发服务器端口 8080，`vite.config.js` 将 `/api` 代理至 Flask（`http://127.0.0.1:5000`）；`src/api/index.js` 使用 axios（`baseURL: '/api'`）。

`Editor.vue` 采用全宽单栏向下展开、列表/编辑/证明三态互斥布局，按 item 类型分发到 `components/items/*Edit.vue`（覆盖 `item_table` 全部条目，含 `type.abbrev` 与 `type.quot`）。证明面板 `components/proof/ProofArea.vue` 使用按后端 `method_meta.priority` 排序的平铺按钮面板 + `Recent` 常用条（`localStorage`）+ 内联参数栏，并提供定理补全键盘导航、全局快捷键，以及在 `rewrite` 的 `loc` 模式下按需打开 `SubtermPicker.vue` 点选子项。

### 6.3 校验监控与增量验证（`core/verify.py` + `core/incremental.py` + `core/basic.py`）

- `core/verify.py::validate_theory(filename, *, force=False, trust=frozenset())` 返回当前文件的 `(statuses, errors)`：定理状态为 `VALID` / `DEP_FAILED` / `STEP_FAILED` / `UNPROVED`，`axiom` 条目记为 `AXIOM`。
- `core/incremental.py` 维护反向依赖图（`reverse_imports`）、条目哈希首差异位置（`first_diff_index`）、传递导入哈希（`imports_epoch`）与校验栈哈希（`checker_epoch`），实现文件级缓存（`.cache/*.json`）与条目级后缀重放；`force=True` 忽略缓存全量重验。
- 跨理论累积的状态表（供 `/api/theory-status` 读取）保存在 `core/basic.py`（`statuses` / `errors` / `get_all_statuses` / `set_status` / `set_error`）；`method/stable_state.py` 注入 replay 函数，不参与状态判定。

## 7. 目录索引

| 目录 | 职责 |
|---|---|
| `kernel/` | 逻辑内核（`type`/`term`/`term_ord`/`thm`/`proof`/`proofterm`/`theory`/`macro`/`extension`/`report`/`replay`/`bootstrap`） |
| `core/` | 逻辑层基础设施（`conv`/`macro`/`matcher`/`auto`/`search`/`items`/`defcheck`/`datgen`/`fungen`/`measure`/`verify`/`incremental`/`basic`/`context`/`logic`/`method`） |
| `tactic/` | 逆向翻译层（`goal.py`、`steps.py`） |
| `method/` | 方法层与证明状态（`methods/`、`stable_state.py`、`init.py`） |
| `theories/` | 领域扩展包（`logic`/`nat`/`real`/`integer`/`function`/`expr`）及 `poly.py`、`z3rec.py` |
| `syntax/` | 解析、打印、设置、`loc_ast`、`.pyhol` 格式 |
| `solvers/` | 算法核与外部求解器（`z3wrapper`/`omega`/`tseitin`/`sat`/`congc`/`sympywrapper`/`fologic`/`auto`） |
| `backend/` | Flask 后端 API 与 `__main__.py` |
| `frontend/` | Vue 3 前端 |
| `library/` | 理论库（98 个 `.pyhol` 文件） |
| `imperative/` | Hoare 逻辑程序验证（`.imp` 格式） |
| `repl/` | 自洽 REPL（交互/脚本/常驻三模式；见 `repl/repl-client.md`） |
| `util/` | 纯工具函数（`name`/`typecheck`/`unionfind`） |
| `manual/` | 本手册（8 章） |

## 8. 数据流

### 8.1 理论加载

```
kernel/theory.py::EmptyTheory()（预置 bool / fun / equals / implies / all）
  ↓
.pyhol 文件
  ↓ syntax/pyhol.py::parse_pyhol
dict
  ↓ core/items.py::parse_item（含 defcheck / class 登记）
Item 对象 (.get_extension()) + datgen / fungen 派生项
  ↓ theory.unchecked_extend
theory.thy.data 更新（type_sig / term_sig / theorems / theorems_svar / attributes / overload / datatype_constrs）
```

### 8.2 证明校验

```
theorem.steps（.pyhol，稳定 #[N] ID 字典）
  ↓ method/stable_state.py::StableProofState.apply_method_dict（sid → 位置 id）
  ↓ method/methods/core.py::apply_method
Method.apply → Tactic / Macro → ProofTerm
  ↓ ProofTerm.export()
线性 Proof
  ↓ core/verify.py::verify（宏按 level 展开为扁平流、核对 trust 集、构建信任报告与四态判定）
  ↓ kernel/replay.py::replay（封闭 18 条规则：15 原语 + 3 假设规则 + 结构行）
最终 Thm + 信任报告（axioms / oracles / gaps）
```

`verify(compute_only=True)` 为方法层的增量校验（每步重推并缓存，跳过末尾的独立原语重放）；完整 `verify()` 才跑 `kernel/replay.py`。`repl/` 与 `backend/` 均通过 `method/` 通道操作，不直连内核。

---

**下一章**：[`08_naming_structure.md`](08_naming_structure.md) — 命名规则与并列 API 归属。

**返回**：[`README.md`](README.md)
