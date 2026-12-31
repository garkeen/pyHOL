# 内核：类型、项、定理与原语

逻辑基础见 [`01_hol_logic.md`](01_hol_logic.md)。本章对应 `kernel/` 目录：`type.py`、`term.py`、`thm.py`、`proof.py`、`proofterm.py`、`theory.py`、`extension.py`、`report.py`、`term_ord.py`、`replay.py`、`bootstrap.py`。

## 1. 类型（`kernel/type.py`）

### 1.1 类层次

```
Type
├── STVar(name)              schematic 类型变量，打印 ?'a
├── TVar(name)               类型变量，打印 'a
└── TConst(name, *args)      类型构造器，args 为参数元组
```

`Type(arg)` 构造器：若 `arg` 已是 `Type` 则直接复制；若是字符串则调用 `type_parser`（默认由 `syntax/parser.py` 注入）。

### 1.2 预定义类型

`kernel/type.py` 只定义布尔类型与函数类型构造器：

| 名字 | 含义 |
|---|---|
| `BoolType` | `TConst("bool")` |
| `TFun(*args)` | 构造函数类型 `arg₁ ⇒ arg₂ ⇒ … ⇒ argₙ`（右结合，底层为 `TConst("fun", ...)`） |

`NatType`、`IntType`、`RealType` 定义在 `syntax/numeral.py`（对应库中声明的 `nat`/`int`/`real` 类型），不属于 `kernel/`。

### 1.3 常用方法

| 方法 | 说明 |
|---|---|
| `is_stvar()` / `is_tvar()` / `is_tconst()` | 类型判断 |
| `is_fun()` | 是否函数类型 |
| `domain_type()` / `range_type()` | `A ⇒ B` 取 `A` / `B` |
| `strip_type()` | `A₁⇒…⇒Aₙ⇒B` 返回 `([A₁,…,Aₙ], B)` |
| `subst(tyinst)` | 按 `TyInst` 替换 schematic 类型变量 |
| `match(T)` / `match_incr(T, tyinst)` | 匹配，返回/累积 `TyInst` |
| `get_stvars()` / `get_tvars()` | 收集 schematic/普通类型变量 |

`TyInst` 是 `UserDict`，键为类型变量名，值为 `Type`。

## 2. 项（`kernel/term.py`）

### 2.1 六种项构造器

| 构造器 | 字段 | 说明 |
|---|---|---|
| `SVar(name, T)` | `name`, `T`, `_id` | schematic 变量，打印 `?name` |
| `Var(name, T)` | `name`, `T`, `_id` | 变量 |
| `Const(name, T)` | `name`, `T`, `_id` | 常量 |
| `Comb(fun, arg)` | `fun`, `arg`, `_id` | 函数应用 |
| `Abs(var_name, var_T, body)` | `var_name`, `var_T`, `body`, `_id` | λ 抽象（`var_name` 仅建议名） |
| `Bound(n)` | `n`, `_id` | de Bruijn 索引 |

每个项有 `_id = id(self)`，用于快速同一性比较与缓存。

### 2.2 相等与哈希

- `__eq__` 按 α-等价比较（忽略 `var_name`，比较 `var_T` 与 `body`）。
- `__hash__` 按构造器结构元组（`SVAR`/`VAR`/`CONST`/`COMB`/`ABS`/`BOUND`）计算并缓存在 `self._hash_val`。
- `__copy__` 递归复制项节点（类型对象共享）。

### 2.3 类型获取

| 方法 | 说明 |
|---|---|
| `get_type()` | 轻量类型获取（不做完整类型检查） |
| `checked_get_type()` | 完整类型检查，失败抛 `TypeCheckException` |
| `is_open()` | 是否含未绑定的 `Bound` |

### 2.4 函数应用与解构

| 方法/属性 | 说明 |
|---|---|
| `t(arg1, arg2, ...)` | `__call__`，构造 `Comb(Comb(t, arg1), arg2)` |
| `strip_comb()` | `f t₁…tₙ` 返回 `(f, [t₁,…,tₙ])` |
| `head` | 取 `f` |
| `args` | 取 `[t₁,…,tₙ]` |
| `arg1` | 二元运算的左参数（`f a b` 中的 `a`） |
| `arg` | `Comb` 的参数字段（二元运算 `f a b` 中的右参数 `b`） |
| `lhs` / `rhs` | 等式的左/右（要求 `is_equals()`） |

### 2.5 内核谓词与外置语法谓词

`kernel/term.py` 只认识内核预置的三个常量，提供的识别方法与剥离方法如下：

| 方法 | 识别内容 |
|---|---|
| `is_implies()` / `strip_implies()` | `implies`（2 参数）；剥离 `s₁ ⟶ … ⟶ sₙ ⟶ t` 为 `([s₁,…,sₙ], t)` |
| `is_forall()` / `strip_forall()` | `all`（1 参数）；剥离全称量词 |
| `is_equals()` / `is_reflexive()` | `equals`（2 参数）；是否 `t = t` |
| `is_binop()` | 二元函数应用结构 |
| `is_VAR()` | 内部变量声明标记 `_VAR` |

其余连接词与比较运算符的识别函数不在 `kernel/` 内：
- `syntax/logicops.py` 提供普通函数 `is_not()`、`is_conj()`、`strip_conj()`、`is_disj()`、`strip_disj()`、`is_exists()`、`strip_exists()`（对应 `library/logic_base.pyhol` 中定义的常量）。
- `syntax/numeral.py` 提供算术比较谓词（如 `is_less()` 等）。

### 2.6 替换与 β-变换

| 方法 | 说明 |
|---|---|
| `subst_type(tyinst)` | 替换类型变量 |
| `subst(inst)` | 替换项变量（`Inst`，先匹配类型再替换） |
| `incr_boundvars(inc)` | 提升松散 bound 变量 |
| `subst_bound(t)` | `Abs` 的 body 中用 `t` 替换 `Bound(0)`（β-变换的核心） |
| `beta_conv()` | `(λx. t₁) t₂` → `t₁[t₂/x]` |
| `beta_norm()` | 完全 β-归一化 |
| `subst_norm(inst)` | `subst` + `beta_norm` |
| `abstract_over(t)` | 把 `t` 在 `self` 中替换为 `Bound`（`Lambda` 的辅助） |

`Inst` 含三层：`tyinst`（类型）、`var_inst`（普通变量）、`abs_name_inst`（绑定变量改名）。

### 2.7 数字与算术（位于 `syntax/numeral.py`）

`kernel/term.py` 不包含数字或算术定义。二进制表示（`zero`、`one`、`bit0`、`bit1`）、`Binary(n)`、`Number(T, x)`、`Nat(n)`/`Int(n)`/`Real(r)` 以及 `Term` 上的算术运算符重载均由 `syntax/numeral.py` 作为语法糖提供，所引用的常量声明在 `nat`/`int`/`real` 理论中。

### 2.8 内核预定义常量与辅助构造器

`kernel/term.py` 只定义内核三个基础常量的构造器与组合辅助函数：

- `implies`（`Const("implies", bool ⇒ bool ⇒ bool)`）、`Implies(*args)`
- `equals(T)`（`Const("equals", T ⇒ T ⇒ bool)`，具体类型走 LRU 缓存）、`Eq(s, t)`
- `forall(T)`（`Const("all", (T ⇒ bool) ⇒ bool)`，具体类型走 LRU 缓存）、`Forall(*args)`
- `Lambda(*args)`（构造嵌套 `Abs`，不依赖额外常量）

`kernel/` 全目录不引用 `true`、`false`、`neg`、`conj`、`disj`、`exists`：
- 这些基础逻辑常量的**唯一逻辑定义**在 [`library/logic_base.pyhol`](../library/logic_base.pyhol)（完全由 `equals`、`implies`、`all` 和 `λ` 定义）。
- Python 侧的 `true`、`false`、`neg`、`conj`、`disj`、`exists`、`Not`、`And`、`Or`、`Exists` 只是 `syntax/logicops.py` 提供的语法糖句柄，按名字引用 `logic_base.pyhol` 中的常量。
- `plus(T)`、`minus(T)`、`times(T)`、`less_eq(T)` 等算术常量构造器位于 `syntax/numeral.py`。

## 3. 定理（`kernel/thm.py`）

### 3.1 `Thm` 类

```python
class Thm:
    prop: Term          # 命题
    hyps: Tuple[Term]   # 假设（元组，视为集合）
```

构造器 `Thm(prop, *hyps)`：`hyps` 中每项可为 `Term` 或 `tuple`，自动去重。

- `assums` / `concl`：从 `prop` 用 `strip_implies` 取假设列表与结论。
- `lhs` / `rhs`：结论为等式时的左右。
- `__eq__`：`set(hyps)` 相同且 `prop` 相同。
- `can_prove(target)`：`prop` 相同且 `set(hyps) ⊆ set(target.hyps)`（**子集语义**）。
- `check_thm_type()`：校验所有 `hyps` 与 `prop` 类型为 `bool`。

### 3.2 15 条原始推理规则

全部为 `Thm` 的 `@staticmethod`。参数不合法时抛 `InvalidDerivationException`。

| # | 规则 | 签名 | 说明 |
|---|---|---|---|
| 1 | `assume(A)` | `Term -> Thm` | `A ⊢ A` |
| 2 | `implies_intr(A, th)` | `Term, Thm -> Thm` | `th` 去掉 `A` 得 `⊢ A ⟶ th.concl` |
| 3 | `implies_elim(th1, th2)` | `Thm, Thm -> Thm` | MP：`th1=A⟶B`, `th2=A` 得 `B` |
| 4 | `reflexive(x)` | `Term -> Thm` | `⊢ x = x` |
| 5 | `symmetric(th)` | `Thm -> Thm` | `x=y` 得 `y=x` |
| 6 | `transitive(th1, th2)` | `Thm, Thm -> Thm` | `x=y`, `y=z` 得 `x=z` |
| 7 | `combination(th1, th2)` | `Thm, Thm -> Thm` | `f=g`, `x=y` 得 `f x = g y` |
| 8 | `equal_intr(th1, th2)` | `Thm, Thm -> Thm` | `A⟶B`, `B⟶A` 得 `A=B` |
| 9 | `equal_elim(th1, th2)` | `Thm, Thm -> Thm` | `A=B`, `A` 得 `B` |
| 10 | `subst_type(tyinst, th)` | `TyInst, Thm -> Thm` | 类型变量替换 |
| 11 | `substitution(inst, th)` | `Inst, Thm -> Thm` | 项变量替换 |
| 12 | `beta_conv(t)` | `Term -> Thm` | `⊢ (λx.t₁) t₂ = t₁[t₂/x]` |
| 13 | `abstraction(x, th)` | `Term, Thm -> Thm` | `t₁=t₂` 得 `(λx.t₁)=(λx.t₂)`，`x` 不在 `hyps` |
| 14 | `forall_intr(x, th)` | `Term, Thm -> Thm` | 得 `∀x. th.concl`，`x` 不在 `hyps` |
| 15 | `forall_elim(s, th)` | `Term, Thm -> Thm` | `∀x.t` 得 `t[s/x]` |

`primitive_deriv` 字典：规则名 → `(函数, 参数签名)`，用于重放分发。

### 3.3 辅助与洞构造器

- `mk_VAR(v)`：构造内部命题 `_VAR(v)`（用于声明变量）。
- `convert_svar(th)`：把 `Var` 转为 `SVar`（用于定理的 schematic 版本）。
- `Thm.sorry(prop, *hyps)`：匿名未完成缺口（`sorry` 假设规则）。
- `Thm.axiom(prop)`：理论公理（`axiom` 假设规则，生产入口仅 `core/defcheck.mk_axiom`）。
- `oracle_thm(name, prop, *hyps)`（模块级函数）：具名 level-0 oracle 宏结果（`oracle` 假设规则）。

`Thm(...)` 构造器本身在 Python 层不是抽象类型，所以由 `kernel/tests/thm_priv_test.py` 静态禁止 `kernel/` 之外的生产代码裸调 `Thm(...)`，强制走上述命名通道或 `ProofTerm`。

## 4. 线性证明（`kernel/proof.py`）

### 4.1 `ItemID`

`ItemID` 表示证明项的层级编号，如 `"1.2.0"` → `(1, 2, 0)`。支持：

- `incr_id_after(start, n)`：在 `start` 前插入 `n` 行时的编号调整。
- `decr_id(id_remove)`：删除一行时的编号调整。
- `can_depend_on(other)`：当前项能否依赖 `other`（同一父级且编号更大）。

### 4.2 `ProofItem`

```python
class ProofItem:
    id: ItemID
    rule: str                  # 规则名（原语名/宏名/theorem/sorry/variable/reference/oracle/subproof/空串）
    args                       # 规则参数
    prevs: List[ItemID]        # 输入 sequent 的编号
    th: Optional[Thm]          # 该步得到的定理（校验时填充或核对）
    subproof: Optional[Proof]  # 展开宏或 intro 子证明
```

### 4.3 `Proof`

```python
class Proof:
    items: List[ProofItem]
```

- `Proof(*assums)`：初始化时为每个假设生成一条 `assume` 项。
- `add_item(id, rule, args=, prevs=, th=)`：追加。
- `find_item(id)`：按 `ItemID` 查找（支持跨层）。
- `insert_item(item)`：按 `item.id` 插入到正确位置。
- `get_sorrys()`：返回所有 `sorry` gap。

## 5. 证明项（`kernel/proofterm.py`）

### 5.1 `ProofTerm`

```python
class ProofTerm:
    rule: str
    args
    prevs: List[ProofTerm]
    th: Thm
    gaps: List[Thm]      # 证明中的 sorry 列表
```

构造器 `ProofTerm(rule, args, prevs, th)`：
- `rule == 'atom'`：直接用 `th`（引用已有证明项）。
- `rule == 'sorry'`：`th` 为 gap，`gaps = [th]`。
- `rule == 'variable'`：声明变量，`th = Thm.mk_VAR`。
- `rule == 'theorem'`：从 `theory.get_theorem(args)` 取。
- `rule in primitive_deriv`：调原语函数算 `th`。
- 否则：经宏表计算或使用传入的 `th`。

`ProofTerm` 不可变，所有组合方法返回新 `ProofTerm`。模块级 `eval_macro(name, args, prevs=[])` 用于按宏名求值并生成 `ProofTerm`。

### 5.2 原语对应方法

`ProofTerm` 提供与 15 条原语一一对应的方法：`assume` / `reflexive` / `theorem` / `sorry` / `atom` / `variable`（静态）、`symmetric` / `transitive` / `combination` / `equal_intr` / `equal_elim` / `implies_intr` / `implies_elim` / `subst_type` / `substitution` / `abstraction` / `forall_intr` / `forall_elim` / `beta_conv`。

`transitive` 和 `implies_elim` 支持多参数链式调用。`equal_elim` / `transitive` 遇到自反等式会自动跳过。

### 5.3 转换应用 API

| 方法 | 作用 |
|---|---|
| `on_prop(*cvs)` | 对 `th.prop` 依次应用 conv |
| `on_arg(*cvs)` | 对 `th.prop.arg` 应用 |
| `on_lhs(*cvs)` | 对等式左端应用 |
| `on_rhs(*cvs)` | 对等式右端应用 |

### 5.4 `export`

`export(prefix=None, prf=None, subproof=True)`：把 `ProofTerm` 树转为线性 `Proof`。用 `seq_to_id` 字典去重（相同 `th` 只导出一次）。

> `ProofTerm` 不依赖策略层或验证器（已无 `tac`/`tacs`/`check` 方法）；策略调用与独立验证分别在 `tactic/`、`method/` 和 `core/verify.py` + `kernel/replay.py`。

## 6. 理论（`kernel/theory.py`）

### 6.1 `Theory` 类

```python
class Theory:
    data: dict      # 七张表（见下）
    version: int    # 每次扩展自增，供 core/basic 判断是否需重建理论
```

七张表：

| 键 | 值 | 说明 |
|---|---|---|
| `type_sig` | `{name: arity}` | 类型构造器的元数 |
| `term_sig` | `{name: Type}` | 常量的最一般类型 |
| `theorems` | `{name: Thm}` | 已证定理（`Var` 版） |
| `theorems_svar` | `{name: Thm}` | 已证定理（`SVar` 版，缓存） |
| `attributes` | `{name: (attr,...)}` | 定理属性 |
| `overload` | `{name: True}` | 重载常量 |
| `datatype_constrs` | `{name: constrs}` | 归纳类型构造子表（供 `defcheck`/`datgen` 等使用） |

定理验证状态（`statuses` / `errors`）属于验证流水线输出，不在内核中；它保存在 `core/basic.py`。`EmptyTheory()` 启动时先创建前 6 张表；`datatype_constrs` 在首次调用 `add_datatype_constrs` 时懒创建（`kernel/theory.py:161`）。

### 6.2 `EmptyTheory()` 预置符号与 `logic_base.pyhol` 的关系

`thy` 是全局 `Theory` 单例。`EmptyTheory()` 是加载任何 `.pyhol` 文件前的最小理论，**只预置 2 个类型、3 个常量、0 条公理**：

| 种类 | 名称 | 签名 | 依赖它的原语 |
|---|---|---|---|
| 类型 | `bool` | arity `0` | 命题与 Sequent 类型检查 |
| 类型 | `fun` | arity `2` | 函数类型、应用与 λ 抽象 |
| 常量 | `equals` | `'a ⇒ 'a ⇒ bool` | `reflexive`、`symmetric`、`transitive`、`combination`、`equal_intr`、`equal_elim`、`beta_conv`、`abstraction` |
| 常量 | `implies` | `bool ⇒ bool ⇒ bool` | `implies_intr`、`implies_elim` |
| 常量 | `all` | `('a ⇒ bool) ⇒ bool` | `forall_intr`、`forall_elim` |

因为上述 5 个符号在加载任何 `.pyhol` 之前就已在 `type_sig`/`term_sig` 中存在，[`library/logic_base.pyhol`](../library/logic_base.pyhol) 直接用它们定义 `true`、`false`、`neg`、`conj`、`disj`、`exists` 等常量。为了在查阅理论库和 IDE 中也能看到这 5 个内核预置符号，`logic_base.pyhol` 顶部放置了带 `_` 前缀的展示用镜像项（`_bool`、`_fun`、`_equals`、`_implies`、`_all`，常量签名中用 `_bool`），避免与内核真实符号重名；**它们仅用于展示说明，不会被任何代码或定理引用**（并在 `library/tests/naming_test.py` 中列为豁免名）。

`fresh_theory()` 是上下文管理器，保存并恢复全局 `thy`。

### 6.3 关键方法

| 方法 | 说明 |
|---|---|
| `check_type(T)` / `check_term(t)` | 良构性检查 |
| `unchecked_extend(exts)` | 不校验证明地扩展（加载路径） |
| `checked_extend(exts)` | 带检查地扩展（测试用） |
| `get_theorem(name, svar=True)` | 取定理（默认返回 `SVar` 版） |
| `get_overload_const_name(name, T)` | 重载常量的展开名 |
| `verify(prf, axioms=frozenset())` | 内核侧校验封装（转发到 `kernel/replay.py`） |

### 6.4 证明校验已拆分为两半

`kernel/theory.py` 不再包含旧的 `check_proof` / `check_level`。现在的验证分为两层：

1. **`core/verify.py::verify`**（认识宏）：按 `level` 展开宏为临时扁平流，核对 `trust` 集合与 `no_gaps`，记录信任报告与四态判定（`VALID` / `DEP_FAILED` / `STEP_FAILED` / `UNPROVED`）。
2. **`kernel/replay.py::replay`**（不认识宏）：只执行 15 条原语 + 3 条假设规则 + 结构行，核对 `res_th.can_prove(seq.th)`（子集语义）与 `check_thm_type`。

## 7. 独立重放与内核自举

### 7.1 `kernel/replay.py`

`replay(prf, axioms=frozenset()) -> (Thm, holes)` 是纯函数，不改写证明、不读理论状态表：

- 封闭规则集：15 条原语 + 3 条假设规则（`sorry`、`axiom`、`oracle`），遇到其余规则名直接抛 `ReplayException`。
- 另识别结构行：`""`（空行跳过）、`theorem`（命中注入的 `axioms` 集则记一条 `("axiom", name, th)`）、`variable`（`Thm.mk_VAR`）、`reference`（按 `prevs[0]` 复用已推导定理）、`subproof`（递归重放）。
- 返回 `holes = [(rule, label, Thm)]`，`rule ∈ {'sorry', 'axiom', 'oracle'}`。

### 7.2 `kernel/bootstrap.py`

`bootstrap_macros` 是只用 15 条原语构建 `ProofTerm` 的最小宏表（当前含 `intros`、`trivial`），与 `kernel.theory.global_macros` 分开存放。`expand_macro_proof` 可在纯 `kernel + syntax` 环境下把这些宏展开为原语流并立即经 `kernel.replay` 复核。

## 8. 宏的注册与查找（`kernel/theory.py` + `kernel/macro.py`）

`global_macros` 字典：宏名 → `Macro` 实例。

- `register_macro(name)`：装饰器，注册宏类并填入 `macro.name`（幂等，支持重载）。
- `has_macro(name)`：宏存在且其 `limit` 定理已在理论中。
- `get_macro(name)`：取宏实例。

宏的 `level` / `sig` / `limit` 字段见 [`03_macro.md`](03_macro.md)。

## 9. 扩展（`kernel/extension.py`）

五种 `Extension`：

| 类 | 说明 |
|---|---|
| `TConst(name, arity)` | 添加类型构造器 |
| `Constant(name, T, ref_name=)` | 添加常量（`ref_name` 为重载展开名） |
| `Theorem(name, th, prf=None)` | 添加定理（`prf=None` 为公理） |
| `Attribute(name, attribute)` | 给定理加属性 |
| `Overload(name)` | 标记常量为可重载 |

`unchecked_extend` 遍历 `exts`，按类型分发到 `extend_type` / `extend_constant` / `add_theorem` 等。

## 10. 报告（`kernel/report.py`）

### 10.1 `ProofReport`

记录校验过程中的统计与信任信息：总步数（`steps`）、定理调用次数（`thm_steps`）、原语步数（`prim_steps`）、宏步数（`macro_steps`）、用到的定理名集合（`th_names`）、求值/展开的宏名集合（`macros_eval` / `macros_expand`），以及洞信息（`gaps` / `oracles` / `axioms`）。

### 10.2 `ExtensionReport`

记录 `checked_extend` 时添加的公理列表。

## 11. 项序（`kernel/term_ord.py`）

`fast_compare(t1, t2)` / `fast_compare_typ(T1, T2)`：先按 size、再按类型、再按结构的字典序比较，用于多项式归一化、度量和 `Thm.__hash__` 排序。

## 12. 信任模型要点

1. **15 条原语 + 3 条洞构造器**：`Thm.sorry`、`Thm.axiom`、`oracle_thm` 是唯三的假设构造通道；`kernel/tests/thm_priv_test.py` 静态禁止 `kernel/` 外裸调 `Thm(...)`。
2. **加载与校验分离**：`unchecked_extend` 只装载声明与公理，不重放证明；独立验证统一走 `core/verify.py::verify` → `kernel/replay.py::replay`。
3. **定义检查与派生**：`core/defcheck.py` 对 `fun`（`def.ind`）执行词典序结构递归检查、对 `datatype`（`type.ind`，含互递归家族）执行严格正性检查；加载期 `core/datgen.py` 生成 `<T>_wf_subterm` / 解构函数 / `size` 族，`core/fungen.py` 在支持范围内由良基递归推导等式（超出当前范围时保留 `mk_axiom` 路径）。
4. **宏信任级别**：`level` 为 `None` / `1` / `10` 的宏在验证时一律展开为原语流；`level == 0` 的 oracle 不可展开，必须在 `trust` 集合中具名放行。
5. **可独立重验**：任何 `ProofTerm` 可 `export` 为线性 `Proof`，经 `core/verify.verify` 展开后交 `kernel/replay.replay` 用封闭规则集重放。

---

**下一章**：[`03_macro.md`](03_macro.md) — 宏系统与信任级别。
