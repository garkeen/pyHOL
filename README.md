# <img src="frontend/public/logo.svg" alt="pyHOL" width="28" height="28" align="absmiddle" /> pyHOL

pyHOL 是基于 [holpy](https://github.com/bzhan/holpy)（Bohua Zhan 用 Python 实现的高阶逻辑（HOL）定理证明器）二次开发的项目，在原作基础上经过大规模重构而来。用户不用写结构化证明语言，通过点击式方法完成证明；底层是 LCF 风格内核，每一步都可独立校验。

**致谢与出处**：原项目 [bzhan/holpy](https://github.com/bzhan/holpy) 是本项目的根基；本项目沿用并保留其原始许可证，详见下文 [License](#license) 与 [LICENSE](LICENSE) 文件。

## 架构总览

```
kernel/          逻辑内核（Type/Term/Thm/15原语/ProofTerm/Theory）
  │   15 条原语是唯一凭空构造定理的入口
  ▼
core/            逻辑层（Conv/Macro/Matcher/Context/Auto/Search/Verify）
  │   组合原语与宏，提供自动化基础设施
  ▼
method/ + backend/ 应用层（Method/ProofState/Flask API）
                  面向用户的 API 与 web IDE
```

信任的核心思想：只通过一组有限的、正确实现了 HOL 原始推理规则的函数来构造定理，就能信任证明。证明的踪迹可存下来独立校验。

## 快速开始

```powershell
# Windows：一键启动后端（Flask :5000）+ 前端（Vite :8080）
.\dev.ps1
# 打开 http://localhost:8080
```

```bash
# 只起后端
python -m backend
# 只起前端
cd frontend && npm install && npm run dev
```

前端路由：`/` 首页、`/ide` HOL 证明 IDE、`/program` 程序验证 IDE、`/manual` 手册阅读。

## 文档

- [`arch.md`](arch.md) — 项目架构总览（分层、信任模型、数据流、依赖律）
- [`debt.md`](debt.md) — 两条债务合并后的总目标、覆盖率、路线图与验收
- [`manual/`](manual/) — 8 章架构手册（越根本越详细，含命名与结构规范）

## 测试与验证

```bash
# 单元回归（平时只跑相关模块）
python -m pytest core/tests/ theories/logic/tests/ -q
python -m pytest method/tests/method_test.py -q

# 跨层集成（较贵：重放 imperative 编译出的 VC；incremental 会 force 重验 logic_base/option）
python -m pytest imperative/tests/imp_validate_test.py core/tests/incremental_validate_test.py -q

# 全库定理验证（很贵！平时不要跑）
python validate_library.py            # 按缓存跳过未改动的理论
python validate_library.py --force    # 忽略缓存，全量重验
```

验证结果缓存在顶层 `.cache/`（`gitignore`，命中即跳过重放）。

## 手册

完整手册在 [`manual/`](manual/)（共 8 章，越根本越详细）：

1. `01_hol_logic.md` — HOL 逻辑基础（纯理论，无代码）
2. `02_kernel.md` — 内核实现（Type/Term/Thm/原语/ProofTerm）
3. `03_macro.md` — 宏系统与信任模型
4. `04_conv_matcher.md` — 转换与匹配
5. `05_tactic.md` — 策略系统
6. `06_method.md` — 方法层与证明状态
7. `07_system.md` — 系统组织总览（理论加载、自动化、目录索引、数据流）
8. `08_naming_structure.md` — 命名规则、后缀语义与 canonical API 归属

阅读路线：新手按 01→08 顺序；开发者按需跳读（可信度看 01–03，自动化看 04–05，`.pyhol` 格式看 06–07，命名/API 归属看 08）。也可起服务后在 `/manual` 在线阅读。

## 目录索引

| 目录 | 职责 |
|---|---|
| `kernel/` | 逻辑内核（Type/Term/Thm/原语/Proof/ProofTerm/Theory/Macro/Extension/Report） |
| `core/` | 逻辑层基础设施（Conv/Macro/Matcher/Auto/Search/Verify/Items/Defcheck） |
| `tactic/` | 逆向翻译层（`goal.py` 的 Goal + `steps.py` 的 rule/cases/induct/...） |
| `method/` | 方法层与证明状态（ProofState/Method/StableState） |
| `theories/` | 领域扩展包（logic/nat/real/integer/function/expr） |
| `syntax/` | 解析、打印、设置、`.pyhol` 格式 |
| `solvers/` | 外部求解器与自动证明（Z3/Omega/Simplex/Tseitin/SAT/Congc/Sympy） |
| `backend/` | Flask 后端 API |
| `frontend/` | Vue 3 前端 |
| `library/` | 理论库（`.pyhol` 文件） |
| `imperative/` | Hoare 逻辑程序验证（独立子模块，`.imp` 格式） |
| `repl/` | 自洽 REPL（交互/脚本/常驻，不依赖前后端） |
| `util/` | 工具函数 |
| `manual/` | 本手册 |

## 速查

15 条原语：`assume` / `implies_intr` / `implies_elim` / `reflexive` / `symmetric` / `transitive` / `combination` / `equal_intr` / `equal_elim` / `subst_type` / `substitution` / `beta_conv` / `abstraction` / `forall_intr` / `forall_elim`

信任级别：`None` 永远展开 / `0` oracle（不可展开，需在验证的 `trust` 集中具名放行）/ `1` 标准宏 / `10` 领域计算

`.pyhol` 条目关键字：`header` / `constant` / `type` / `typeabbrev`（类型同义词）/ `quotient`（商类型）/ `datatype` / `definition` / `fun` / `inductive` / `axiom` / `theorem` / `class`（`'a::C` 注解的类声明，见 `library/order.pyhol`）

## License

本项目基于 [bzhan/holpy](https://github.com/bzhan/holpy) 二次开发，沿用其原始许可证（BSD 三条款，Copyright (c) 2018, bhzhan），全文见 [LICENSE](LICENSE)，未做任何修改。
