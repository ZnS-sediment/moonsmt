# MoonSMT — 纯 MoonBit 多后端工业级 SMT-LIB 2.6 求解器与程序验证引擎

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)
[![Pure MoonBit](https://img.shields.io/badge/Language-100%25%20Pure%20MoonBit-6366f1.svg)](https://www.moonbitlang.cn/)
[![Targets: WasmGC | Native | JS](https://img.shields.io/badge/Targets-WasmGC%20%7C%20Native%20%7C%20JS-22d3ee.svg)](ARCHITECTURE.md)
[![WasmGC 体积: ~274 KB](https://img.shields.io/badge/WasmGC%20%E4%BA%8C%E8%BF%9B%E5%88%B6-~274%20KB-34d399.svg)](#%E5%B7%A5%E7%A8%8B%E8%A7%84%E6%A8%A1%E4%B8%8E%E4%BD%93%E7%A7%AF%E6%8C%87%E6%A0%87)

[English README](README.md) · [架构与算法设计文档](ARCHITECTURE.md) · [项目申报书（一页说明）](PROPOSAL.md) · [更新日志](CHANGELOG.md)

**MoonSMT** 是面向 **2026 MoonBit 黑客松** 打造的纯 MoonBit、零外部 C/C++ FFI 依赖的多理论 **CDCL(T) SMT-LIB 2.6 求解器、最优化引擎（OMT）与有界程序验证器**，原生无缝支持 **WasmGC（仅 ~274 KB）**、**Native** 与 **JavaScript ESM** 三端运行。

---

## 项目背景与核心价值

MoonBit 1.0 以「AI 时代的安全可靠编程语言」为核心愿景，并推出内置形式化验证（`moon prove`）。然而，现有形式化验证与 AI 代码护栏高度依赖外部 C++/OCaml 求解器（如 Z3 / CVC5，编译到 WebAssembly 往往超过 30 MB），难以轻量嵌入浏览器、Cloud IDE、边缘计算节点或 AI Agent 沙盒。

**MoonSMT** 从零用纯 MoonBit 补齐了这一关键国产基础软件空白：
- **100% 纯 MoonBit、零 FFI**：18 个清晰分层的无环包，全量通过 `moon check --deny-warn`（零警告）与三端测试。
- **极致轻量 WasmGC 体积**：Release WasmGC 产物仅 **274 KB**（相比传统 Emscripten C++ SMT 求解器小 100 倍以上）。
- **独立可信模型校验器（Soundness Guarantee）**：每个 `sat` 结果均由完全解耦的独立求值器（`src/validator`）对原始未化简断言逐条校验，杜绝假阳性。
- **开箱即用的真实工程落地**：完整 SMT-LIB 2.6 脚本引擎、标准 DIMACS `.cnf` 求解器、类型安全 MoonBit 嵌入式 DSL、支持 32 位定长整数溢出检测的**有界程序合约验证器**（自动捕获经典的二分查找 `(lo + hi) / 2` 溢出漏洞并给出精确反例），以及零依赖交互式浏览器 Playground。

---

## 核心功能与支持理论

| 模块 / 理论逻辑 | 所在包 | 核心算法与工程特性 |
| :--- | :--- | :--- |
| **精确任意精度算术** | `src/arith` | 基于 `BigInt` 的归一化 `Rational`、处理严格不等式的无穷小 `DeltaRational (r + k·ε)`、稀疏 `LinearExpr`、精确有理区间 `Interval` |
| **多排序 AST 与化简** | `src/ast` | 哈希共享 `TermArena` DAG、多理论常量折叠与代数化简、`Model` 与 `FuncInterp` |
| **SMT-LIB 2.6 前端** | `src/smtlib`, `src/session` | 带行列定位的词法/S-Expr 语法分析、Sort 类型检查、`let`/`define-fun`、`:named` 命名断言、`push`/`pop` 增量栈、往返保真打印器 |
| **工业级 CDCL SAT** | `src/sat`, `src/clausify` | 2-Watched Literals (2WL)、VSIDS 二叉堆、1-UIP 冲突分析与递归子句最小化、LBD Glue 统计、Phase Saving、Luby 重启、Assumption UNSAT Core、标准 DIMACS `.cnf` 解析与求解 |
| **未解释函数 (`QF_UF`)** | `src/euf` | 带证明森林的 Nieuwenhuis–Oliveras 同余闭包，支持最小冲突解释与有限函数表模型提取 |
| **线性实数算术 (`QF_LRA`)** | `src/lra` | Dutertre–de Moura 通用对偶单纯形法（Dual Simplex）、精确有理数、`DeltaRational` 严格不等式、Bland 防循环规则 |
| **线性整数算术 (`QF_LIA`/`LIRA`)** | `src/lia` | 整数边界收紧、GCD 整除性剪枝、Gomory 分数割平面、分数变量分支定界（Branch-and-Bound） |
| **定长位向量 (`QF_BV`)** | `src/bv` | 任意位宽位爆破：完整加减乘、符合 SMT-LIB 2.6 除零语义的恢复余数除法/取余（无符号与补码有符号）、对数桶形移位器、`concat`/`extract`/`zero_extend`/`sign_extend` |
| **可扩展数组 (`QF_AX`/`ALIA`)** | `src/arrays` | 懒实例化 McCarthy 读写公理（ROW-Same / ROW-Diff）+ 外延性 Skolem 见证 + 有限映射数组模型合成 |
| **Nelson–Oppen 理论组合** | `src/combine` | CDCL(T) + Delayed Theory Combination（共享界面项等式传播与排列分裂，支持 `QF_UFLIA`、`QF_UFLRA`、`QF_AUFLIA`、`QF_AUFBV`） |
| **最优化求解 (`OMT`)** | `src/omt` | 支持 `Int`、`BitVec`、`Real` 目标的 `maximize`/`minimize` 与词典序多目标最优化 |
| **独立模型校验器** | `src/validator` | 独立参考语义求值器，全理论校验求解模型正确性 |
| **有界程序合约验证器** | `src/verify` | 解析带 `requires`/`ensures`/`assert` 合约与 `if/else`、提前 `return`、有界 `while` 循环的函数（支持 `int`/`i32`/`u32`/`i8`/`u8`/`bool`），自动数学证明或给出精确反例 |
| **嵌入式 DSL / CLI / Web** | `src/dsl`, `src/bench`, `src/wasm_bridge`, `src/cmd/main`, `web/` | 流式 MoonBit API、N 皇后、9×9 数独、图着色、车间调度 OMT 优化、纯浏览器零安装交互演示台 |

---

## 快速开始

### 1. 全量类型检查与三端测试（WasmGC / Native / JS）

```bash
moon check --deny-warn
moon test --target wasm-gc
moon test --target native
moon test --target js
```

### 2. 运行多后端 CLI 综合演示

```bash
moon run src/cmd/main --target native
# 也可直接运行 WasmGC 或 JS 目标：
moon run src/cmd/main --target wasm-gc
moon run src/cmd/main --target js
```

### 3. 构建并启动零安装浏览器交互式 Playground

```bash
./scripts/build_web.sh
python3 -m http.server 8080 -d web
# 浏览器访问 http://localhost:8080 即可体验：
# - SMT-LIB 2.6 交互式控制台（内置 6 个典型多理论案例）
# - 有界程序合约验证器（现场复现 32 位二分查找中点溢出漏洞与安全版本证明）
# - N 皇后与 9×9 数独可视化求解
```

---

## 示例脚本与库调用

仓库内置可直接运行的示例文件位于 [`examples/`](examples/)：
- [`examples/midpoint_overflow.smt2`](examples/midpoint_overflow.smt2)：32 位二分查找 `(lo + hi) / 2` 溢出漏洞检测（`QF_BV`）
- [`examples/knapsack_omt.smt2`](examples/knapsack_omt.smt2)：混合整数资源分配收益最大化（`QF_LIA + OMT`）
- [`examples/nelson_oppen_auflia.smt2`](examples/nelson_oppen_auflia.smt2)：数组 + 未解释函数 + 整数算术联合求解（`QF_AUFLIA`）

---

## 工程规模与体积指标

| 指标 | 实测数据 |
| :--- | :--- |
| **纯 MoonBit 源码规模** | 13,500+ 行（18 个分层包，`--deny-warn` 零警告） |
| **WasmGC Release 二进制体积** | **274 KB**（`src/cmd/main/main.wasm`） |
| **JS ESM Release 产物体积** | **1.2 MB**（`web/moonsmt_bundle.js`，零外部依赖） |
| **三端测试一致性** | `wasm-gc` / `native` / `js` 全量测试 100% 通过 |
| **差分化与自校验验证** | 含 `QF_LIA` 暴力穷举对拍 Oracle、`QF_BV` 恒等式证明、DIMACS 往返测试与默认开启的独立 `ModelValidator` |

---

## 开源合规与算法致谢

MoonSMT 为面向 **2026 MoonBit 黑客松** 从零编写的原创纯 MoonBit 实现，采用 **Apache-2.0** 开源许可证（详见 [LICENSE](LICENSE)）。核心算法参考以下经典公开学术文献与国际标准：
- CDCL SAT：MiniSat (Eén & Sörensson)、Glucose LBD (Audemard & Simon)、Luby 重启序列
- 同余闭包：Nieuwenhuis & Oliveras (RTA 2005)
- 对偶单纯形法：Dutertre & de Moura (CAV 2006)
- 理论组合：Nelson & Oppen (1979)、Delayed Theory Combination (CADE 2005)
- 国际标准：SMT-LIB 2.6 Standard (Barrett, Fontaine, Tinelli)
