# MoonSMT — 项目申报书（一页项目说明）

> **项目名称**：MoonSMT — 纯 MoonBit 多后端工业级 SMT-LIB 2.6 求解器与有界程序验证引擎  
> **仓库地址**：`https://github.com/snozzz/moonsmt`  
> **主要语言**：100% Pure MoonBit（零外部 C/C++ FFI 依赖，原生支持 Native / WasmGC / JS 三端运行）  
> **开源协议**：Apache-2.0  
> **参赛方向**：基础软件 / 开发者工具 / 数据处理与形式化验证 / AI 编程基础设施  

---

## 1. 背景与真实需求

2026 年，MoonBit 1.0 以「面向 AI 时代的安全可靠编程语言」为核心愿景，并推出内置形式化验证能力（`moon prove`）。然而，当前形式化验证、合约检查、程序分析与 AI 生成代码自动护栏（Guardrail）严重依赖外部 C++ 求解器（如 Z3 / CVC5），体积庞大（WASM 编译产物常超过 30MB+）、部署复杂，无法轻量嵌入浏览器、Cloud IDE、Edge Worker 或 AI Agent 沙盒环境。

与此同时，MoonBit 开源生态虽然已经涌现出命题逻辑 SAT 求解器、SQL/向量引擎等组件，但**尚无完整的纯 MoonBit CDCL(T) 多理论 SMT-LIB 2.6 求解器与程序验证引擎**。

**MoonSMT** 旨在填补这一核心基础软件空白：完全使用纯 MoonBit 从零实现支持多理论组合、增量求解、最优化（OMT）与独立模型验证的工业级 SMT 求解器，并内置面向合约的**有界程序验证器（Bounded Program Verifier）**与浏览器零安装交互式 Playground。

## 2. 核心架构与技术特性

MoonSMT 采用高度模块化、分层解耦的纯 MoonBit 工程架构（19 个核心包，零外部 FFI）：

1. **精确任意精度算术层 (`arith`)**：基于 `BigInt` 实现无溢出有理数（`Rational`）与无穷小偏移有理数（`DeltaRational = r + k·ε`），严格精确处理实数/整数约束与严格不等式 `<`。
2. **哈希共享 AST 与化简引擎 (`ast`, `clausify`)**：DAG 化简、常量折叠、代数重写、ITE 提升、极性优化 Tseitin CNF 编码与双向理论原子映射表。
3. **完整 SMT-LIB 2.6 前端与会话引擎 (`smtlib`, `session`)**：支持标准 S-Expression 词法/语法解析、Sort 类型检查、`let` / `define-fun` / `declare-*`、`push`/`pop` 增量上下文栈、`check-sat-assuming`、`get-model`、`get-value`、`get-unsat-core` 与 `maximize`/`minimize`。
4. **工业级 CDCL SAT 内核 (`sat`)**：2-Watched Literals (2WL)、VSIDS 启发式与衰减、1-UIP 冲突学习与递归子句最小化、Phase Saving、Luby 重启、增量 assumption 求解与 UNSAT Core 提取。
5. **五大核心理论求解器与 Nelson-Oppen 组合 (`euf`, `lra`, `lia`, `bv`, `arrays`, `combine`)**：
   - **EUF**：带证明解释树的 Nieuwenhuis-Oliveras 同余闭包（Congruence Closure），支持可回溯合并栈与最小冲突解释；
   - **LRA**：Dutertre-de Moura 对偶单纯形法（Dual Simplex），支持 Bland 防循环规则、理论传播与严格不等式；
   - **LIA**：基于对偶单纯形的整数分支定界（Branch-and-Bound）+ GCD 整除性剪枝 + Gomory 分数割平面；
   - **QF_BV**：任意位宽定长位向量（Bit-Vector）位爆破（Bit-Blasting）引擎，完整支持加减乘除取余、位运算、移位、拼接/截断/符号扩展及有符号/无符号比较；
   - **QF_AX / QF_ALIA**：可扩展数组理论（McCarthy 读写公理懒实例化 + 外延性反例见证）；
   - **理论组合**：基于 Delayed Theory Combination (DTC) 的 Nelson-Oppen 多理论联合求解。
6. **最优化求解（OMT, `omt`）**：在 SMT 约束之上支持目标函数最小化/最大化（线性规划、整数规划、资源调度、最小反例搜索）。
7. **独立可信模型校验器（`validator`）**：对每一个 `sat` 结果使用完全独立的原始 AST 求值器进行全理论校验，确保求解结果零假阳性（Soundness Guarantee）。
8. **真实落地应用与开发者体验（`dsl`, `verify`, `wasm_bridge`, `cmd/main`, `web/`）**：
   - **类型安全 MoonBit 嵌入式 DSL**：支持其他 MoonBit 项目直接 `moon add` 集成约束求解；
   - **有界程序验证器（Bounded Program Verifier）**：支持带 `requires`/`ensures`/`assert` 合约与有界循环的命令式代码，自动通过最弱前置条件（WP）生成验证条件（VC）并由 MoonSMT 数学证明或输出精确反例（例如自动捕获经典的 32 位二分查找 `(lo + hi) / 2` 整数溢出漏洞！）；
   - **三端运行与浏览器 Playground**：同步通过 Native / WasmGC / JS 测试，提供零安装网页交互演示台（SMT-LIB 控制台、程序合约验证器、数独/N皇后/调度优化与位向量漏洞检测）。

## 3. 工程质量、验证体系与演进路线

- **严格验证**：每个模块配套单元测试、性质测试（如 `sat(φ) ⇔ unsat(¬φ)`、模型自校验、定长位向量与原生整数语义对拍、小区间 LIA 穷举对拍）及经典 SMT-LIB 基准套件。
- **持续公开开发**：全部工程过程在公开 GitHub 仓库通过细粒度 Conventional Commits 持续推进，配备 GitHub Actions 三端 CI、完整中英文文档与架构说明，为 MoonBit 形式化验证与 AI 代码护栏生态提供长期可维护的开源底座。
