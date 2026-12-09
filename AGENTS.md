# Erdős–Kac 形式化项目

以 [EK_Lean_Blueprint.md](EK_Lean_Blueprint.md) 的节点编号跟踪工作。数学资料为 Chen、Liu、Huang 的课程 Note 第 1–5 节，以及 Granville–Soundararajan 的 Theorem 1 和 Proposition 2。项目范围是经典定理，包括自然数端点 E02 和实数端点 E03。第一里程碑为任意固定阶的矩收敛 T06。

## 数学约定

- 使用正整数样本 `Finset.Icc 1 N`。自然数版除以实数 `N`，实数版对样本端点取下整并除以实数 `x`。实数版中的中心和尺度都使用 `x`。
- 沿中心化整除指示、子集展开控制整除误差、单次出现消失、位置配对、去截断、从矩到分布的顺序推进。固定正整数 `k` 时采用 `N^(1/(2k))`。零阶由样本总质量处理。
- A03 采用 Blueprint §4 的修正。平方自由 `R` 有 `s` 个素因子时，`∑ d ∣ R, τ(R/d) = 3^s`。对子集展开才可直接得到目标误差 `2^s`。B06 是独立的 Note 辅助引理。
- 可接受的公理为 `propext`、`Classical.choice`、`Quot.sound`。最终定理必须具有无条件证明，沿 Note 和 Granville–Soundararajan 的矩方法独立完成。禁止直接调用既有 Erdős–Kac 定理或移植完整的 Erdős–Kac 证明。
- 待证接口可写作 `def ... : Prop`。节点完成后用有证明的 `theorem` 交付，并在文档中更新状态与依赖。禁止用公理声明或 `sorry` 充当已完成节点。

## 优先复用已有证明（Library-first）

形式化每个 Blueprint 节点之前，按以下顺序调查并在 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md) 记录命中、适用性和未覆盖处。

1. 在当前固定版本的本地 Mathlib 源码中检查目标、等价表述和可推出目标的更强结论。
2. 用 Loogle、LeanSearch 等检索工具按类型、关键词和常用改写搜索。把命中结果拿回实际 checkout 核对。服务不可用时记录尝试和限制。
3. 搜索公开 Lean 数学形式化仓库，优先调查 PrimeNumberTheoremAnd 等相关项目，定位可复现的上游提交与文件。
4. 找到适用证明时，优先直接引用、最小化移植或补接口转换。记录使用的证明片段、上游路径及提交、许可证与归属、版本兼容性以及必要调整，并实际编译及运行 `#print axioms`。从零证明前先记录候选为何无法复用。

未经必要性评估，不升级已固定的 Lean 或 Mathlib。复用仅限本项目所需的数学依赖，外部声明中的前提、表示转换和公理依赖必须在项目中逐项核对。

## 工程与交接

- 以 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 为版本依据。Windows 原生命令在仓库根目录运行。
- 更改后运行 `lake build`，依赖核查运行 `lake env lean Checks/LibraryAudit.lean`，目标和公理核查运行 `lake env lean Checks/Project.lean`。
- 每个实质性节点保留 Blueprint ID、公式与来源。更新 [PROGRESS.md](PROGRESS.md) 的状态、文件和验证结果，记录新确认的接口及具体缺口于 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md)。
- 由于 Mathlib 使用模块导入，核查脚本能访问的接口应在真正使用的项目模块中显式导入。将版本文件和源码一起纳入阶段性提交，依赖目录与日志留在 `.lake/`。
