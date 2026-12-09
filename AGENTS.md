# Erdős–Kac 形式化项目

以 [EK_Lean_Blueprint.md](EK_Lean_Blueprint.md) 的节点编号跟踪工作。数学资料为 Chen、Liu、Huang 的课程 Note 第 1–5 节，以及 Granville–Soundararajan 的 Theorem 1 和 Proposition 2。项目范围是经典定理，包括自然数端点 E02 和实数端点 E03。第一里程碑为任意固定阶的矩收敛 T06。

## 数学约定

- 使用正整数样本 `Finset.Icc 1 N`。自然数版除以实数 `N`，实数版对样本端点取下整并除以实数 `x`。实数版中的中心和尺度都使用 `x`。
- 沿中心化整除指示、子集展开控制整除误差、单次出现消失、位置配对、去截断、从矩到分布的顺序推进。固定正整数 `k` 时采用 `N^(1/(2k))`。零阶由样本总质量处理。
- A03 采用 Blueprint §4 的修正。平方自由 `R` 有 `s` 个素因子时，`∑ d ∣ R, τ(R/d) = 3^s`。对子集展开才可直接得到目标误差 `2^s`。B06 是独立的 Note 辅助引理。
- 复用 Mathlib 时先在固定 checkout 搜索，再用 `#check` 或小型 `example` 验证类型和假设。可接受的公理为 `propext`、`Classical.choice`、`Quot.sound`。最终定理必须具有无条件证明。
- 本轮将待证接口写作 `def ... : Prop`。节点完成后用有证明的 `theorem` 交付，并在文档中更新状态与依赖。禁止用公理声明或 `sorry` 充当已完成节点。

## 工程与交接

- 以 `lean-toolchain`、`lakefile.toml` 和 `lake-manifest.json` 为版本依据。Windows 原生命令在仓库根目录运行。
- 更改后运行 `lake build`，依赖核查运行 `lake env lean Checks/LibraryAudit.lean`，目标和公理核查运行 `lake env lean Checks/Project.lean`。
- 每个实质性节点保留 Blueprint ID、公式与来源。更新 [PROGRESS.md](PROGRESS.md) 的状态、文件和验证结果，记录新确认的接口及具体缺口于 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md)。
- 由于 Mathlib 使用模块导入，核查脚本能访问的接口应在真正使用的项目模块中显式导入。将版本文件和源码一起纳入阶段性提交，依赖目录与日志留在 `.lake/`。
