# Mathlib 依赖审计

2026-12-09，Mathlib `v4.33.1`（`0df444a360eaa60ab8c11dca51a86af692955474`），Lean `v4.33.1`。证据来自本项目 `.lake/packages/mathlib/Mathlib` 的固定 checkout、对应的预编译对象和实际运行的 [Checks/LibraryAudit.lean](Checks/LibraryAudit.lean)。下表列出的具体 Mathlib 标识符均由该文件核验。审计脚本使用聚合导入 `Mathlib`。

## 素数倒数和与 Mertens

| 节点 | 已核验接口 | 待证明的连接 |
| --- | --- | --- |
| P01 | `Nat.Primes.summable_rpow`（`NumberTheory/SumPrimeReciprocals`）。实际构造了素数子类型上指数为 −2 的可和性证明。 | 将素数子类型上的可和性转成自然数 finset 上的统一上界。 |
| P02 Euler 乘积 | `riemannZeta_eulerProduct_hasProd`（`NumberTheory/EulerProduct/DirichletLSeries`）。适用于复数 `s` 且 `1 < s.re`。 | 限制到实轴的右半支，取正实因子的对数，用平方倒数级数控制高次项。 |
| P02 极点 | `isBigO_riemannZeta_sub_one_div`（`NumberTheory/Harmonic/ZetaAsymp`）。提供 `ζ(s) - 1/(s-1) = O(1)`。 | 取 `s = 1 + 1/log z`，用正性与对数界导出平滑素数倒数和的估计。 |
| P02 去平滑 | `Chebyshev.eventually_primeCounting_le`（`NumberTheory/Chebyshev`）、`sum_mul_eq_sub_sub_integral_mul`（`NumberTheory/AbelSummation`）。 | 经 Abel 求和控制 `∑_{p≤z} log(p)/p`。再由 Chebyshev 上界、无穷端点消失和积分换元控制 `∑_{p>z} p^(−s)`。 |
| P03 | P01 和 P02 给出所需输入。 | 展开 `V = H - ∑ p⁻²`，合并有界余项并证明 `V → ∞`。 |

固定 checkout 中按 `Mertens`、`Meissel` 和素数倒数加 `log (log …)` 等模式检索，并检查素数倒数、Chebyshev、Abel 求和与 Euler 乘积文件。未找到直接提供 `∑_{p≤z} 1/p = log log z + O(1)` 的定理。`Nat.Primes.not_summable_one_div` 只提供发散。P02 所需的有界误差仍是本项目的待证目标，采用 Blueprint 指定的 Euler 乘积路线。所需素数计数输入为 Chebyshev 上界。

## 有限算术、配对与截断

| 节点 | 已核验接口 | 项目工作 |
| --- | --- | --- |
| B01–B04 | `Nat.card_Icc`、`ArithmeticFunction.cardDistinctFactors_apply`、`Nat.mem_primeFactors`、`Nat.mem_primesLE`、`Nat.card_multiples'`、`Nat.floor_div_eq_div`、`Nat.floor_le`、`Nat.lt_floor_add_one` | B04 将 Nat 商识别为实数商的下整并控制误差。 |
| B05–B07 | `Finset.prod_primes_dvd`、`ArithmeticFunction.coe_moebius_mul_coe_zeta`、`ArithmeticFunction.abs_moebius_le_one`、`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`、`Nat.sum_totient`、`Finset.card_filter_add_card_filter_not` | B05 复用乘积整除定理。B06 依照 Note 用 Möbius 反演导出互素计数和主项。B07 将素因子按实数截断分为两个互补集合。 |
| L01–L05 | `Finset.prod_eq_zero`、实数代数及幂 | 已证中心化指标的绝对值界、局部一阶矩、二阶矩和单次消失。L04 仍需把高次幂控制在二次幂之下。 |
| A01–A04 | `Fintype.sum_pow`、`Finset.prod_fiberwise_of_maps_to'`、`Finset.prod_add`、`Fintype.card_piFinset_const` | 已证明有序元组展开和重数重组。A03 需证明子集系数界、乘积整除指标恒等式和主项展开。A04 再求和。 |
| C01–C02 | `Finpartition.ofSetoid`、`Finpartition.mem_part_ofSetoid_iff_rel`、`Finpartition.sum_card_parts` | 已定义按标号纤维的分拆。仍需证明块数等于不同标号数，并处理等号情形。 |
| C03–C06 | `Fintype.card_embedding_eq`、`Finset.sum_pow_eq_sum_piAntidiag` | 已核对有限映射和计数工具。按 partition、pairings、perfect matching、involution、double factorial 检索，未找到所需的无序完全配对计数。需证明递推双射、加权分解、重复标号的并集界，以及固定阶的非配对界。 |
| M01–M04 | 使用 C04–C06、L05、A04 的项目接口 | 需要具体误差估计。常数依赖于固定阶，有限集合与样本大小可变。 |
| T01–T06 | `Nat.primesLE_card_eq_primeCounting`、`Nat.prod_primeFactors_dvd`、`Real.log_rpow`、`Finset.sum_mul_sq_le_sq_mul_sq`、`add_pow` | 还需把素数集合上下界接到截断，完成整除乘积、实幂、绝对矩比较、二项式误差及归一化极限。 |

## 高斯矩、矩方法与分布

| 节点 | 已核验接口 | 项目工作 |
| --- | --- | --- |
| G01 高斯矩 | `gaussianReal`、`memLp_id_gaussianReal`、`gaussianReal_map_neg`、`mgf_id_gaussianReal`、`integrableExpSet_id_gaussianReal`（`Probability/Distributions/Gaussian/Real`）。另有 `iteratedDeriv_mgf_zero`（`Probability/Moments/MGFAnalytic`）。 | 可积性有现成输入。检查高斯和矩目录、Gaussian/Hermite 积分文件与标识符后，未找到任意阶的完整奇偶矩公式。按 Blueprint 证明积分分部递推，或从已证的矩母函数提取系数并核对两者。 |
| G02 经验律 | `PMF.uniformOfFinset`、`PMF.toMeasure_uniformOfFinset_apply`、`PMF.integral_eq_tsum` | 已定义正整数样本均匀律推前的概率测度。仍需把积分和事件测度分别改写成有限平均。 |
| G03 矩到特征函数 | `taylor_integral_remainder`、`Complex.norm_exp_ofReal_mul_I`、`taylorWithinEval_charFun_zero`、`FloorSemiring.tendsto_pow_div_factorial_atTop`、`charFun_gaussianReal` | 检索 Fréchet–Shohat、method of moments、moment determinacy、Carleman，以及概率矩与特征函数文件，未找到直接适用的矩收敛定理。通用 Taylor 积分余项已存在。还需沿实参数路径用复指数模为一得到 `|tx|^(2m)/(2m)!`，再在两种测度下积分并取极限。 |
| G03 / E01 Lévy | `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`（`MeasureTheory/Measure/LevyConvergence`） | 核查脚本实际调用了 `tendsto_of_tendsto_charFun`，验证了实数概率测度序列的类型。仍需由全部矩收敛推出特征函数逐点收敛。 |
| E02 CDF | `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`、`nullSingletonClass_gaussianReal`、`cdf_eq_real`、`gaussianReal_apply_eq_integral` | 已运行标准高斯在 `Iic t` 边界上测度为零的证明。需结合经验事件的测度恒等式，并转为实数极限。 |
| E03 实数端点 | `tendsto_nat_floor_atTop`、`tendsto_nat_floor_div_atTop` | 直接编译了实数下整与原数之商趋于 1 的特化。还需完成中心化和尺度变换、CDF 连续性与阈值夹逼。 |

缺失结论均以这次检索和固定提交为范围。正式后续引用以 Lean 类型与实际导入为准。
