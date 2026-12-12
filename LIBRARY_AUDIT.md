# Mathlib 依赖审计

2026-12-09，Mathlib `v4.33.1`（`0df444a360eaa60ab8c11dca51a86af692955474`），Lean `v4.33.1`。证据来自本项目 `.lake/packages/mathlib/Mathlib` 的固定 checkout、对应的预编译对象和实际运行的 [Checks/LibraryAudit.lean](Checks/LibraryAudit.lean)。下表列出的具体 Mathlib 标识符均由该文件核验。审计脚本使用聚合导入 `Mathlib`。

## 素数倒数和与 Mertens

| 节点 | 已核验接口 | 所需连接 |
| --- | --- | --- |
| P01 | `Nat.Primes.summable_rpow`（`NumberTheory/SumPrimeReciprocals`），以及更直接适用本项目索引的 `Real.summable_nat_pow_inv`（`Analysis/PSeries`）。 | 以全体自然数平方倒数和为上界，保留项目自然数 finset 索引。 |
| P02 Euler 乘积 | `riemannZeta_eulerProduct_hasProd`（`NumberTheory/EulerProduct/DirichletLSeries`）。适用于复数 `s` 且 `1 < s.re`。 | 限制到实轴的右半支，取正实因子的对数，用平方倒数级数控制高次项。 |
| P02 极点 | `isBigO_riemannZeta_sub_one_div`（`NumberTheory/Harmonic/ZetaAsymp`）。提供 `ζ(s) - 1/(s-1) = O(1)`。 | 取 `s = 1 + 1/log z`，用正性与对数界导出平滑素数倒数和的估计。 |
| P02 去平滑 | `Chebyshev.eventually_primeCounting_le`（`NumberTheory/Chebyshev`）、`sum_mul_eq_sub_sub_integral_mul`（`NumberTheory/AbelSummation`）。 | 经 Abel 求和控制 `∑_{p≤z} log(p)/p`。再由 Chebyshev 上界、无穷端点消失和积分换元控制 `∑_{p>z} p^(−s)`。 |
| P03 | P01 和 P02 给出所需输入。 | 展开 `V = H - ∑ p⁻²`，合并有界余项并证明 `V → ∞`。 |

固定 checkout 中按 `Mertens`、`Meissel` 和素数倒数加 `log (log …)` 等模式检索，并检查素数倒数、Chebyshev、Abel 求和与 Euler 乘积文件。未找到直接提供 `∑_{p≤z} 1/p = log log z + O(1)` 的定理。`Nat.Primes.not_summable_one_div` 给出发散。上表 P02 的前三项记录的是 Note 的 Euler 乘积候选路线。阶段 2 的复用选择见下文。

### 阶段 2 的 Library-first 调查

2026-12-09，按本地 Mathlib、定理搜索工具和公开仓库依次调查。

1. 固定 Mathlib 已有 `Real.summable_nat_pow_inv`、`Nat.Primes.summable_rpow` 和 `Chebyshev.theta_le_log4_mul_x`。P01 复用对全体自然数的平方倒数和收敛，再用非负项有限子和的上界。P03 将方差和写成素数倒数和减平方倒数和，复用 P01、P02 和 `Real.tendsto_log_atTop`。未发现这两个项目接口的一步替换。
2. Loogle 查询 `Real.log, Nat.primesLE` 返回四个 Chebyshev 或最小公倍数的相关结果，另核查 `Real.summable_nat_pow_inv` 和 `Nat.Primes.summable_rpow` 的精确名称。LeanSearch 用 “Mertens second theorem sum of reciprocal primes up to x equals log log x plus O(1)” 查询，返回素数倒数级数发散、Chebyshev 的素数计数公式及 ζ 的 Euler 乘积等相关接口。核查范围内未命中 P02 本身。[Loogle](https://loogle.lean-lang.org/?q=Real.log%2C%20Nat.primesLE) · [LeanSearch](https://leansearch.net/)
3. 从 GitHub API 按提交获取下列源码和许可证，并核对源码的 Git blob 与 SHA-256。范围限于 Mertens 所需的引理。

#### PrimeNumberTheoremAnd

- 检查提交 `471f10c8164d59ed782680c5cd5d884e632e43c9`。文件 `PrimeNumberTheoremAnd/IEANTN/Mertens.lean` 的 Git blob 为 `7b6cb5d959ffe1ca46f2d39443264de700351ed6`，SHA-256 为 `6ecd058533579dfacbd99615c1a93cd5631b0ef72cd17396a32e0dae121a1b5f`。仓库许可证为 Apache-2.0。[源码](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd/IEANTN/Mertens.lean#L2023) · [许可证](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/LICENSE)
- `Mertens.sum_prime_div_eq` 展开定义的误差项 `E₂p`。`E₂p.abs_le` 在 `x ≥ 2` 时给出对数分母界。`sum_prime_div_eq_log_log` 给出统一常数，`sum_prime_div_eq_log_log'` 给出 `atTop` 上的 `IsBigO`。其有限集合 `(Ioc 0 ⌊x⌋₊).filter Nat.Prime` 与项目自然数素数集合的表示等价，所需 P02 是记号转换后的结论。
- 上游要求 Lean `v4.36.0`、Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在当前项目试编原文件，首先报 `unknown module prefix 'Architect'`。源码还导入上游 Euler–Maclaurin 模块。本阶段保留该结果作为来源对照。

#### Runming He 的 Mertens 辅助证明

- 检查提交 `60a2004452b6610ea69302b31bf66bd8365ff60e` 的 `ErdosKac/Proof.lean`，Git blob `8172a4dc72c003e509bbbef0c5b6d5e8bbd3bb53`，SHA-256 `a28473a90584a57d8465841ba32281f08d46fd75c332c3e37b73e244df7daca3`。上游为 Lean `v4.35.0-rc2`、Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`，许可证为 Apache-2.0。[源码](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L35) · [许可证](LICENSES/Apache-2.0-Runming-He.txt)
- 依赖链为阶乘质因数分解与 Legendre 界 → 素数加权和 `∑ log(p)/p = log n + O(1)` → Abel 求和得到 `ms_reciprocal_nat` → 实数下整转换得到 `mertens_second`。最后一个定理在 `x ≥ 2` 给出 `|(∑_{p≤⌊x⌋₊} 1/p) − log(log x)| ≤ C`。这是 P02 所需的有界余项。
- 复用内容放在 [ErdosKac/Mertens.lean](ErdosKac/Mertens.lean)。保留 `mertens_second` 所需的 Mertens 引理，将内部引理设为私有，移除无调用的 `ms_telescope_Ico`，并使用本地 `Chebyshev.theta_le_log4_mul_x` 替代 `ms_theta_le`。用实际所需的 Mathlib 模块代替上游聚合导入，修订已弃用的引理名与 tactic。本项目通过 `Nat.primesLE` 的定义与原筛选集合对齐，再把统一常数转为 `atTop` 的 `IsBigO`。
- 在固定工具链上完整编译并验证了这一步蕴含。`#print axioms` 对 `ErdosKac.Mertens.mertens_second` 和 P02 的输出均为 `[propext, Classical.choice, Quot.sound]`，覆盖其传递依赖。P02 与上游为记号转换后的同一弱估计。最终运行结果见 [PROGRESS.md](PROGRESS.md)。

## 有限算术、配对与截断

### 阶段 3 的 Library-first 调查

2026-12-09，使用固定 Mathlib checkout 核对 L01–L05、A01–A04。L01–L03、L05、A01–A02 已有项目证明。L04 可用 `abs_add_le`、`abs_pow`、`pow_le_pow_of_le_one` 和 `local_moment_two`。A03 可用 `Finset.prod_add` 在素数支撑集的幂集上展开，并用 `Finset.card_powerset` 计数。A04 可用 `Finset.card_image_le` 和 `Fintype.card_fun`。在有限积、Bernoulli 分布及筛法模块中未发现与 A03 同型的逐元组误差界。

Loogle 查询 `Finset.powerset, Finset.prod, HAdd.hAdd`、`Finset.image, Finset.card` 与 `abs, HPow.hPow`。LeanSearch 分别检索有限积的子集展开、单位区间内幂的界和有限函数的数目。命中结果包括 `Finset.prod_add`、`Finset.card_image_le`、`pow_le_pow_of_le_one` 和 `Fintype.card_fun`，并在固定 checkout 核验。[Loogle](https://loogle.lean-lang.org/) · [LeanSearch](https://leansearch.net/)

公开仓库调查核对了 Runming He 在 `60a2004452b6610ea69302b31bf66bd8365ff60e` 的 `ek_moment_compare`。该证明在长度为 `k` 的位置集合上展开，并把概率模型表示为对素数子集的加权和。它给出整体比较，Blueprint 的 A03 要求先按素数重数分组并给出 `2 ^ (support u).card` 的逐元组界。PrimeNumberTheoremAnd 和相关 Selberg 筛搜索命中的是筛权与余项估计。阶段 3 采用固定 Mathlib 的通用引理与项目已证接口，按 Blueprint 完成支撑集上的估计。[Runming He 的比较定理](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L957) · [Selberg 筛接口](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/SelbergSieve.html)

| 节点 | 已核验接口 | 项目工作 |
| --- | --- | --- |
| B01–B04 | `Nat.card_Icc`、`ArithmeticFunction.cardDistinctFactors_apply`、`Nat.mem_primeFactors`、`Nat.mem_primesLE`、`Nat.card_multiples'`、`Nat.floor_div_eq_div`、`Nat.floor_le`、`Nat.lt_floor_add_one` | B04 将 Nat 商识别为实数商的下整并控制误差。 |
| B05–B07 | `Finset.prod_primes_dvd`、`ArithmeticFunction.coe_moebius_mul_coe_zeta`、`ArithmeticFunction.abs_moebius_le_one`、`ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`、`Nat.sum_totient`、`Finset.card_filter_add_card_filter_not` | B05 复用乘积整除定理。B06 依照 Note 用 Möbius 反演导出互素计数和主项。B07 将素因子按实数截断分为两个互补集合。 |
| L01–L05 | `Finset.prod_eq_zero`、`abs_add_le`、`abs_pow`、`pow_le_pow_of_le_one` | L04 将两个非负底数的高次幂控制在二次幂之下，并用 L03 识别方差。其余局部引理已复验。 |
| A01–A04 | `Fintype.sum_pow`、`Finset.prod_fiberwise_of_maps_to'`、`Finset.prod_add`、`Finset.abs_prod`、`Finset.prod_inv_distrib`、`Finset.card_powerset`、`Finset.card_image_le`、`Fintype.card_pi` | A03 证明子集系数界、乘积整除指标恒等式和主项展开。A04 用支撑集基数界统一逐元组误差，再对全部有序元组求和。 |
| C01–C02 | `Finpartition.ofSetoid`、`Finpartition.mem_part_ofSetoid_iff_rel`、`Finpartition.sum_card_parts` | 已定义按标号纤维的分拆。仍需证明块数等于不同标号数，并处理等号情形。 |
| C03–C06 | `Fintype.card_embedding_eq`、`Finset.sum_pow_eq_sum_piAntidiag` | 已核对有限映射和计数工具。按 partition、pairings、perfect matching、involution、double factorial 检索，未找到所需的无序完全配对计数。需证明递推双射、加权分解、重复标号的并集界，以及固定阶的非配对界。 |
| M01–M04 | 使用 C04–C06、L05、A04 的项目接口 | 需要具体误差估计。常数依赖于固定阶，有限集合与样本大小可变。 |
| T01–T06 | `Nat.primesLE_card_eq_primeCounting`、`Nat.prod_primeFactors_dvd`、`Real.log_rpow`、`Finset.sum_mul_sq_le_sq_mul_sq`、`add_pow` | 还需把素数集合上下界接到截断，完成整除乘积、实幂、绝对矩比较、二项式误差及归一化极限。 |

### 阶段 4 的 Library-first 调查

固定 Mathlib 的 `Finpartition.ofSetoid`、`equivSigmaParts`、`sum_card_parts` 已覆盖纤维分拆、块内枚举和块大小求和。有限排列、依赖和积的基数以及双阶乘公式均有现成接口。检查了 `SimpleGraph.Matching` 与 `Order.Partition.Equipartition`，适用接口分别涉及匹配的存在性或偶基数、分块大小与平均值。Loogle 的 `Function.Involutive, Fintype.card` 未命中，另检索 `Finpartition, Fintype.card` 与幂集基数，并通过 LeanSearch 查配对与纤维的表达。公开仓库检索了 PrimeNumberTheoremAnd 与 Erdős–Kac Lean 项目，范围内未发现直接可用的无序二元分拆计数。阶段 4 从固定 Mathlib 的分拆枚举和有限基数定理构造所需的计数等价。

| 节点 | 复用接口 | 项目中的连接 |
| --- | --- | --- |
| C01 | `Finpartition.mem_part_ofSetoid_iff_rel`、`part_surjOn`、`Equiv.ofBijective`、`Fintype.sum_sigma` | 带注入素数标号的分拆与元组双射，重数等于块基数，并保持对应的局部矩乘积。 |
| C02 | `Finpartition.sum_card_parts`、`Finset.sum_le_sum`、`Finset.sum_lt_sum` | 从块大小求和推出支撑集基数上界及等号条件。 |
| C03 | `Finpartition.equivSigmaParts`、`Equiv.sigmaCongr`、`Fintype.card_equiv`、`Fintype.card_sigma`、`Fintype.card_pi` | 对块和块内位置排序，证明有序数据与所有位置双射等价，然后消去排序选择数。 |
| C04 | C01、C03、L03、`Equiv.embeddingCongr`、`Finset.equivFinOfCardEq`、`Fintype.sum_equiv` | 用等价重标号，证明每个配对分拆的权重和都等于同一个互异标号和。 |
| C05 | `Finset.powersetCard`、`card_powersetCard`、`prod_sdiff`、`Fintype.prod_sum` 和 `Fintype.sum_prod_type` | 对一个无序位置对，将有共同标号的两个位置合并。对所有位置对求和给出碰撞并集上界。 |
| C06 | C01、C02、L04、L05、`Finset.abs_prod`、`Finset.sum_le_sum_of_subset_of_nonneg` | 在每个分拆上用非负权重放宽标号注入限制，并以位置分拆总数加一选取仅依赖阶数的常数。 |

Linux 构建复验确认，两个私有有限函数求和引理须让调用方提供定义域的 `DecidableEq`，使求和使用相同的函数空间实例。C06 用 `Finset.subset_univ` 直接证明过滤集合的包含关系。库接口、公理检查和构建均通过，详见 [PROGRESS.md](PROGRESS.md)。

### 阶段 5 的 Library-first 调查

在固定的 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` 中核对有限和、绝对值和幂次不等式。Loogle 的 `Finset.abs_sum_le_sum_abs` 与 `pow_le_pow_left₀` 查询返回相应接口。LeanSearch 的有限和三角不等式查询返回通用的 `IsAbsoluteValue.abv_sum`，项目采用实数绝对值的现成特化。相关接口已在本地工具链检查。 [Loogle](https://loogle.lean-lang.org/) · [LeanSearch](https://leansearch.net/)

核对了 PrimeNumberTheoremAnd 的公开仓库及 Runming He 的固定提交。`ek_model_moment_bound` 从素数子集模型的指数上界得到偶数阶矩上界。本阶段所需的配对系数与低阶误差通过已有 C04–C06 得到，算术平均的转换使用已证 A04。 [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) · [模型矩上界](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L1146)

| 节点 | 直接复用的通用接口 | 项目推导 |
| --- | --- | --- |
| M01–M02 | `Finset.sum_sub_distrib`、`Finset.abs_sum_le_sum_abs`、`abs_sub_le`、`mul_le_of_le_one_right`、`pow_le_pow_left₀` | 拆分配对与余项，放宽互异标号条件，并排除奇数阶的配对项。 |
| M03–M04 | `abs_sub_le`、`add_le_add`、`mul_div_assoc` | 用同一条误差传递引理将 A04 与奇偶模型矩上界合并。 |

### 阶段 6 的 Library-first 调查

对照固定 Mathlib 的实幂、素数计数、有限积与渐近模块。Loogle 命中 `tendsto_rpow_neg_atTop`、`Nat.prod_primeFactors_dvd` 和 `Asymptotics.IsBigO.sum`。LeanSearch 返回 `Asymptotics.IsBigO.pow` 等通用比较接口。公开项目的检索定位到 PrimeNumberTheoremAnd 的 Mertens 模块和 Runming He 项目的模型矩及特征函数比较。本阶段直接接入仓库已有的 P02、P03 和 M03、M04。 [Loogle](https://loogle.lean-lang.org/) · [LeanSearch](https://leansearch.net/) · [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) · [上游矩估计](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L1146)

| 节点 | 直接复用的接口 | 项目推导 |
| --- | --- | --- |
| T01–T03 | `Real.log_rpow`、`tendsto_rpow_atTop`、`tendsto_rpow_neg_atTop`、`Nat.primesLE_eq_filter_Icc_one`、`Nat.prod_primeFactors_dvd`、`Finset.prod_dvd_prod_of_subset`、`Finset.prod_lt_prod_of_nonempty` | 将实幂、计数上界和整除性应用于截断样本，得到对数主项与一致余项。 |
| T04–T05 | `Real.rpow_div_two_eq_sqrt`、`Asymptotics.IsBigO.pow`、`pow_le_one₀`、`pow_le_pow_right₀`、`abs_pow_sub_pow_le`、`add_pow_le` | 用归一化后的偶数阶矩界控制低阶绝对矩，再用幂差界和幂和界得到去截断估计。 |
| T06 | `asymptotics` 的 `isLittleO_of_tendsto'` 和 `IsLittleO.tendsto_div_nhds_zero`、`Real.rpow_sub`、`Filter.Tendsto.pow` | 将较低幂阶的误差化为负幂趋零，用方差比的极限识别偶数阶主项。 |

## 高斯矩、矩方法与分布

### 初步调查

| 节点 | 已核验接口 | 项目工作 |
| --- | --- | --- |
| G01 高斯矩 | `gaussianReal`、`memLp_id_gaussianReal`、`gaussianReal_map_neg`、`mgf_id_gaussianReal`、`integrableExpSet_id_gaussianReal`（`Probability/Distributions/Gaussian/Real`）。另有 `iteratedDeriv_mgf_zero`（`Probability/Moments/MGFAnalytic`）。 | 可积性有现成输入。检查高斯和矩目录、Gaussian/Hermite 积分文件与标识符后，未找到任意阶的完整奇偶矩公式。按 Blueprint 证明积分分部递推，或从已证的矩母函数提取系数并核对两者。 |
| G02 经验律 | `PMF.uniformOfFinset`、`PMF.toMeasure_uniformOfFinset_apply`、`PMF.integral_eq_tsum` | 已定义正整数样本均匀律推前的概率测度。仍需把积分和事件测度分别改写成有限平均。 |
| G03 矩到特征函数 | `taylor_integral_remainder`、`Complex.norm_exp_ofReal_mul_I`、`taylorWithinEval_charFun_zero`、`FloorSemiring.tendsto_pow_div_factorial_atTop`、`charFun_gaussianReal` | 检索 Fréchet–Shohat、method of moments、moment determinacy、Carleman，以及概率矩与特征函数文件，未找到直接适用的矩收敛定理。通用 Taylor 积分余项已存在。还需沿实参数路径用复指数模为一得到 `|tx|^(2m)/(2m)!`，再在两种测度下积分并取极限。 |
| G03 / E01 Lévy | `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`（`MeasureTheory/Measure/LevyConvergence`） | 核查脚本实际调用了 `tendsto_of_tendsto_charFun`，验证了实数概率测度序列的类型。仍需由全部矩收敛推出特征函数逐点收敛。 |
| E02 CDF | `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`、`nullSingletonClass_gaussianReal`、`cdf_eq_real`、`gaussianReal_apply_eq_integral` | 已运行标准高斯在 `Iic t` 边界上测度为零的证明。需结合经验事件的测度恒等式，并转为实数极限。 |
| E03 实数端点 | `tendsto_nat_floor_atTop`、`tendsto_nat_floor_div_atTop` | 直接编译了实数下整与原数之商趋于 1 的特化。还需完成中心化和尺度变换、CDF 连续性与阈值夹逼。 |

缺失结论均以这次检索和固定提交为范围。正式后续引用以 Lean 类型与实际导入为准。

### 阶段 7 的 Library-first 调查

Loogle 精确命中 `ProbabilityTheory.iteratedDeriv_mgf_zero`、`taylor_integral_remainder` 和 `MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`。LeanSearch 命中矩母函数微分接口 `iteratedDeriv_mgf_zero`、`iteratedDeriv_mgf` 和 `deriv_mgf`。已在固定 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` 中核对。当前快照的高斯、概率矩、特征函数及 Lévy 模块的专项检索未找到可直接调用的任意阶高斯矩公式或通用矩收敛定理。[Loogle](https://loogle.lean-lang.org/) · [LeanSearch](https://leansearch.net/)

核对了 PrimeNumberTheoremAnd 的仓库目录和 Runming He 的固定提交。上游 `ek_cf_aux_taylor` 针对按素数子集建模的矩，`levy_continuity_Icc` 给出区间收敛的接口。本项目的特征函数余项适用于任意具有所需可积矩的实数测度，弱收敛与半直线 CDF 收敛均直接接入 Mathlib。[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) · [上游 Taylor 余项](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L1195) · [上游区间收敛](https://github.com/HeRunming/erdos-kac-lean/blob/60a2004452b6610ea69302b31bf66bd8365ff60e/ErdosKac/Proof.lean#L1826)

| 节点 | 直接复用的接口 | 项目推导 |
| --- | --- | --- |
| G01 | `memLp_id_gaussianReal`、`mgf_id_gaussianReal`、`iteratedDeriv_mgf_zero`、`iteratedDeriv_fun_mul`、`iteratedDeriv_fun_id_zero` | 由高斯矩母函数微分等式得到奇偶阶矩递推并识别阶乘系数。 |
| G02 | `PMF.toMeasure_map`、`PMF.integral_eq_tsum`、`IntegrableOn.finset` | 通过有限支撑把经验律的矩写成样本平均。 |
| G03–E01 | `contDiff_charFun`、`iteratedDeriv_charFun`、`taylorWithinEval_charFun_zero`、`taylor_integral_remainder`、`ProbabilityMeasure.tendsto_of_tendsto_charFun` | 用特征函数的导数表示得到精确的阶乘余项界，并将已证的任意固定阶矩极限接到 Lévy 连续性定理。 |
| E02–E03 | `ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'`、`PMF.toMeasure_uniformOfFinset_apply`、`tendsto_nat_floor_div_atTop`、`gaussianReal_apply_eq_integral`、`IntegrableOn.continuousOn_Iic_primitive_Iic` | 识别分布函数的有限计数表示，用高斯密度积分的连续性处理随实数端点移动的阈值。 |

## Revised Note §6

Mathlib remains pinned at `0df444a360eaa60ab8c11dca51a86af692955474`. The extension calls the interfaces below directly through the existing dependency. It adds no third-party source files.

| Step | Reused interfaces and local work |
| --- | --- |
| Sieve expansion and moduli | `Finset.prod_add`, `Fintype.sum_pow`, `Finset.prod_fiberwise_of_maps_to'`, and `Prime.dvd_finsetProd_iff`. The project groups the coefficients by the subset of primes dividing the squarefree modulus. |
| Weighted pairings and nonpair counts | `Fintype.card_embedding_eq`, `Finset.sum_fiberwise_of_maps_to`, `Nat.factorial_mul_descFactorial`, `Nat.descFactorial_le_pow`, and `Nat.two_pow_mul_factorial_le_factorial_two_mul`. The project reuses its position partitions and collision argument. The count by number of blocks needs a new injection using two core positions per block. |
| Odd moment coefficient | `Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma` in `Mathlib/Analysis/SpecialFunctions/Gamma/BohrMollerup.lean` supplies log-convexity. The project converts it to the needed adjacent coefficient bound. |
| Additive functions and polynomial values | `Nat.Coprime.primeFactors_mul`, `Nat.Coprime.disjoint_primeFactors`, and `Nat.primeFactors_pow` give the extension from prime values. The project reuses `prime_variance_estimate` and `normal_moment_formula` from the classical proof. |

The Loogle query for `Nat.descFactorial, Nat.factorial` returned `Nat.factorial_mul_descFactorial`, which was checked in the pinned checkout. The LeanSearch query for partitions without singletons did not yield a usable match in this review. [Loogle](https://loogle.lean-lang.org/) · [LeanSearch](https://leansearch.net/)

For the polynomial-at-primes application, `Mathlib/NumberTheory/PrimesInAP.lean` supplies Dirichlet-type infinitude. The required analytic input is quantitative and must control the aggregate divisibility discrepancy across moduli. The public search found arithmetic progression estimates in other formalizations, including the Siegel–Walfisz and Bombieri–Vinogradov declarations in the OpenAI `PrimeGaps` development. The project additionally inspected the [PrimeNumberTheoremAnd module list at 471f10c](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/471f10c8164d59ed782680c5cd5d884e632e43c9/PrimeNumberTheoremAnd.lean). The polynomial application here uses explicit sieve estimates as hypotheses. It does not import or claim a proof of the GRH-to-discrepancy step. [OpenAI PrimeGaps Lean source](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/PrimeGaps/Main.lean)
