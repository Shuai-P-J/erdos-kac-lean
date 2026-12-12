# Erdős–Kac 项目进度

当前状态为 **41/41 个 Blueprint 节点已验证**。经典实数端点定理为 [`ErdosKac.erdos_kac_real_cdf`](ErdosKac/Main.lean#L135)。阶段 7 记录最终证明和全部验收结果。

## 2026-12-12 新版 Note

- 新版 §§1–5 对应原有 41 个经典 Erdős–Kac 蓝图节点。以原有项目源码独立复跑完整构建、库接口与目标公理检查，均通过。
- §6 的筛法有限矩估计覆盖无权及任意有界实权重，包含随阶数一致的算术余项、非配对项和奇阶 Gamma 系数换算。
- 多项式素数样本的 Lean 定理使用既约类根密度。归一化筛余项、尺度比较及有界去截断是其显式假设。Lean 还验证了恒等多项式在原全剩余类归一化下的二阶矩发散。
- [扩展蓝图](EK_Lean_Blueprint.md#6-sieve-extension) 列出定理和依赖。`Checks/Project.lean` 检查经典端点及筛法扩展的公理。

## 2026-12-09 第一轮

已通读 [Blueprint v1.0](EK_Lean_Blueprint.md)、Chen、Liu、Huang 的 12 页 Note 和其 TeX，以及 Granville–Soundararajan 原文。Proof 主线对应 Note §§1–5 和原文 Theorem 1、Proposition 2、式 (7)–(11)。Blueprint 文件从用户提供的附件原样放入仓库，PDF 与 TeX 在附件原路径。原论文可用作者公开稿和 arXiv 记录核对。 [作者 PDF](https://dms.umontreal.ca/~andrew/PDF/ErdosKac.pdf) · [arXiv:math/0606039](https://arxiv.org/abs/math/0606039)

| 资料 | SHA-256 |
| --- | --- |
| `EK_Lean_Blueprint.md` | `4201d658f73889580eca8f0b607e99a8c968fa795ce495464cbb86b4b3145f2e` |
| `ErdosKac.pdf` | `c5c6ce0e61d91cd6da0b4be6b137e4b2fdd3e2c4f11b5c90d8b52b6846532be2` |
| Note PDF | `5ebb51601efa0e338b7b9102ab3cbea17c45adce56602314a5a8b82b50e9dbd1` |
| Note TeX | `4245fb4996c0896688491ec336b01798221606210bbe427c35cb1b3b4a369d42` |

### 环境

Windows 11 家庭版中文版 x64，build 26300。已使用 Git 2.55.0.windows.5、Elan 4.2.4、Lean 4.33.1（`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`）、Lake 5.0.0-src+819816b。工具链已安装，无须改动系统级配置。项目以 [lean-toolchain](lean-toolchain) 固定 Lean，并在 [lakefile.toml](lakefile.toml) 固定 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`，其远端标签是 `v4.33.1`。[lake-manifest.json](lake-manifest.json) 固定所有传递依赖，逐一比对实际 checkout。

使用与锁文件相同版本的本机 Git 对象初始化独立 checkout。先解包选定模块的 3,165 个缓存对象，再解包剩余 5,524 个。在空的独立缓存目录，用 `lake exe cache get- Mathlib.Init` 从官方服务器下载 64 个缓存文件，退出码 0。`lake exe cache get` 完整解包退出码 0。

### Blueprint 对照（含阶段 1 更新）

“待证声明”表示对应的 `Prop` 已写入源码，需要正式证明。“部分已证”表示同一节点中的其他结论仍待证明。

| ID | 状态 | 模块及直接依赖 |
| --- | --- | --- |
| B01 | 已证 | Basic，`card_sample`、`average_one` |
| B02 | 已证 | Indicators，`omega_eq_sum_indicators` |
| B03 | 已证 | Basic，`count_multiples` |
| B04 | 已证 | ArithmeticAverage，B03，`floor_count_error` |
| B05 | 已证 | ArithmeticAverage，`prod_distinct_primes_dvd` |
| B06 | 已证 | ArithmeticAverage，B04，`count_coprime` |
| B07 | 已证 | Indicators，`omega_split`，复用 B02 的素因子计数表示 |
| P01 | 已证 | PrimeEstimates，`prime_square_sum_bounded`，Mathlib 的平方倒数和 |
| P02 | 已证 | PrimeEstimates，`mertens_prime_reciprocals`，移植的 Mertens 估计与截断转换 |
| P03 | 已证 | PrimeEstimates，`prime_variance_estimate`，P01、P02 |
| L01 | 已证 | Indicators，`centered_indicator_cases`、`centered_indicator_abs_le_one` |
| L02 | 已证 | LocalMoments，`local_moment_one` |
| L03 | 已证 | LocalMoments，`local_moment_two` |
| L04 | 已证 | LocalMoments，`local_moment_bound`，L03 |
| L05 | 已证 | LocalMoments，L02，`singleton_vanishes` |
| A01 | 已证 | LocalMoments，`power_sum_tuple_expansion` |
| A02 | 已证 | LocalMoments，`group_tuple_by_multiplicity` |
| A03 | 已证 | ArithmeticAverage，`arithmetic_product_average`，B04、B05、A02、L01 |
| A04 | 已证 | ArithmeticAverage，`moment_model_comparison`，A01、A03 |
| C01 | 部分已定义 | Pairing，已有 `fiberPartition`，块数等式待证，A02 |
| C02 | 待证声明 | Pairing，C01 |
| C03 | 待证声明 | Pairing，C01 |
| C04 | 待证声明 | Pairing，C01、C03、L03 |
| C05 | 待证声明 | Pairing，重合位置的并集估计 |
| C06 | 待证声明 | Pairing，C01、C02、L04 |
| M01 | 待证声明 | MomentEstimates，C04–C06、L05 |
| M02 | 待证声明 | MomentEstimates，C06、L05 |
| M03 | 待证声明 | MomentEstimates，M01、A04 |
| M04 | 待证声明 | MomentEstimates，M02、A04 |
| T01 | 待证声明 | Truncation，P02、P03 |
| T02 | 待证声明 | Truncation，B05 |
| T03 | 待证声明 | Truncation，T01、T02、B07 |
| T04 | 待证声明 | Truncation，M03、T01、Cauchy–Schwarz |
| T05 | 待证声明 | Truncation，T03、T04 |
| T06 | 待证声明 | Truncation，M03、M04、T01、T05、B01 |
| G01 | 待证声明 | GaussianMoments，正态矩公式及可积性 |
| G02 | 部分已定义 | MethodOfMoments，已有经验概率律，有限平均积分恒等式待证，B01 |
| G03 | 待证声明 | MethodOfMoments，G01、Taylor 余项、Lévy |
| E01 | 待证声明 | Main，T06、G01–G03 |
| E02 | 待证声明 | Main，E01、CDF 连续点 |
| E03 | 待证声明 | Main，E02、实数下整和阈值夹逼 |

### 与资料的具体对照

- E02 的计数除以 `N`。E03 使用 `floor x` 作样本端点，使用 `x` 作分母及中心、尺度中的参数。
- L01 采用 `1_{p∣n} - 1/p`。A03 采用 Blueprint 的子集展开，将误差控制在 `2^#support`。原文按 gcd 分组后出现的 `∑ τ(R/d)` 对平方自由 `R` 等于 `3^#support`。
- C01–C06 将论文的重数分组实现为位置集合的纤维分拆。C03 以交叉相乘写阶乘等式，以免自然数除法掩盖整除性。
- 按 Blueprint 仅取固定阶，并在 T01 采用 `z=N^(1/(2k))`。概率索引在 `N=0` 处用 `dirac 0` 补成总函数，极限取 `atTop`。项目直接采用高斯半直线的实测度表示 CDF。

### 验证命令

```powershell
lake exe cache get
lake build
lake env lean Checks/LibraryAudit.lean
lake env lean Checks/Project.lean
```

| 检查 | 实际结果 |
| --- | --- |
| `lake build` | 退出码 0，3,146 个构建任务完成，无 Lean 警告。原生构建日志在 `.lake/build-final.log`。 |
| `lake env lean Checks/LibraryAudit.lean` | 退出码 0。所有 `#check` 和四个实作例子均通过，日志在 `.lake/library-audit.log`。 |
| `lake env lean Checks/Project.lean` | 退出码 0。端点、归一化、目标类型和公理检查通过，日志在 `.lake/project-check.log`。 |

初次构建中遇到概率测度模块导入、纤维分拆的可判定实例、实数强制转换和筛选乘积的重写问题，已在当前源码解决。两项独立检查与最终构建均无待处理诊断。

目标输出摘要如下。

```lean
ErdosKacWeak : Prop
  := Tendsto empiricalLaw atTop (𝓝 standardNormal)
ErdosKacNatCDF : Prop
  := ∀ t : ℝ, Tendsto (fun N : ℕ ↦ (countBelow N N t : ℝ) / N) atTop (𝓝 (normalCDF t))
ErdosKacRealCDF : Prop
  := ∀ t : ℝ, Tendsto (fun x : ℝ ↦ (countBelow ⌊x⌋₊ x t : ℝ) / x) atTop (𝓝 (normalCDF t))
```

`#print axioms` 对上述三个目标定义及核查脚本中的已证引理均输出 `[propext, Classical.choice, Quot.sound]`。源码扫描未发现证明占位或新公理。完整定理有证明后，须对其重新运行 `#print axioms`。

依赖风险与可复用接口见 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md)。E01–E03 的声明不带附加假设，证明待完成。由于尚无最终定理证明，现阶段的公理检查针对已证引理和目标定义本身。

## 2026-12-09 阶段 1 · 数学对象与基础引理

按 Blueprint §3 逐项复核 B01–B07 的陈述、证明及依赖。B01、B02、B03、B05 沿用原有证明。B04、B06、B07 以前的命题定义已由证明完毕的定理替代。中心化指标沿用原定义，补全 L01 的绝对值界，并将截断中心化和写为整除指标和减去素数倒数和。

| ID | 定理 | 数学复核 |
| --- | --- | --- |
| B01 | [`card_sample`](ErdosKac/Basic.lean#L13)、[`average_one`](ErdosKac/Basic.lean#L33) | 样本是 `Icc 1 N`，基数公式含 `N = 0`，平均恒等式要求 `0 < N`。 |
| B02 | [`omega_eq_sum_indicators`](ErdosKac/Indicators.lean#L20) | `n > 0` 时每个素因子不超过 `n`，由有限集去重，每个只计一次。 |
| B03 | [`count_multiples`](ErdosKac/Basic.lean#L40) | `Nat.card_multiples'` 对应排除 0 的区间。测试文件验证 Nat 商等于实数商下整。 |
| B04 | [`floor_count_error`](ErdosKac/ArithmeticAverage.lean#L11) | `d > 0`，用 B03 和下整的上下界得到绝对误差至多 1。 |
| B05 | [`prod_distinct_primes_dvd`](ErdosKac/ArithmeticAverage.lean#L19) | `PrimeSet` 的有限集合保证互异和素性。空素数集时乘积为 1。 |
| B06 | [`count_coprime`](ErdosKac/ArithmeticAverage.lean#L67) | 由 `μ * ζ = 1` 把互素指标写成公因子上的 Möbius 和。反演 `∑_{d∣m} φ(d)=m`，识别主项 `Nφ(m)/m`。每个因子的误差由 B04 和 `|μ(d)|≤1` 控制，总界为 `m.divisors.card`。适用于 `m = 1` 及 `N = 0`。 |
| B07 | [`omega_split`](ErdosKac/Indicators.lean#L54) | 对 `n > 0` 和任意实数 `z`，由素数非零把下整条件转换成 `p ≤ z`，与 `z < p` 互补。覆盖 `n = 1` 的空素因子集合、负截断及 `p = z` 的等号。 |
| L01 | [`centered_indicator_cases`](ErdosKac/Indicators.lean#L29)、[`centered_indicator_abs_le_one`](ErdosKac/Indicators.lean#L34) | 对素数 `p`，`0 ≤ 1/p ≤ 1`，直接控制整除和不整除两种取值。 |

### 阶段 1 验收

沿用阶段 0 的 Lean 4.33.1 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。在当前 Windows 工作区完成以下验证。

| 命令 | 实际结果 |
| --- | --- |
| `lake build` | 退出码 0，3,148 个任务完成，无警告。日志为 `.lake/stage1-build.log`。 |
| `lake env lean Checks/LibraryAudit.lean` | 退出码 0，新增的下整、Möbius 反演和欧拉函数求和接口通过检查。日志为 `.lake/stage1-library.log`。 |
| `lake env lean Checks/Project.lean` | 退出码 0，B01–B07 和中心化指标的相关定理均完成公理依赖检查。日志为 `.lake/stage1-project.log`。 |

上述阶段定理的 `#print axioms` 输出均为 `[propext, Classical.choice, Quot.sound]`。源码扫描未见 `sorry`、`admit` 或自定义公理。此阶段 Git 提交同时收入尚未提交的阶段 0 工程基线。

## 2026-12-09 阶段 2 · Mertens 估计

在 [AGENTS.md](AGENTS.md) 固化 Library-first。按本地 Mathlib、Loogle/LeanSearch 和公开仓库核验 P01–P03 所需证明。两份上游源码的精确提交、工具链、适用性和许可证见 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md)。

| ID | 定理 | 证明与接口 |
| --- | --- | --- |
| P01 | [`prime_square_sum_bounded`](ErdosKac/PrimeEstimates.lean#L12) | 使用 Mathlib 的 p-级数定理取平方倒数和上界。 |
| P02 | [`mertens_prime_reciprocals`](ErdosKac/PrimeEstimates.lean#L25) | 复用 [`Mertens.mertens_second`](ErdosKac/Mertens.lean#L412)。对任意实数 `z ≥ 2` 的统一误差界转为 `IsBigO atTop`。 |
| P03 | [`prime_variance_estimate`](ErdosKac/PrimeEstimates.lean#L39) | 从素数倒数和减去平方倒数和，得到有界余项及方差和趋向无穷。 |

P02 采用 Blueprint 允许的已有初等证明。移植部分以阶乘和 Abel 求和取得所需估计，范围止于 Mertens 定理。项目仍固定 Lean `v4.33.1` 和 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

| 验证 | 实际结果 |
| --- | --- |
| `lake build` | 退出码 0，3,683 个任务完成。日志为 `.lake/stage2-build.log`。 |
| `lake env lean Checks/LibraryAudit.lean` | 退出码 0。日志为 `.lake/stage2-library.log`。 |
| `lake env lean Checks/Project.lean` | 退出码 0。移植定理、P01–P03 及方差和恒等式的 `#print axioms` 均只报告 `[propext, Classical.choice, Quot.sound]`。日志为 `.lake/stage2-project.log`。 |

最终三项验证均无警告。项目源码扫描未见 `sorry`、`admit` 或自定义公理。

## 2026-12-09 阶段 3 · 素数整除的近似独立性

复验 L01–L03、L05、A01–A02 的原有证明。L04、A03、A04 已由有完整证明的定理替换。当前 Lean 和 Mathlib 锁文件与阶段 2 一致。

| ID | 定理 | 数学陈述与复用 |
| --- | --- | --- |
| L01 | [`centered_indicator_cases`](ErdosKac/Indicators.lean#L29)、[`centered_indicator_abs_le_one`](ErdosKac/Indicators.lean#L34) | Note §4 的 `f_p(n) = 1_{p∣n} − 1/p` 的两个取值及素数情形的绝对值界。复验原证明。 |
| L02 | [`local_moment_one`](ErdosKac/LocalMoments.lean#L19) | `g(p,1) = 0`。原证明使用实数环运算。 |
| L03 | [`local_moment_two`](ErdosKac/LocalMoments.lean#L22) | `g(p,2) = v_p`。原证明使用实数环运算。 |
| L04 | [`local_moment_bound`](ErdosKac/LocalMoments.lean#L32) | 素数 `p`、`a ≥ 2` 时 `abs(g(p,a)) ≤ v_p ≤ 1/p`。用 `abs_add_le`、`pow_le_pow_of_le_one` 和 L03。 |
| L05 | [`singleton_vanishes`](ErdosKac/LocalMoments.lean#L27) | 一次出现的标号使 `G(u) = 0`。复验 L02 与 `Finset.prod_eq_zero` 的调用。 |
| A01 | [`power_sum_tuple_expansion`](ErdosKac/LocalMoments.lean#L53) | `S_P(n)^k` 展开为有序 `k` 元组的乘积之和。复验 `Fintype.sum_pow`。 |
| A02 | [`group_tuple_by_multiplicity`](ErdosKac/LocalMoments.lean#L59) | 元组乘积等于按不同素数及重数分组的乘积。复验 `Finset.prod_fiberwise_of_maps_to'`。 |
| A03 | [`arithmetic_product_average`](ErdosKac/ArithmeticAverage.lean#L128) | 对每个元组，样本乘积和与 `N * G(u)` 的绝对差至多为 `2 ^ (support u).card`。用 `Finset.prod_add`、B04、B05、A02 和 `Finset.card_powerset`。 |
| A04 | [`moment_model_comparison`](ErdosKac/ArithmeticAverage.lean#L188) | 对 `N > 0`，样本矩与模型矩的绝对差至多为 `2^k * card(P)^k / N`。用 A01、A03、`Finset.card_image_le` 和有限函数基数。 |

Note §4 与 Granville–Soundararajan Proposition 2 的局部因子和元组展开在 L01–L05、A01–A02 中逐项对应。A03 按 Blueprint §4 在不同素数的集合 `Q` 上把 `f_p^{a_p}` 写成 `B_p + D_p X_p`。两类系数绝对值至多为 1，子集上的整除指标积化为对子集模数的一个整除指标。B04 控制每项误差，`Finset.prod_inv_distrib` 给出主项 `N * tupleMean u`。这个论证覆盖空子集和零阶元组。平方自由数 `R` 含 `s` 个素因子时，按 gcd 分组的除数函数之和实际为 `3^s`。A03 的 `2^s` 来自支撑集的子集个数。

按 Git 增加行计数，L04 新增 19 行，A03 新增 96 行（含两个私有辅助引理），A04 新增 23 行，另有 3 行模块导入。阶段证明源码共新增 141 行，删除 9 行旧声明。检查脚本另新增 13 行。

| 验证命令 | 实际结果 |
| --- | --- |
| `lake build` | 退出码 0，3,683 个任务完成。日志为 `.lake/stage3-build.log`。 |
| `lake env lean Checks/LibraryAudit.lean` | 退出码 0。日志为 `.lake/stage3-library.log`。 |
| `lake env lean Checks/Project.lean` | 退出码 0。九个节点的十条定理均只依赖 `[propext, Classical.choice, Quot.sound]`。日志为 `.lake/stage3-project.log`。 |

最终三项验证均无警告。源码扫描未见 `sorry`、`admit` 或自定义公理。复用来源、接口用途和外部候选的差异记入 [LIBRARY_AUDIT.md](LIBRARY_AUDIT.md)。

## 2026-12-09 阶段 4 · 分拆、配对与 Linux 验证

C01–C02 的纤维分拆和支撑集界已通过检查，位置分拆与注入标号的实现位于 `ErdosKac/Partitions.lean`。C03–C06 的配对计数、带权配对和、碰撞界及非配对项界位于 `ErdosKac/Pairing.lean`。Linux 首次构建在有限函数求和与过滤集合的实例推断上报错。为两个私有求和引理显式传入定义域的 `DecidableEq`，并使用 `Finset.subset_univ` 证明过滤结果包含于全体函数，随后构建通过。

在 Linux x86_64 的 Lean 4.33.1 和仓库锁定的 Mathlib 下，`lake build` 完成 3,684 个任务，`lake env lean Checks/LibraryAudit.lean` 和 `lake env lean Checks/Project.lean` 均退出 0。阶段 4 已核查的引理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。日志分别位于 `.lake/server-stage4-build.log`、`.lake/server-stage4-library.log` 和 `.lake/server-stage4-project.log`。Lake 报告上传的依赖工作区有本地变更，九个依赖的已跟踪内容在忽略行尾与文件模式差异后均与锁定提交一致。

M01–M04 仍为待证明的 `Prop` 定义。下一证明节点为 M01。

## 2026-12-09 阶段 5 · 固定阶模型矩与截断矩

[MomentEstimates.lean](ErdosKac/MomentEstimates.lean) 完成 Note §4 与 Granville–Soundararajan Proposition 2 的固定阶估计。四条定理沿用 Blueprint 已写好的命题。

| ID | 已证定理 | 所用结论 |
| --- | --- | --- |
| M01 | `model_even_moment` | 用 C04 提取配对主项，再用 C05 消去标号互异的限制。利用素数局部方差满足 `0 ≤ v_p ≤ 1`，将方差平方和控制为方差和。C06 与 L05 控制余项。 |
| M02 | `model_odd_moment` | 用 C02 排除奇数个位置的完全配对，再用 C06 与 L05 控制模型矩。 |
| M03 | `truncated_even_moment` | 用 A04 把 M01 转为算术平均，保留 `card(P)^k / N` 的计数误差。 |
| M04 | `truncated_odd_moment` | 用同一条 A04 误差传递引理把 M02 转为算术平均。 |

边界 `m = 1` 的偶数阶碰撞误差由 `collision_difference_eq_zero` 处理。奇数阶估计覆盖 `m = 0`，常数仅依赖固定矩阶。

服务器上 `lake build` 完成 3,684 个任务，`lake env lean Checks/LibraryAudit.lean` 与 `lake env lean Checks/Project.lean` 均退出 0。四条新定理的公理依赖均为 `[propext, Classical.choice, Quot.sound]`。日志为 `.lake/server-stage5-build.log`、`.lake/server-stage5-library.log` 和 `.lake/server-stage5-project.log`。

已验证节点推进到 29/41。下一阶段从 T01 的截断参数渐近性质开始。

## 2026-12-09 阶段 6 · 截断与所有固定阶矩收敛

[Truncation.lean](ErdosKac/Truncation.lean) 完成 Note §§2、5 与 Granville–Soundararajan Theorem 1 中经典定理所需的固定阶矩收敛。T01–T06 沿用原有 Lean 命题，固定正整数 `k` 时使用 `z = N^(1/(2k))`。

| ID | 已证定理 | 验证内容 |
| --- | --- | --- |
| T01 | `cutoff_asymptotics` | `log log z = log log N - log (2k)`，素数倒数与方差和均与中心差 `O(1)`，计数误差由 `N^(-1/2)` 夹住。 |
| T02 | `large_prime_factor_bound` | 大素因子乘积整除 `n`，其个数至多为 `2k`。 |
| T03 | `centered_omega_truncation` | 计数界与中心误差给出样本上统一的逐点余项界。 |
| T04 | `truncated_absolute_moments` | 标准化后用同一截断下的最近偶数阶界控制每个低阶绝对矩。 |
| T05 | `remove_truncation` | 复用幂差界与幂和上界，将去截断误差化为最高低阶绝对矩。 |
| T06 | `all_normalized_moments` | 零阶用样本质量，偶数阶用方差与中心之比趋于一，奇数阶的归一化余项趋于零。 |

服务器上 `lake build` 完成 3,684 个任务，`lake env lean Checks/LibraryAudit.lean` 和 `lake env lean Checks/Project.lean` 均退出 0。六条新定理只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。日志为 `.lake/server-stage6-build.log`、`.lake/server-stage6-library.log` 和 `.lake/server-stage6-project.log`。

已验证 35/41 个节点。第一里程碑 T06 已达成，下一阶段从 G01 的标准高斯矩公式开始。

## 2026-12-09 阶段 7 · 高斯矩、矩方法与经典极限定理

完成 G01–G03 与 E01–E03，保留原有命题。范围对应 Note §§1、5、Blueprint §4 和 Granville–Soundararajan Theorem 1 的经典固定阶矩推导。

| ID | 已证定理 | 验证内容 |
| --- | --- | --- |
| G01 | [`normal_moment_formula`](ErdosKac/GaussianMoments.lean#L66) | 从 Mathlib 的高斯矩母函数提取各阶导数，得到矩递推及奇偶阶公式，并验证幂可积。 |
| G02 | [`empirical_moment_identity`](ErdosKac/MethodOfMoments.lean#L75) | 样本均匀律推前后的幂积分等于标准化素因子个数的有限样本平均。 |
| G03 | [`gaussian_moment_method`](ErdosKac/MethodOfMoments.lean#L208) | 对特征函数使用 Taylor 积分余项，保留阶乘分母。固定阶矩给出 Taylor 多项式的收敛，余项的高斯上界随阶数趋零，再调用 Mathlib 的 Lévy 连续性定理。 |
| E01 | [`erdos_kac_weak`](ErdosKac/Main.lean#L30) | 将 T06 通过 G01–G02 转成经验测度的矩收敛，应用 G03 得到弱收敛。 |
| E02 | [`erdos_kac_nat_cdf`](ErdosKac/Main.lean#L49) | 标准高斯在半直线边界上无原子，由 Portmanteau 定理和经验测度的计数表示得到自然数端点的分布极限。 |
| E03 | [`erdos_kac_real_cdf`](ErdosKac/Main.lean#L135) | 用高斯 CDF 连续性夹逼移动阈值，并乘以趋于 1 的 `floor x / x`。样本截于 `floor x`，分母、中心和尺度使用 `x`。 |

验收使用服务器上的 Lean 4.33.1 与 Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`。

| 验证命令 | 实际结果 |
| --- | --- |
| `lake build` | 退出码 0，3,729 个任务完成。日志为 `.lake/server-stage7-build.log`。 |
| `lake env lean Checks/LibraryAudit.lean` | 退出码 0。日志为 `.lake/server-stage7-library.log`。 |
| `lake env lean Checks/Project.lean` | 退出码 0，展开后的实数端点命题可由公开定理直接导出。日志为 `.lake/server-stage7-project.log`。 |

六条新定理的传递公理依赖均为 `[propext, Classical.choice, Quot.sound]`。项目证明源码无 `sorry`、`admit` 或自定义公理。依赖目录的 Lake 警告同阶段 4，源自上传后的行尾和文件模式差异。41 个节点全部完成。

## 2026-12-09 公开发布验收

英文 README 记录经典定理的精确陈述、数学证明路线、Blueprint 对照和复现命令。项目采用 Apache-2.0，保留 Mertens 辅助证明的上游版权、改编说明和许可证，并记录 AI 辅助范围。此阶段的 Lean 修改限于验收脚本。证明模块和依赖锁文件保持原有提交中的内容。

在临时目录从源码重新构建全部项目证明模块，复用锁定的 Mathlib 依赖缓存。`lake build --wfail` 完成 3,729 个任务，库接口检查和 `Checks/Project.lean` 均退出 0。最终命题检查展开了样本集合、不同素因子的数目、实数归一化和标准高斯分布函数。公理审计仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。隔离反例分别确认严格构建拒绝 `sorry`，公理检查拒绝额外公理。

[GitHub Actions](https://github.com/Shuai-P-J/erdos-kac-lean/actions/workflows/lean.yml) 在独立运行器上构建项目源码并执行相同的库接口及最终命题验收。
