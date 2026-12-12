# Erdős–Kac 定理：Lean 4 形式化 Blueprint

版本 1.0 | 2026-12-09 | 经典 EK 定理，固定阶矩路线

## 0. 任务边界、资料与验收目标

资料：
- Chen, Liu, Huang, *The Erdös-Kac Theorem: Intuition and its proof*, 2026-12-06，文件 ErdosKacTheorem_IntuitionanditsProof.tex / .pdf，第 1–5 节。
- A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac Theorem*，文件 ErdosKac.pdf，Theorem 1、Proposition 2 及其证明。

只证明经典 EK，不涉及 Note 第 6 节、原论文 Proposition 3、移位素数、多项式和一般筛法。保留核心方法：中心化的整除指示函数 → 乘积平均近似独立 → 单次出现的素数消失 → 两两配对产生高斯矩 → 截断 → 矩收敛 → 正态分布。

第一里程碑只需每个固定 k 的矩收敛；最终经典 EK 必须无附加假设。原论文的随 k 一致渐近估计更强，留作经典 EK 完成之后的独立增强目标，不作为第一里程碑的依赖。不得把固定 k 的结果宣称为原论文的全部定量定理。

最终先在 N : ℕ 趋于无穷时证明，对任意 t : ℝ：
    (1/N) # {1 ≤ n ≤ N : (ω(n) - log log N)/sqrt(log log N) ≤ t}
        → Φ(t),
其中 Φ 是标准正态分布的累积分布函数。再证明实数 x 的版本（详见 E03），与 Note 对齐。

项目必须记录固定 Lean 和 Mathlib 版本。最终声明不允许 sorryAx、未证明的自定义公理或隐含数论/概率论假设。允许标准 Lean 公理 propext、Classical.choice、Quot.sound。已有可信 Mathlib 定理可直接引用。不可直接引用已有 EK 定理来构造本项目的最终证明。

经典定理已验证 41 个节点。第 6 节记录后续筛法推广。下文保留经典定理的数学蓝图与最初的实现顺序。定理入口以 [README.md](README.md) 和源码为准，阶段验收结果见 [PROGRESS.md](PROGRESS.md)。

## 1. 对原文和 Note 的修正

1. Note §1 整除概率应为 floor(N/p)/N；EK 左边是比例，不是未归一化的计数。
2. Note §4 的 f_p(n) 应为 X_p(n) - 1/p。
3. 对平方自由 R 含 s 个素因子，sum_{d|R} τ(R/d)=3^s，不是 τ(R)=2^s。原论文和 Note 的相应推导不能照搬。采用 A03 的指示函数展开，仍得到 2^s 的误差，并保留原核心结果。
4. Note §3 Mertens 证明应补 Euler 乘积高次项的一致有界性，以及 p>x 的尾和估计；见 P02。互素计数最后一行应为 xφ(m)/m + O(τ(m))，不应再对这个主项求和。
5. Note §4 中局部因子的符号必须通过绝对值估计处理，|g(p,a)| ≤ v_p ≤ 1/p 即充分。主项去除重复限制后的表达式是 (sum v_p)^m，不是乘积的 m 次方。
6. 正整数 a_i≥2 且和为 k 的有序 s 元组数量（s≥1, k≥2s）是 binom(k-s-1,s-1)，不是严格等于 binom(k-s,s)。后者可作为上界。固定 k 只需有限分拆计数，不必复现统一常数计算。
7. Note §5 用 z=x^(1/k)；第一里程碑改用 z=N^(1/(2k))，k≥1，以初等 π(z)≤z 即令整除误差趋零。保留截断及矩法，明确记录参数变化。所有涉及 k=0、无素因子 (n=1)、p=2 与小 N 的情形单独处理或采用 eventually。

## 2. 统一符号与模块接口

- I_N = {1,...,N}，基于 Nat；不包含 0。
- P_z = {p prime : p ≤ z}；z 可用实数，具体集合通过 floor 构建，或者使用自然数截断并证明等价。
- ω(n) = 不同素因子个数，使用 Mathlib 的 prime factors 支持集合，先验证 n>0 的语义。
- E_N h = (sum_{n∈I_N} h(n))/N，N>0。
- L_N = log(log N)，N≥3 时正；U_N(n)=(ω(n)-L_N)/sqrt L_N。
- b_p = 1/p, f_p(n)=1_{p|n}-b_p, v_p=b_p(1-b_p)。
- S_P(n)=sum_{p∈P} f_p(n), H(P)=sum b_p, V(P)=sum v_p。
- g(p,a)=b_p(1-b_p)^a+(1-b_p)(-b_p)^a。
- G for tuple u : Fin k → P，等于按不同素数出现次数求 g 的乘积。
- Gaussian moment c(k): k=2m 时 (2m)!/(2^m m!), k 奇数时 0。
- 用实数除法、幂，避免自然数除法误用；模数乘积、重数、元组索引使用 Nat。所有涉及 N→∞ 的状态以 Filter.atTop 为准。
- 局部有限集 Lemmata 尽量不依赖 Mertens 和概率论，方便独立编译。

建议文件：Basic.lean, PrimeEstimates.lean, Indicators.lean, ArithmeticAverage.lean, LocalMoments.lean, Pairing.lean, MomentEstimates.lean, Truncation.lean, GaussianMoments.lean, MethodOfMoments.lean, Main.lean。

## 3. 节点清单（编号作为稳定 ID）

下列名称是建议接口，不是声称 Mathlib 中实际存在的标识符。实现时编译确认，源材料的对应关系不可丢失。

| ID | 建议 theorem 名称 | 数学结论 / 交付条件 | 依赖 |
|---|---|---|---|
| B01 | card_interval | #I_N=N，N>0 时 E_N 1=1 | — |
| B02 | omega_eq_sum_indicators | ω(n)=sum_{p≤n} 1_{p|n}，n≥1 | — |
| B03 | count_multiples | # {n∈I_N:d∣n}=floor(N/d)，d≥1 | B01 |
| B04 | floor_count_error | |#multiples - N/d|≤1，d≥1 | B03 |
| B05 | prod_distinct_primes_dvd | 不同素数分别整除 n iff 其乘积整除 n | — |
| B06 | count_coprime | |#{n∈I_N:gcd(n,m)=1}-Nφ(m)/m|≤τ(m)，m≥1 | B04 |
| B07 | omega_split | ω(n)=截断素因子个数+大素因子个数，n≥1 | B02 |
| P01 | prime_square_sum_bounded | sum_{p≤z} p⁻² ≤ 某绝对常数 | — |
| P02 | mertens_prime_reciprocals | sum_{p≤z} p⁻¹=log log z+O(1) | P01, 已证解析数论辅助结果 |
| P03 | prime_variance_estimate | V(P_z)=log log z+O(1)，且趋无穷 | P01,P02 |
| L01 | centered_indicator_cases | f_p(n) 分情况等式、|f_p|≤1 | — |
| L02 | local_moment_one | g(p,1)=0 | — |
| L03 | local_moment_two | g(p,2)=v_p | — |
| L04 | local_moment_bound | |g(p,a)|≤v_p≤1/p，a≥2 | L01 |
| L05 | singleton_vanishes | 只出现一次的素数令 G(u)=0 | L02 |
| A01 | power_sum_tuple_expansion | S_P(n)^k = sum_{u:Fin k→P} prod_i f_{u_i}(n) | L01 |
| A02 | group_tuple_by_multiplicity | 元组乘积 = 按不同素数重数分组的乘积 | — |
| A03 | arithmetic_product_average | |sum_{n∈I_N} prod_i f_{u_i}(n) - N G(u)|≤2^{#support(u)} | B04,B05,A02,L01 |
| A04 | moment_model_comparison | |E_N(S_P^k) - sum_u G(u)|≤2^k card(P)^k/N | A01,A03 |
| C01 | fiber_partition | 元组按相等值划分 Fin k；块数为不同素数数目 | A02 |
| C02 | no_singletons_support | 无单元素块 ⇒ 2s≤k；等号 iff 全为二元块 | C01 |
| C03 | pairing_count | Fin(2m) 无序二元分拆数为 (2m)!/(2^m m!) | C01 |
| C04 | paired_weighted_sum | 每个配对的注入标号加权和为 J_m；总计 c(2m)J_m | C01,C03,L03 |
| C05 | collision_bound | 0≤V^m-J_m≤binom(m,2) (sum v_p²) V^(m-2)，m≥2 | — |
| C06 | nonpair_contribution | 剩余无单元素块的绝对值总和 ≤ O_k((1+H)^floor((k-1)/2)) | C01,C02,L04 |
| M01 | model_even_moment | sum_u G(u) = c(2m)V^m+O_m((1+H)^(m-1))，m≥1 | C04,C05,C06,L05 |
| M02 | model_odd_moment | |sum_u G(u)|=O_m((1+H)^m)，k=2m+1 | C06,L05 |
| M03 | truncated_even_moment | E_N S_P^(2m) = c(2m)V^m + O_m((1+H)^(m-1))+O_m(card(P)^(2m)/N) | M01,A04 |
| M04 | truncated_odd_moment | |E_N S_P^(2m+1)|=O_m((1+H)^m)+O_m(card(P)^(2m+1)/N) | M02,A04 |
| T01 | cutoff_asymptotics | z=N^(1/(2k))，H(P_z)=L_N+O_k(1), V(P_z)=L_N+O_k(1), card(P_z)^j/N→0 (1≤j≤k) | P02,P03 |
| T02 | large_prime_factor_bound | # {p∣n prime : p>z}≤2k，n∈I_N | B05 |
| T03 | centered_omega_truncation | |ω(n)-L_N-S_{P_z}(n)|≤C(k) eventually uniformly n∈I_N | T01,T02,B07 |
| T04 | truncated_absolute_moments | E_N |S_P|^j=O_k(L_N^(j/2))，0≤j<k | M03,T01,Cauchy–Schwarz |
| T05 | remove_truncation | |E_N(ω-L_N)^k - E_N S_P^k|=O_k(L_N^((k-1)/2))，k≥1 | T03,T04 |
| T06 | all_normalized_moments | ∀ k : ℕ, E_N U_N^k → c(k) | M03,M04,T01,T05,B01 |
| G01 | normal_moment_formula | 标准正态分布存在各阶绝对矩且 k 阶矩=c(k) | 已证明 Gaussian 结果或积分分部 |
| G02 | empirical_probability | 推前有限均匀概率分布 μ_N，积分等于 E_N | B01 |
| G03 | gaussian_moment_method | 各阶矩收敛至标准正态矩 ⇒ 弱收敛 | G01,已证明概率库或下文 Taylor 方案 |
| E01 | erdos_kac_weak | μ_N 弱收敛至标准正态 | T06,G01,G02,G03 |
| E02 | erdos_kac_nat_cdf | ∀t, E_N 1_{U_N≤t}→Φ(t) | E01,连续 CDF |
| E03 | erdos_kac_real_cdf | ∀t，原 Note 实数 x→∞ 的计数/x 版本 | E02 |

B06 是 Note 中的辅助引理，为保持文章对应关系而保留，但采用 A03 的修正后不再是最终 EK 的必要依赖。该独立节点可在不阻塞核心定理的情况下完成，并独立记录验证状态。

## 4. 关键节点的自然语言证明（实现规范）

### P02：Mertens

先搜索当前 Mathlib 是否已经有 prime reciprocal Mertens 估计。如果没有，按 Note 的 Euler 乘积路线补齐：

对 1<s≤2，log ζ(s)=sum_p p^(-s)+O(1)。高次项可用 sum_p p^(-2) 及几何级数统一估计。由 ζ(s)=(s-1)^(-1)+O(1)，取 s=1+1/log z (z 足够大)，得 sum_p p^(-s)=log log z+O(1)。

使用 Chebyshev 上界 π(t)≪t/log t（不需要完整素数定理），经 Abel 求和得到 sum_{p≤z} (log p)/p ≪ log z。
因 0≤1/p-1/p^s ≤ (log p)/(p log z)，小素数部分相差 O(1)。
还须控制尾项：sum_{p>z} p^(-s) ≪ s ∫_z^∞ t^(-s)/log t dt = s ∫_1^∞ e^(-u)/u du ≪1，换元 u=log t/log z。合并即结论。
现有已证库中如有等价的 Mertens 定理或更短的初等证明，允许复用，并记录来源与接口。

### A03：整除平均（修复原文）

令 Q 为元组 u 的不同素数集合，a_p≥1 为 p 的重数。
写
    f_p(n)^a = B_p + D_p X_p(n),
其中 B_p=(-1/p)^a, D_p=(1-1/p)^a-(-1/p)^a。
|B_p|≤1, |D_p|≤1（奇数 a 时用 t^a≤t 对 0≤t≤1）。
展开为 Q 的所有子集 T：
    prod_{p∈Q} f_p(n)^a_p =
      sum_{T⊆Q} c_T 1_{prod_{p∈T}p | n},
    c_T = prod_{p∈T}D_p prod_{p∈Q\T}B_p.
每项的平均主项由 B04 给出，误差 ≤|c_T|≤1。
求和得到总误差 ≤2^#Q。
主项 sum_T c_T/(prod_T p) = prod_{p∈Q}(B_p+D_p/p) = G(u)。
空集乘积为 1，空元组同样成立。
至此得 A04：对 k 元组求和，#Q≤k，总元组数为 card(P)^k。

### L02–L05：局部矩

g 是一个取值为 1-b 和 -b 的中心化 Bernoulli 变量的代数矩。只用代数即可：
g(p,1)=b(1-b)+(1-b)(-b)=0；
g(p,2)=b(1-b)。
a≥2 时 |g|≤b(1-b)^a+(1-b)b^a≤b(1-b)^2+(1-b)b²=v_p。
如果某个素数只出现一次，则 G 的乘积中出现 0，整项为 0。

### C01–C06：组合分拆与配对

推荐使用有限位置集合 Fin k 的纤维分拆，而不是不断操作整数质因数分解的指数。对元组 u，等价关系 i~j iff u_i=u_j，块对应不同素数，每个块有且仅有一个素数标号，且各块标号互异。
建立双射：元组 ↔ (位置集合的分拆, 块集合到 P 的注入标号)。数学上与原论文按不同素数和重数分类完全等价。

无单元块时，各块大小≥2，所以块数 s≤floor(k/2)。k=2m 且 s=m 时所有块大小为 2。
无序配对数 A_m 满足 A_0=1, A_{m+1}=(2m+1)A_m：选取一个固定位置和其搭档，剩余位置递归配对。必须显式实现固定位置/搭档/剩余集合的双射或复用已证计数引理，不能把递推作为假设。

令 J_m=sum_{q:Fin m↪P} prod_{i} v_{q(i)}。任一配对分拆给出同样的 J_m，通过任意块索引双射验证，所有配对贡献 A_m J_m。
忽略注入性后的求和为 V^m。重复元组至少有一对 i<j 满足 q_i=q_j。用非负性和并集上界，对每对固定位置，两者合并后求和为 (sum_p v_p²)V^(m-2)。因此得 C05。m=0,1 时无误差。sum v_p²≤sum_p p^-2 或 ≤H，第一种给出更强界，但第二种也足够。

每个其余无单元素块分拆的绝对贡献 ≤ sum_{q:块↪P} prod b_{q} ≤ H^s。固定 k 的分拆集合有限，若 k=2m，其余 s≤m-1；若 k=2m+1，则 s≤m。统一用 1+H 避免 H=0，得到 C06。这里可用有限分拆基数作为显式依赖于 k 的常数，不必证明 Bell 数公式。

### T01–T06：截断与完整矩

固定 k≥1，z_N=N^(1/(2k))。由 π(z)≤z，j≤k 时 card(P_z)^j/N≤N^-1/2；log log z_N=L_N-log(2k)，故 H,V=L_N+O_k(1)。若使用 floor z_N 作为 cutoff，证明集合相同，或单独建立 floor 后等价的渐近结果。

对 n≤N，大素因子乘积整除 n。若有 r 个 > z_N 的素因子，则 z_N^r≤n≤N，故 r≤2k；对 r=0 不需严格不等式。
于是 R_N(n)=ω(n)-L_N-S_P(n) 绝对值一致 O_k(1)。

对 0≤j<k，偶数 j 使用 M03 得 E_N|S_P|^j=O_k(L_N^(j/2))；奇数 j 使用 Cauchy–Schwarz：
    E_N|S_P|^j ≤ sqrt(E_N S_P^(j-1) · E_N S_P^(j+1)).
j+1≤k、两边偶数正好在同一个 cutoff 上可控。j=0 由 B01。
二项式展开，取绝对值并使用 R_N 有界：
    |E_N(ω-L_N)^k - E_N S_P^k|
      ≤ sum_{j<k} binom(k,j) C(k)^(k-j) E_N|S_P|^j
      = O_k(L_N^((k-1)/2)).
Lean 实现的 T04 先将绝对值除以 $\sqrt{L_N}$，再取满足 $j\le 2m\le k$ 的最小偶数 $2m$。非负数 $a$ 满足 $a^j\le 1+a^{2m}$，所以同一截断下的偶数阶矩界给出所需的低阶界。T05 直接调用 Mathlib 的幂差界与幂和上界，把逐项误差控制为常数乘以 $1+|S_P(n)|^{k-1}$，再用 T04 的最高低阶矩给出同一误差阶。

除以 L_N^(k/2) 后误差趋零。M03/M04 和 V/L_N→1 给出偶数阶 c(k)、奇数阶 0。k=0 由 E_N 1=1。注意 ∀固定 k，而非对随 N 增长的 k 一致。

### G01–G03：从矩到分布

先查 Mathlib：Gaussian 的矩、特征函数、Levy 连续性、CDF 弱收敛接口。确保所有调用来自已编译定理，不得自行假设。若有已证的适用矩方法定理直接使用；否则可采取专门针对标准正态的下面方案，仍然以矩收敛为输入。

高斯矩：奇数由对称性；偶数通过积分分部 M_{r+2}=(r+1) M_r，并验证边界项消失、积分可积，起始矩 M_0=1。

令 μ_N 为 U_N 在均匀 I_N 上的分布。各阶矩收敛。
对 t∈ℝ, m≥1，使用 e^(itx) 的 Taylor 截断至 2m-1 阶及余项界：
    |e^(itx) - sum_{j<2m} (itx)^j/j!| ≤ |tx|^(2m)/(2m)!.
这个界由沿实参数路径积分余项导出（注意复指数的模为 1），不能使用带 exp(|tx|) 的较弱界取代。
将余项分别在 μ_N 与标准正态分布上积分。固定 m，Taylor 多项式的积分因矩收敛而相互接近。故特征函数之差的 limsup 不超过
    2 |t|^(2m) c(2m)/(2m)! = 2 (t²/2)^m/m! →0.
得到特征函数逐点趋于标准正态特征函数，调用已验证的 Levy 连续性定理得到弱收敛，再由标准正态 CDF 连续得到 E02。
若当前库缺 Taylor 界、Levy 或 CDF 接口，须单独列为缺失节点并严格证明/引入已验证数学库。不能用未证公理绕过。

Lean 实现从 Mathlib 的高斯矩母函数 `exp(s²/2)` 及其一阶导数等式提取 `M_{r+2} = (r+1) M_r`。G03 直接对特征函数应用 Taylor 积分余项。Mathlib 给出特征函数的各阶导数积分表示，复指数模为一将第 `2m` 阶导数控制在 `2m` 阶绝对矩之下。积分余项的核给出同一因子 `|t|^(2m)/(2m)!`。对应实现见 [GaussianMoments.lean](ErdosKac/GaussianMoments.lean) 与 [MethodOfMoments.lean](ErdosKac/MethodOfMoments.lean)。

### E03：实数 x

N=floor x。N/x→1，L_N 与 L_x=log log x 的差趋于 0，sqrt(L_N/L_x)→1。
标准化表达式满足
    (ω(n)-L_x)/sqrt L_x = a_x U_N(n)+b_x,
其中 a_x=sqrt(L_N/L_x)→1 且最终正，b_x=(L_N-L_x)/sqrt L_x→0。
因此事件等价于 U_N≤(t-b_x)/a_x。用 t±ε 对阈值夹逼，E02 与 Φ 连续性给出极限，乘以 N/x 后即原始计数/x 形式。

## 5. 实现与验收顺序

第一轮：先建立工程和最终声明，选择已有 Mathlib 版本，记录依赖实际覆盖情况。P02、G03 是外部基础设施风险最高的节点，应最早搜索并试编译。只在开发阶段允许用 sorry 占位，未完成节点必须明确标记。

第二轮：完成 B01–B07、L01–L05、A01–A04，得到有实际校验意义的近似独立性定理。
第三轮：完成 C01–C06 和 M01–M04；优先保证任意固定 k 的结论，而不是先做 k=2,4 的数值例子。
第四轮：完成 P01–P03、T01–T06，取得全部阶矩收敛。
第五轮：完成 G01–G03、E01–E03，整体无 sorry 验证。
第六轮（非必需）：仅当 E03 已完全验证，考虑原论文的 uniform-in-k 强化。

工程约束：
- 每个节点以 theorem/lemma 声明，注释写 ID、数学公式、Note/原论文出处、修改说明。
- 先锁定语义正确的陈述再求证明。任何陈述变化必须记录原因和对后续目标的影响。
- 只搜索实际安装的 Mathlib 当前 checkout，禁止编造定理名。用 #check、example、lake env lean 文件逐步验证。最终执行 lake build。
- 建 PROGRESS.md，列 ID、状态（未开始/已有声明/暂有 sorry/编译成功且无 sorry/阻塞）、对应路径与依赖、最新错误。
- 编译成功但传递依赖含 sorryAx，不得标成最终完成；对关键节点执行 #print axioms。
- 使用独立版本提交记录阶段进展；不要覆盖既有用户文件。
- 验证报告应保存 Lean/Mathlib 版本、构建命令和实际退出状态、最终定理 #print axioms 输出、源码与自然语言对照、未证节点名单。
- 最终验收以 E03 无缺口、无非标准公理、无假设循环、语义与原定理一致为准；编译通过只是必要条件之一。任何未完成部分必须如实报告。

## 6. 第一轮可直接给 Codex 的提示词

你是 Lean 4 数学形式化 Agent。请在当前仓库中阅读本 Blueprint 和 ErdosKacTheorem_IntuitionanditsProof.tex、ErdosKac.pdf（只读第 1–5 节、原论文 Proposition 2/Theorem 1）。唯一必需目标是采用其固定阶矩方法无条件证明经典 EK 定理，不做扩展，不直接调用已有 EK 定理。

现在执行第一轮：检查 Lean/Lake 与 Mathlib 环境，选择并固定版本，初始化独立项目；查询实际 Mathlib 对素数倒数和 Mertens 估计、有限元组及分拆、Gaussian 矩、Levy 连续性和 CDF 弱收敛的支持，逐一用可运行的小 Lean 文件验证；按本 Blueprint 建立各模块中必要的定义以及最终声明 E02/E03，并确保声明能通过 elaboration。随后创建 PROGRESS.md 和 library_audit.md，清晰区分已存在并验证的依赖、需要自行证明的依赖、暂用 sorry 的声明、阻塞问题。不要虚报编译或证明成功，也不要修改原 Note 或引入新的公理。第一轮确认数学接口后，沿依赖顺序逐节点推进；每次先尝试已有定理，再补新的辅助引理，独立编译并记录实际结果。保持最终定理语义不变，不能通过削弱结论或添加未证假设来促成编译。持续推进到 E03 真正验证完成，若出现数学缺口先修复自然语言证明确认后再形式化。每完成阶段更新 PROGRESS.md。

## 7. 课程汇报最低交付与完整交付的区别

- 第一阶段可展示：原文错误修正、可编译的 A03/A04、确定的 Blueprint 和可复现编译记录。
- 中间阶段可展示：已验证的所有固定阶矩估计 T06；如果尚未完成概率桥接，明确 EK 本身尚未形式化完成。
- 完整交付：E03 通过全部验收，并提交完整证明仓库、依赖版本与自然语言证明对照。按照课程要求如实声明 AI 辅助使用情况。

## 6. Sieve extension

This extension follows revised course Note §6 and Granville–Soundararajan, Propositions 3–4. Put $b_p=h(p)/p$, $V=\sum_{p\in P}g(p)^2b_p(1-b_p)$, and $\mu=\sum_{p\in P}b_p$. For a squarefree modulus $d$ supported on $P$, $r_d$ is the observed divisibility count minus the sample size times $\prod_{p\mid d}b_p$.

| Node | Mathematical step | Lean |
| --- | --- | --- |
| S01 | Represent a multiset by an indexed sample. Expand products over subsets to group the discrepancy by squarefree modulus. | [Sieve](ErdosKac/Sieve.lean) |
| S02 | Use singleton cancellation in the model. The terms with only pairs give the even Gaussian coefficient. Count label collisions. | [Pairing](ErdosKac/Pairing.lean), [WeightedMoments](ErdosKac/WeightedMoments.lean) |
| S03–S04 | Bound the nonpair partitions by choosing two distinguished slots per block. Sum by the difference from a full pairing and bound the weighted even and odd moments. Set all weights to one for the unweighted result. | [PartitionCount](ErdosKac/PartitionCount.lean), [WeightedMoments](ErdosKac/WeightedMoments.lean), [SieveOddOrder](ErdosKac/SieveOddOrder.lean) |
| S06 | If $k^3\le\mu$, bound the arithmetic remainder by $e M^k\mu^k\sum_{d\in D_k}|r_d|$. In the uniform weighted range $k^3 M^2\le V$, the density bound implies $k^3\le\mu$. | [Sieve](ErdosKac/Sieve.lean) |
| A01–A02 (sieve extension) | Normalize each fixed-order moment. Transfer the limit using a bounded truncation difference and a variance ratio tending to one. | [SieveLimit](ErdosKac/SieveLimit.lean) |
| A03–A04 (sieve extension) | Count reduced polynomial roots, index by the input primes, and obtain the Gaussian moment from the explicit analytic hypotheses. The identity polynomial gives a divergent second moment under the original all-residue center and scale. | [SieveApplications](ErdosKac/SieveApplications.lean) |
