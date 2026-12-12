# The Erdős–Kac theorem in Lean 4

[![Lean verification](https://github.com/Shuai-P-J/erdos-kac-lean/actions/workflows/lean.yml/badge.svg?branch=note-v2-sieve)](https://github.com/Shuai-P-J/erdos-kac-lean/actions/workflows/lean.yml)

This project formalizes the classical Erdős–Kac theorem using the fixed-order moment method of Granville and Soundararajan.

## Main theorem

Let $\omega(n)$ be the number of distinct prime divisors of the positive integer $n$, and let $\Phi$ be the cumulative distribution function of the standard normal distribution. For every $t\in\mathbb{R}$,

```math
\lim_{x\to+\infty}\frac{1}{x}\,
\left|\left\{1\le n\le\lfloor x\rfloor :
\frac{\omega(n)-\log\log x}{\sqrt{\log\log x}}\le t\right\}\right|
=\Phi(t).
```

The sample endpoint is $\lfloor x\rfloor$. The denominator, centering, and scaling use $x$ itself. The main declaration is [`ErdosKac.erdos_kac_real_cdf`](ErdosKac/Main.lean#L135), available after `import ErdosKac`.

| Result | Lean declaration |
| --- | --- |
| Real endpoint CDF limit | [`ErdosKac.erdos_kac_real_cdf`](ErdosKac/Main.lean#L135) |
| Natural endpoint CDF limit | [`ErdosKac.erdos_kac_nat_cdf`](ErdosKac/Main.lean#L49) |
| Weak convergence of the empirical laws | [`ErdosKac.erdos_kac_weak`](ErdosKac/Main.lean#L30) |
| Convergence of every fixed normalized moment | [`ErdosKac.all_normalized_moments`](ErdosKac/Truncation.lean#L407) |
| Gaussian method of moments | [`ErdosKac.gaussian_moment_method`](ErdosKac/MethodOfMoments.lean#L208) |

## Proof route and project structure

The [proof blueprint](EK_Lean_Blueprint.md) gives the natural-language argument and node identifiers used in the Lean source. The table follows the main dependencies in the proof. The classical limit proof uses each fixed moment order $k$. The sieve extension below treats uniform moment estimates separately.

| Blueprint | Mathematical step | Source |
| --- | --- | --- |
| B01–B07, P01–P03 | Count on the positive integer sample and use the Mertens estimate for the mean and variance scales. | [`Basic.lean`](ErdosKac/Basic.lean), [`Indicators.lean`](ErdosKac/Indicators.lean), [`PrimeEstimates.lean`](ErdosKac/PrimeEstimates.lean) |
| L01–L05, A01–A04 | Expand powers of $\sum_{p\le z}(1_{p\mid n}-1/p)$ into ordered prime tuples. A subset expansion of a product supported on $s$ distinct primes bounds its counting error by $2^s$. A prime appearing just once makes the model contribution zero. | [`LocalMoments.lean`](ErdosKac/LocalMoments.lean), [`ArithmeticAverage.lean`](ErdosKac/ArithmeticAverage.lean) |
| C01–C06, M01–M04 | Group equal prime labels by partitions of tuple positions. For order $2m$, complete pairings produce $(2m)!/(2^m m!)$ and the leading power of the variance sum. Bound collisions and the terms with fewer blocks. Odd orders have only lower-order terms. | [`Partitions.lean`](ErdosKac/Partitions.lean), [`Pairing.lean`](ErdosKac/Pairing.lean), [`MomentEstimates.lean`](ErdosKac/MomentEstimates.lean) |
| T01–T06 | At fixed positive order $k$, use $z=N^{1/(2k)}$. Compare the full and truncated moments using the bound on the number of omitted prime factors and lower absolute moments. | [`Truncation.lean`](ErdosKac/Truncation.lean) |
| G01–G03, E01–E03 | Compute Gaussian moments from its moment-generating function. Use a Taylor remainder for characteristic functions and Lévy's continuity theorem, then pass to distribution functions and handle the real endpoint. | [`GaussianMoments.lean`](ErdosKac/GaussianMoments.lean), [`MethodOfMoments.lean`](ErdosKac/MethodOfMoments.lean), [`Main.lean`](ErdosKac/Main.lean) |

[`Checks/`](Checks) contains executable Lean checks for the mathematical statement, axiom dependencies, and Mathlib interfaces used in the project. [`PROGRESS.md`](PROGRESS.md) records the 41 verified blueprint nodes. [`LIBRARY_AUDIT.md`](LIBRARY_AUDIT.md) documents reused results and their provenance.

## Sieve extension

The [extension blueprint](EK_Lean_Blueprint.md#6-sieve-extension) maps the revised note's Section 6 to the Lean declarations. The sieve model allows repeated sample values, arbitrary prime densities in $[0,1]$, and real weights of modulus at most $M$. For $k>0$ the uniform estimates apply in the range $k^3 M^2\le V$, where $V$ is the model variance.

| Result | Lean declaration |
| --- | --- |
| Arithmetic discrepancy for squarefree moduli | [`ErdosKac.Sieve.moment_comparison_uniform`](ErdosKac/Sieve.lean) |
| Weighted even moment and unweighted specialization | [`weighted_even_uniform`, `unweighted_even_uniform`](ErdosKac/WeightedMoments.lean) |
| Weighted odd moment in the paper's Gamma normalization | [`weighted_odd_uniform_gamma`](ErdosKac/SieveOddOrder.lean) |
| Fixed-order limit and transfer from truncated moments | [`normalized_sieve_moment`, `halberstam_moment_from_sieve`](ErdosKac/SieveLimit.lean) |
| Polynomial values at primes using reduced root densities | [`polynomial_prime_gaussian_moment`](ErdosKac/SieveApplications.lean) |
| Divergent second moment for the identity polynomial under the all-residue normalization | [`identity_polynomial_second_moment_diverges`](ErdosKac/SieveApplications.lean) |

The polynomial application proves the Gaussian moment limit from explicit hypotheses on sieve discrepancy, variance, and truncation. A derivation of the required prime-counting error from GRH remains an analytic input to this application. The classical Erdős–Kac theorem has an unconditional proof.

## Build and verify

Install Git and [Lean through elan](https://lean-lang.org/install/). The committed toolchain and Lake manifest pin Lean 4.33.1 and the Mathlib dependency graph. Run these commands from a fresh clone:

```sh
git clone --branch note-v2-sieve https://github.com/Shuai-P-J/erdos-kac-lean.git
cd erdos-kac-lean
lake exe cache get
lake build --wfail
lake env lean Checks/LibraryAudit.lean
lake env lean Checks/Project.lean
```

`lake exe cache get` fetches precompiled Mathlib dependencies. Lake builds the project's proof modules from source in the fresh clone. `--wfail` turns build warnings, including Lean's warning for a declaration that uses `sorry`, into failures. `Checks/Project.lean` checks the fully expanded real-endpoint statement and checks the transitive axioms of the classical theorem and the sieve extension against the three standard Lean axioms. It reports:

```text
'ErdosKac.erdos_kac_real_cdf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

[GitHub Actions](https://github.com/Shuai-P-J/erdos-kac-lean/actions/workflows/lean.yml) runs these checks on a GitHub-hosted Linux runner using the official [lean-action](https://github.com/leanprover/lean-action). For an additional local kernel replay of the final module, run `lake env leanchecker ErdosKac.Main` after building.

## References and attribution

- Andrew Granville and K. Soundararajan, *Sieving and the Erdős–Kac Theorem*, Theorem 1 and Propositions 2–4. [arXiv:math/0606039](https://arxiv.org/abs/math/0606039)
- Jinghang Chen, Yuce Liu, and Dachuan Huang, *The Erdős–Kac Theorem: Intuition and its proof*, §§1–6. Course note.
- [Lean](https://lean-lang.org/) and [Mathlib](https://github.com/leanprover-community/mathlib4). The exact dependencies are recorded in [`lake-manifest.json`](lake-manifest.json).
- The auxiliary Mertens proof in [`ErdosKac/Mertens.lean`](ErdosKac/Mertens.lean) adapts work by Runming He. The source revision, modifications, and retained license are listed in [`NOTICE`](NOTICE) and the [library audit](LIBRARY_AUDIT.md).

## AI assistance

OpenAI ChatGPT and Codex assisted with proof planning, Lean implementation and debugging, dependency searches, and publication materials. The Lean source, the expanded statement check, and reproducible build and axiom checks are the evidence for the formal result. The references identify the mathematical sources and reused third-party code.

## License

The project is distributed under the [Apache License 2.0](LICENSE). See [`NOTICE`](NOTICE) and [`LICENSES/`](LICENSES) for the attribution and retained license of the adapted Mertens proof.
