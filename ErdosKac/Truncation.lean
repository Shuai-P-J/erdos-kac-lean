import ErdosKac.PrimeEstimates
import ErdosKac.MomentEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace ErdosKac
open Filter Topology

/-- T01. Blueprint §4 replaces the GS cutoff by a smaller one for fixed positive k. -/
noncomputable def cutoff (N k : ℕ) : ℝ := (N : ℝ) ^ (2 * (k : ℝ))⁻¹

/-- T01. The reciprocal and variance sums track L_N and the counting error tends to zero. -/
def CutoffAsymptotics : Prop :=
  ∀ k : ℕ, 0 < k →
    Asymptotics.IsBigO atTop (fun N : ℕ ↦ primeHarmonic (primesUpTo (cutoff N k)) - logLog N)
      (fun _ ↦ (1 : ℝ)) ∧
    Asymptotics.IsBigO atTop (fun N : ℕ ↦ varianceSum (primesUpTo (cutoff N k)) - logLog N)
      (fun _ ↦ (1 : ℝ)) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k →
      Tendsto (fun N : ℕ ↦ ((primesUpTo (cutoff N k)).primes.card : ℝ) ^ j / N) atTop (𝓝 0)

/-- T02. The count of omitted primes is uniformly bounded for fixed positive k. -/
def LargePrimeFactorBound : Prop :=
  ∀ (k N : ℕ), 0 < k → ∀ n ∈ sample N, largePrimeCount (cutoff N k) n ≤ 2 * k

/-- T03. The discarded term is bounded uniformly over the positive sample. -/
def CenteredOmegaTruncation : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ n ∈ sample N,
    |(omega n - logLog N) - truncated (primesUpTo (cutoff N k)) n| ≤ C

/-- T04. Control lower absolute moments using even moments on the same cutoff. -/
def TruncatedAbsoluteMoments : Prop :=
  ∀ k j : ℕ, j < k →
    Asymptotics.IsBigO atTop
      (fun N : ℕ ↦ average N (fun n ↦ |truncated (primesUpTo (cutoff N k)) n| ^ j))
      (fun N : ℕ ↦ logLog N ^ ((j : ℝ) / 2))

/-- T05. Binomial expansion bounds the effect of the omitted primes and centering. -/
def RemoveTruncation : Prop :=
  ∀ k : ℕ, 0 < k → Asymptotics.IsBigO atTop
    (fun N : ℕ ↦ average N (fun n ↦ ((omega n : ℝ) - logLog N) ^ k) -
      average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ k))
    (fun N : ℕ ↦ logLog N ^ (((k : ℝ) - 1) / 2))

/-- T06. Fixed-order moment convergence for all orders including zero, Note §2. -/
def MomentLimits : Prop :=
  ∀ k : ℕ, Tendsto (fun N ↦ empiricalMoment N k) atTop (𝓝 (gaussianMomentCoeff k))

end ErdosKac
