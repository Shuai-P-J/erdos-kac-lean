import ErdosKac.Indicators
import ErdosKac.Mertens
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ErdosKac
open Filter

/-- P01. The prime sum is bounded by the convergent reciprocal-square series. -/
theorem prime_square_sum_bounded :
    ∃ C : ℝ, ∀ z : ℝ, ∑ p ∈ (primesUpTo z).primes, b p ^ 2 ≤ C := by
  have hs : Summable (fun n : ℕ ↦ b n ^ 2) := by
    simpa only [b, inv_pow] using
      (Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ)))
  exact ⟨∑' n : ℕ, b n ^ 2, fun z ↦
    hs.sum_le_tsum (primesUpTo z).primes (fun _ _ ↦ sq_nonneg _)⟩

/-- P02. The weak Mertens estimate at a real cutoff required in Note §3. -/
def MertensEstimate : Prop :=
  Asymptotics.IsBigO atTop (fun z ↦ primeHarmonic (primesUpTo z) - logLog z) (fun _ ↦ (1 : ℝ))

/-- P02. Apply the bounded prime reciprocal estimate at the real cutoff. -/
theorem mertens_prime_reciprocals : MertensEstimate := by
  obtain ⟨C, hC⟩ := Mertens.mertens_second
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  simpa only [primeHarmonic, primesUpTo, Nat.primesLE, Nat.primesBelow, b, logLog, one_div,
    Real.norm_eq_abs, abs_one, mul_one] using hC z hz

/-- The sum of variances differs from the reciprocal sum by the sum of squares. -/
theorem varianceSum_eq_primeHarmonic_sub_squares (P : PrimeSet) :
    varianceSum P = primeHarmonic P - ∑ p ∈ P.primes, b p ^ 2 := by
  simp only [varianceSum, primeHarmonic, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ ↦ by unfold varianceWeight; ring)

/-- P03. Replacement of the reciprocal sum by the sum of local variances. -/
theorem prime_variance_estimate :
  Asymptotics.IsBigO atTop (fun z ↦ varianceSum (primesUpTo z) - logLog z) (fun _ ↦ (1 : ℝ)) ∧
    Tendsto (fun z ↦ varianceSum (primesUpTo z)) atTop atTop := by
  obtain ⟨C, hC⟩ := prime_square_sum_bounded
  have hsq : Asymptotics.IsBigO atTop (fun z : ℝ ↦ ∑ p ∈ (primesUpTo z).primes, b p ^ 2)
      (fun _ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun z ↦ ?_⟩
    have hnonneg : 0 ≤ ∑ p ∈ (primesUpTo z).primes, b p ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_one, mul_one] using hC z
  have hv : Asymptotics.IsBigO atTop (fun z ↦ varianceSum (primesUpTo z) - logLog z)
      (fun _ ↦ (1 : ℝ)) := by
    refine (Asymptotics.IsBigO.sub mertens_prime_reciprocals hsq).congr_left fun z ↦ ?_
    rw [varianceSum_eq_primeHarmonic_sub_squares]
    ring
  refine ⟨hv, tendsto_atTop.mpr fun B ↦ ?_⟩
  obtain ⟨D, hD⟩ := Asymptotics.isBigO_iff.mp hv
  have hlog : Tendsto logLog atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hD, hlog.eventually_ge_atTop (B + D)] with z hz hB
  simp only [Real.norm_eq_abs, abs_one, mul_one] at hz
  linarith [(abs_le.mp hz).1]

end ErdosKac
