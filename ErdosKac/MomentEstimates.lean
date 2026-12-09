import ErdosKac.ArithmeticAverage
import ErdosKac.Pairing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosKac

open Finset
open scoped Classical

/-- M01. The fixed-order contribution from pairing with a lower-order remainder. -/
def ModelEvenMoment : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    |modelMoment P (2 * m) - gaussianMomentCoeff (2 * m) * varianceSum P ^ m| ≤
      C * (1 + primeHarmonic P) ^ (m - 1)

/-- M02. An odd-order nonzero tuple has at most m distinct primes. -/
def ModelOddMoment : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    |modelMoment P (2 * m + 1)| ≤ C * (1 + primeHarmonic P) ^ m

/-- M03. Fixed even order in GS Proposition 2, with the A04 counting error. -/
def TruncatedEvenMoment : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeSet) (N : ℕ), 0 < N →
    |average N (fun n ↦ truncated P n ^ (2 * m)) - gaussianMomentCoeff (2 * m) * varianceSum P ^ m|
      ≤ C * ((1 + primeHarmonic P) ^ (m - 1) + (P.primes.card : ℝ) ^ (2 * m) / N)

/-- M04. For odd order, there is no perfect-pairing term. -/
def TruncatedOddMoment : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeSet) (N : ℕ), 0 < N →
    |average N (fun n ↦ truncated P n ^ (2 * m + 1))|
      ≤ C * ((1 + primeHarmonic P) ^ m + (P.primes.card : ℝ) ^ (2 * m + 1) / N)

private theorem one_add_primeHarmonic_nonneg (P : PrimeSet) : 0 ≤ 1 + primeHarmonic P :=
  add_nonneg zero_le_one (sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem nonpair_moment_bound (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    |∑ u : PrimeTuple P k, if ∀ p ∈ support u, multiplicity u p = 2
      then 0 else tupleMean u| ≤ C * (1 + primeHarmonic P) ^ ((k - 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := nonpair_contribution_all k
  refine ⟨C, hC, fun P ↦ (abs_sum_le_sum_abs _ _).trans ?_⟩
  simpa only [apply_ite abs, abs_zero] using hbound P

/-- Each squared local variance costs at most one factor of the variance sum. -/
private theorem injective_weight_error (P : PrimeSet) (m : ℕ) :
    |injectiveWeight P m - varianceSum P ^ m| ≤
      (m.choose 2 : ℝ) * (1 + primeHarmonic P) ^ (m - 1) := by
  rw [abs_sub_comm]
  by_cases hsmall : m ≤ 1
  · rw [collision_difference_eq_zero P hsmall, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (one_add_primeHarmonic_nonneg P) _)
  have hlocal (p : ℕ) (hp : p ∈ P.primes) : 0 ≤ varianceWeight p ∧ varianceWeight p ≤ b p := by
    obtain ⟨habs, hb⟩ := local_moment_bound (P.isPrime p hp) (le_refl 2)
    exact ⟨(abs_nonneg _).trans habs, hb⟩
  have hvariance : 0 ≤ varianceSum P := sum_nonneg fun p hp ↦ (hlocal p hp).1
  have hvariance_le : varianceSum P ≤ primeHarmonic P := sum_le_sum fun p hp ↦ (hlocal p hp).2
  have hsquares : (∑ p ∈ P.primes, varianceWeight p ^ 2) ≤ varianceSum P := by
    refine sum_le_sum fun p hp ↦ ?_
    have hb : b p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (P.isPrime p hp).one_lt.le)
    rw [pow_two]
    exact mul_le_of_le_one_right (hlocal p hp).1 ((hlocal p hp).2.trans hb)
  obtain ⟨hcollision, hbound⟩ := collision_bound P m (by omega)
  rw [abs_of_nonneg hcollision]
  calc
    _ ≤ (m.choose 2 : ℝ) * (∑ p ∈ P.primes, varianceWeight p ^ 2) *
        varianceSum P ^ (m - 2) := hbound
    _ ≤ (m.choose 2 : ℝ) * varianceSum P * varianceSum P ^ (m - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _))
        (pow_nonneg hvariance _)
    _ = (m.choose 2 : ℝ) * varianceSum P ^ (m - 1) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      ring
    _ ≤ _ :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hvariance (hvariance_le.trans (by linarith)) _) (Nat.cast_nonneg _)

/-- M01. Perfect pairings give the even main term, as in GS (10)–(11). -/
theorem model_even_moment : ModelEvenMoment := by
  intro m hm
  obtain ⟨C, hC, hremainder⟩ := nonpair_moment_bound (2 * m)
  let c := gaussianMomentCoeff (2 * m)
  refine ⟨C + |c| * (m.choose 2 : ℝ), by positivity, fun P ↦ ?_⟩
  have hsplit : modelMoment P (2 * m) - c * injectiveWeight P m =
      ∑ u : PrimeTuple P (2 * m), if ∀ p ∈ support u, multiplicity u p = 2
        then 0 else tupleMean u := by
    rw [show c * injectiveWeight P m = _ from (paired_weighted_sum P m).symm,
      modelMoment, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ ↦ ?_
    by_cases h : ∀ p ∈ support u, multiplicity u p = 2
    · simp only [if_pos h, sub_self]
    · simp only [if_neg h, sub_zero]
  have hrest : |modelMoment P (2 * m) - c * injectiveWeight P m| ≤
      C * (1 + primeHarmonic P) ^ (m - 1) := by
    rw [hsplit]
    simpa only [show (2 * m - 1) / 2 = m - 1 by omega] using hremainder P
  have hpair : |c * injectiveWeight P m - c * varianceSum P ^ m| ≤
      (|c| * (m.choose 2 : ℝ)) * (1 + primeHarmonic P) ^ (m - 1) := by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (injective_weight_error P m) (abs_nonneg _)
  calc
    _ ≤ |modelMoment P (2 * m) - c * injectiveWeight P m| +
          |c * injectiveWeight P m - c * varianceSum P ^ m| := abs_sub_le _ _ _
    _ ≤ C * (1 + primeHarmonic P) ^ (m - 1) +
          (|c| * (m.choose 2 : ℝ)) * (1 + primeHarmonic P) ^ (m - 1) := add_le_add hrest hpair
    _ = _ := by rw [add_mul]

/-- M02. Odd order has no perfect pairings, so only the remainder contributes. -/
theorem model_odd_moment : ModelOddMoment := by
  intro m
  obtain ⟨C, hC, hbound⟩ := nonpair_moment_bound (2 * m + 1)
  refine ⟨C, hC, fun P ↦ ?_⟩
  have hno (u : PrimeTuple P (2 * m + 1)) : ¬ ∀ p ∈ support u, multiplicity u p = 2 := by
    intro hpair
    have heq := (no_singletons_card_le u (fun p hp ↦ (hpair p hp).ge)).2.mpr hpair
    omega
  simpa only [hno, if_false, show (2 * m + 1 - 1) / 2 = m by omega, modelMoment] using hbound P

/-- Transfer a fixed-order model bound to the arithmetic average using A04. -/
private theorem transfer_moment_bound (P : PrimeSet) (k N : ℕ) (hN : 0 < N)
    {target remainder C : ℝ} (hremainder : 0 ≤ remainder) (hC : 0 ≤ C)
    (hmodel : |modelMoment P k - target| ≤ C * remainder) :
    |average N (fun n ↦ truncated P n ^ k) - target| ≤
      (C + (2 : ℝ) ^ k) * (remainder + (P.primes.card : ℝ) ^ k / N) := by
  let countingError := (P.primes.card : ℝ) ^ k / N
  have hcount : 0 ≤ countingError := by dsimp [countingError]; positivity
  calc
    _ ≤ |average N (fun n ↦ truncated P n ^ k) - modelMoment P k| +
          |modelMoment P k - target| := abs_sub_le _ _ _
    _ ≤ (2 : ℝ) ^ k * countingError + C * remainder :=
      add_le_add (by simpa only [countingError, mul_div_assoc] using moment_model_comparison P k N hN)
        hmodel
    _ ≤ _ := by
      change (2 : ℝ) ^ k * countingError + C * remainder ≤ (C + 2 ^ k) * (remainder + countingError)
      nlinarith [mul_nonneg hC hcount, mul_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ k) hremainder]

/-- M03. The even estimate for the truncated arithmetic moments in GS Proposition 2. -/
theorem truncated_even_moment : TruncatedEvenMoment := by
  intro m hm
  obtain ⟨C, hC, hbound⟩ := model_even_moment m hm
  refine ⟨C + (2 : ℝ) ^ (2 * m), by positivity, fun P N hN ↦ ?_⟩
  exact transfer_moment_bound P (2 * m) N hN
    (pow_nonneg (one_add_primeHarmonic_nonneg P) _) hC.le (hbound P)

/-- M04. The odd estimate for the truncated arithmetic moments in GS Proposition 2. -/
theorem truncated_odd_moment : TruncatedOddMoment := by
  intro m
  obtain ⟨C, hC, hbound⟩ := model_odd_moment m
  refine ⟨C + (2 : ℝ) ^ (2 * m + 1), by positivity, fun P N hN ↦ ?_⟩
  simpa only [sub_zero] using transfer_moment_bound P (2 * m + 1) N hN (target := 0)
    (pow_nonneg (one_add_primeHarmonic_nonneg P) _) hC.le (by simpa only [sub_zero] using hbound P)

end ErdosKac
