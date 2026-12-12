import ErdosKac.WeightedMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

namespace ErdosKac.Sieve

open scoped Classical

/-- The positive coefficient from the paper for order 2m+1. The Gaussian moment
itself is zero at odd orders. -/
noncomputable def oddPaperCoeff (m : ℕ) : ℝ :=
  ((2 * m + 1).factorial : ℝ) /
    ((2 : ℝ) ^ m * Real.sqrt 2 * Real.Gamma ((m : ℝ) + 3 / 2))

private theorem odd_coefficient_comparison (m : ℕ) :
    gaussianMomentCoeff (2 * m) * ((2 * m + 1 : ℕ) : ℝ) ≤
      oddPaperCoeff m * (2 * Real.sqrt ((2 * m + 1 : ℕ) : ℝ)) := by
  let K : ℝ := (2 * m + 1 : ℕ)
  let E : ℝ := (2 : ℝ) ^ m * (m.factorial : ℝ)
  let G := Real.Gamma ((m : ℝ) + 3 / 2)
  let D : ℝ := (2 : ℝ) ^ m * Real.sqrt 2 * G
  have hF : 0 ≤ (m.factorial : ℝ) := by positivity
  have hG : 0 < G := by unfold G; exact Real.Gamma_pos_of_pos (by positivity)
  have hE : 0 < E := by unfold E; positivity
  have hD : 0 < D := by unfold D; positivity
  have hg := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := (m : ℝ) + 1) (t := ((m + 1 : ℕ) : ℝ) + 1) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num)
  have harg :
      (1 / 2 : ℝ) * ((m : ℝ) + 1) + (1 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) + 1) =
        (m : ℝ) + 3 / 2 := by push_cast; ring
  rw [harg, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Nat.factorial_succ, Nat.cast_mul,
    Real.sqrt_mul (by positivity : 0 ≤ ((m + 1 : ℕ) : ℝ))] at hg
  have hGle : G ≤ (m.factorial : ℝ) * Real.sqrt K := by
    calc
      _ ≤ Real.sqrt (m.factorial : ℝ) *
          (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ)) := hg
      _ = (m.factorial : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
        rw [show Real.sqrt (m.factorial : ℝ) *
            (Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ)) =
          Real.sqrt (m.factorial : ℝ) * Real.sqrt (m.factorial : ℝ) *
            Real.sqrt ((m + 1 : ℕ) : ℝ) by ring, Real.mul_self_sqrt hF]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
        unfold K; exact_mod_cast (show m + 1 ≤ 2 * m + 1 by omega))) hF
  have hsqrt : Real.sqrt 2 ≤ (2 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hDle : D ≤ E * (2 * Real.sqrt K) := by
    calc
      _ ≤ (2 : ℝ) ^ m * 2 * ((m.factorial : ℝ) * Real.sqrt K) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (by positivity)) hGle hG.le (by positivity)
      _ = _ := by unfold E; ring
  rw [gaussianMomentCoeff, if_pos (even_two_mul m), show 2 * m / 2 = m by omega]
  change ((2 * m).factorial : ℝ) / E * K ≤
    ((2 * m + 1).factorial : ℝ) / D * (2 * Real.sqrt K)
  rw [div_mul_eq_mul_div ((2 * m + 1).factorial : ℝ) D, le_div_iff₀ hD]
  calc
    _ ≤ (((2 * m).factorial : ℝ) / E * K) * (E * (2 * Real.sqrt K)) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = _ := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      change _ = K * ((2 * m).factorial : ℝ) * (2 * Real.sqrt K)
      field_simp [hE.ne']

/-- Odd-order sieve estimate in the paper's normalization, with explicit constants.
The factor k * sqrt k is k to the power 3/2. -/
theorem weighted_odd_uniform_gamma {P : PrimeSet} (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ)
    {M : ℝ} (hM : 0 < M) (hg : ∀ p, |g p| ≤ M)
    (hv : ((2 * m + 1 : ℕ) : ℝ) ^ 3 * M ^ 2 ≤ modelVariance S g) :
    |momentSum S g (2 * m + 1)| ≤
      S.size * (4 * oddPaperCoeff m * ((2 * m + 1 : ℕ) : ℝ) *
        Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * M * modelVariance S g ^ m) +
      Real.exp 1 * M ^ (2 * m + 1) * mass S ^ (2 * m + 1) * errorSum S (2 * m + 1) := by
  let K : ℝ := (2 * m + 1 : ℕ)
  have hV := modelVariance_nonneg S g
  have h := odd_coefficient_comparison m
  refine (weighted_odd_uniform S g m hM hg hv).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg S.size)
  calc
    _ = (gaussianMomentCoeff (2 * m) * K) * (2 * K * M * modelVariance S g ^ m) := by
      change 2 * gaussianMomentCoeff (2 * m) * K ^ 2 * M * modelVariance S g ^ m = _
      ring
    _ ≤ (oddPaperCoeff m * (2 * Real.sqrt K)) * (2 * K * M * modelVariance S g ^ m) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      change _ = 4 * oddPaperCoeff m * K * Real.sqrt K * M * modelVariance S g ^ m
      ring

end ErdosKac.Sieve
