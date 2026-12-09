import ErdosKac.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

namespace ErdosKac
open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable def standardNormal : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

/-- G01. Absolute moments exist and the signed moments have the pairing coefficients. -/
def GaussianMomentFormula : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) ∧
    (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) = gaussianMomentCoeff k

private theorem gaussian_coeff_step (n : ℕ) :
    gaussianMomentCoeff (n + 2) = (n + 1 : ℕ) * gaussianMomentCoeff n := by
  by_cases hn : Even n
  · obtain ⟨m, rfl⟩ := hn
    rw [show m + m = 2 * m by omega, show 2 * m + 2 = 2 * (m + 1) by omega]
    simp only [gaussianMomentCoeff, if_pos (even_two_mul _),
      show 2 * m / 2 = m by omega, show 2 * (m + 1) / 2 = m + 1 by omega]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ (2 * m + 1),
      Nat.factorial_succ (2 * m), Nat.factorial_succ m, pow_succ]
    push_cast
    field_simp
    ring
  · have hnext : ¬ Even (n + 2) := by
      rintro ⟨j, hj⟩
      exact hn ⟨j - 1, by omega⟩
    simp [gaussianMomentCoeff, hn, hnext]

private theorem deriv_gaussian_mgf :
    deriv (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) = fun t ↦ t * Real.exp (t ^ 2 / 2) := by
  ext t
  rw [_root_.deriv_exp (by fun_prop), deriv_div_const, deriv_fun_pow (by fun_prop)]
  simp [deriv_id'']
  ring

private theorem gaussian_mgf_deriv_step (n : ℕ) :
    iteratedDeriv (n + 2) (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 =
      (n + 1 : ℕ) * iteratedDeriv n (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega, iteratedDeriv_succ', deriv_gaussian_mgf,
    iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  rw [sum_eq_single 1]
  · simp [iteratedDeriv_fun_id_zero]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private theorem gaussian_mgf_deriv_zero (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (t ^ 2 / 2)) 0 = gaussianMomentCoeff n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [gaussianMomentCoeff]
  | one => simp [iteratedDeriv_one, deriv_gaussian_mgf, gaussianMomentCoeff]
  | more n hn _ => rw [gaussian_mgf_deriv_step, hn, gaussian_coeff_step]

/-- G01. The derivatives of the standard Gaussian mgf give the fixed-order pairing moments. -/
theorem normal_moment_formula : GaussianMomentFormula := by
  intro k
  constructor
  · simpa only [id_eq, Real.norm_eq_abs] using
      (memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)).integrable_norm_pow'
  · have h := iteratedDeriv_mgf_zero (X := (id : ℝ → ℝ)) (μ := gaussianReal 0 1) (by simp) k
    rw [mgf_id_gaussianReal] at h
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add] at h
    exact h.symm.trans (gaussian_mgf_deriv_zero k)

end ErdosKac
