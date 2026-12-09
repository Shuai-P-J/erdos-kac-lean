import ErdosKac.GaussianMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosKac
open Filter Finset Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Nat ComplexConjugate

/-- G02. The empty index is given an arbitrary probability law, irrelevant at infinity. -/
noncomputable def empiricalLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  if h : 0 < N then
    let hs : (sample N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
    let p := (PMF.uniformOfFinset (sample N) hs).map (normalized N)
    ⟨p.toMeasure, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

def EmpiricalMomentIdentity : Prop :=
  ∀ N k : ℕ, 0 < N → (∫ x : ℝ, x ^ k ∂(empiricalLaw N : Measure ℝ)) = empiricalMoment N k

/-- G03. The method of moments with the standard Gaussian as its unique target. -/
def GaussianMomentCriterion : Prop :=
  ∀ μ : ℕ → ProbabilityMeasure ℝ,
    (∀ N k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ N : Measure ℝ)) →
    (∀ k : ℕ, Tendsto (fun N ↦ ∫ x : ℝ, x ^ k ∂(μ N : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)))) →
    Tendsto μ atTop (𝓝 standardNormal)

theorem empiricalLaw_measure (N : ℕ) (hN : 0 < N) :
    (empiricalLaw N : Measure ℝ) =
      (PMF.uniformOfFinset (sample N) ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩).toMeasure.map
        (normalized N) := by
  simpa [empiricalLaw, hN] using
    (PMF.toMeasure_map (normalized N)
      (PMF.uniformOfFinset (sample N) ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩)
      (Measurable.of_discrete : Measurable (normalized N))).symm

private theorem integrable_uniform_sample {N : ℕ} (hs : (sample N).Nonempty) (f : ℕ → ℝ) :
    Integrable f (PMF.uniformOfFinset (sample N) hs).toMeasure := by
  let p := PMF.uniformOfFinset (sample N) hs
  have h : IntegrableOn f (sample N : Set ℕ) p.toMeasure := IntegrableOn.finset
  have hs' : p.support = (sample N : Set ℕ) := PMF.support_uniformOfFinset hs
  rwa [IntegrableOn, ← hs', PMF.restrict_toMeasure_support] at h

theorem integrable_pow_empiricalLaw (N k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (empiricalLaw N : Measure ℝ) := by
  by_cases hN : 0 < N
  · rw [empiricalLaw_measure N hN]
    exact (integrable_map_measure (by fun_prop) (Measurable.of_discrete.aemeasurable)).2
      (integrable_uniform_sample _ _)
  · simpa [empiricalLaw, hN] using
      (integrable_dirac (a := (0 : ℝ)) (f := fun x : ℝ ↦ x ^ k) (by simp))

private theorem integral_uniform_sample {N : ℕ} (hs : (sample N).Nonempty) (f : ℕ → ℝ) :
    (∫ n, f n ∂(PMF.uniformOfFinset (sample N) hs).toMeasure) = average N f := by
  rw [PMF.integral_eq_tsum _ _ (integrable_uniform_sample hs f),
    tsum_eq_sum (s := sample N)]
  · calc
      _ = ∑ n ∈ sample N, f n / N := by
        refine sum_congr rfl fun n hn ↦ ?_
        simp [PMF.uniformOfFinset_apply_of_mem hs hn, div_eq_mul_inv, mul_comm]
      _ = _ := (sum_div _ _ _).symm
  · intro n hn
    simp [PMF.uniformOfFinset_apply_of_notMem hs hn]

/-- G02. Each integral against the pushed-forward uniform law is the corresponding sample moment. -/
theorem empirical_moment_identity : EmpiricalMomentIdentity := by
  intro N k hN
  rw [empiricalLaw_measure N hN, integral_map (Measurable.of_discrete.aemeasurable) (by fun_prop)]
  exact integral_uniform_sample _ _

private theorem memLp_id_of_integrable_powers {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ j : ℕ, Integrable (fun x : ℝ ↦ x ^ j) μ) (n : ℕ) : MemLp id n μ := by
  by_cases hn : n = 0
  · subst n
    simp [memLp_zero_iff_aestronglyMeasurable, aestronglyMeasurable_id]
  · apply (integrable_norm_rpow_iff (f := (id : ℝ → ℝ)) (by fun_prop)
      (by exact_mod_cast hn) (by simp)).1
    simpa only [ENNReal.toReal_natCast, id_eq, Real.rpow_natCast, Real.norm_eq_abs, abs_pow] using
      (h n).abs

private noncomputable def charPolynomial (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (n + 1), (j.factorial : ℂ)⁻¹ * (t * Complex.I) ^ j *
    Complex.ofReal (∫ x : ℝ, x ^ j ∂μ)

private theorem norm_iteratedDeriv_charFun_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} (h : MemLp id n μ) (t : ℝ) :
    ‖iteratedDeriv n (charFun μ) t‖ ≤ ∫ x : ℝ, |x| ^ n ∂μ := by
  rw [iteratedDeriv_charFun h, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext x
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Sharp Taylor remainder for the characteristic function on a positive interval. -/
private theorem charFun_remainder {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ j : ℕ, MemLp id j μ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖charFun μ t - charPolynomial μ n t‖ ≤
      (t ^ (n + 1) / (n + 1).factorial) * ∫ x : ℝ, |x| ^ (n + 1) ∂μ := by
  have hcd := contDiff_charFun (h (n + 1))
  have hwithin (j : ℕ) (hj : j ≤ n + 1) (s : ℝ) (hs : s ∈ Icc 0 t) :
      iteratedDerivWithin j (charFun μ) (Icc 0 t) s = iteratedDeriv j (charFun μ) s :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      (hcd.contDiffAt.of_le (by exact_mod_cast hj)) hs
  have hpoly : taylorWithinEval (charFun μ) n (Icc 0 t) 0 t = charPolynomial μ n t := by
    rw [charPolynomial, ← taylorWithinEval_charFun_zero (h n)]
    simp only [taylor_within_apply, iteratedDerivWithin_univ]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hwithin j (by have := mem_range.mp hj; omega) 0 (left_mem_Icc.mpr ht.le)]
  have hr := taylor_integral_remainder (f := charFun μ) (x₀ := 0) (x := t) (n := n)
    (by simpa only [uIcc_of_le ht.le] using hcd.contDiffOn)
  simp only [uIcc_of_le ht.le] at hr
  let w (s : ℝ) := (t - s) ^ n / (n.factorial : ℝ)
  let C := ∫ x : ℝ, |x| ^ (n + 1) ∂μ
  have hcongr : (∫ s in 0..t, w s • iteratedDerivWithin (n + 1) (charFun μ) (Icc 0 t) s) =
      ∫ s in 0..t, w s • iteratedDeriv (n + 1) (charFun μ) s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.le] at hs
    simp only [hwithin _ le_rfl _ hs]
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hderiv := hcd.continuous_iteratedDeriv' (n + 1)
  have hleft : Continuous (fun s ↦ ‖w s • iteratedDeriv (n + 1) (charFun μ) s‖) :=
    (hw.smul hderiv).norm
  rw [← hpoly, hr, hcongr]
  calc
    _ ≤ ∫ s in 0..t, ‖w s • iteratedDeriv (n + 1) (charFun μ) s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.le
    _ ≤ ∫ s in 0..t, w s * C := by
      refine intervalIntegral.integral_mono_on ht.le (hleft.intervalIntegrable _ _)
        ((hw.mul continuous_const).intervalIntegrable _ _) fun s hs ↦ ?_
      have hws : 0 ≤ w s :=
        div_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _) (Nat.cast_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hws]
      exact mul_le_mul_of_nonneg_left (norm_iteratedDeriv_charFun_le (h (n + 1)) s) hws
    _ = _ := by
      rw [intervalIntegral.integral_mul_const]
      dsimp only [w, C]
      rw [intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ n), sub_self, sub_zero,
        integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div, Nat.factorial_succ]
      push_cast
      ring

private theorem gaussian_remainder_coeff (t : ℝ) (m : ℕ) :
    (t ^ (2 * m) / ((2 * m).factorial : ℝ)) * gaussianMomentCoeff (2 * m) =
      (t ^ 2 / 2) ^ m / m.factorial := by
  rw [gaussianMomentCoeff, if_pos (even_two_mul m), show 2 * m / 2 = m by omega, pow_mul, div_pow]
  have h₁ : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  have h₂ : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

private theorem tendsto_charPolynomial {μ : ℕ → ProbabilityMeasure ℝ}
    (hmom : ∀ j : ℕ, Tendsto (fun N ↦ ∫ x : ℝ, x ^ j ∂(μ N : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ j ∂(gaussianReal 0 1)))) (n : ℕ) (t : ℝ) :
    Tendsto (fun N ↦ charPolynomial (μ N : Measure ℝ) n t) atTop
      (𝓝 (charPolynomial (gaussianReal 0 1) n t)) := by
  unfold charPolynomial
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp (hmom j)).const_mul _

private theorem tendsto_charFun_pos {μ : ℕ → ProbabilityMeasure ℝ}
    (hint : ∀ N j : ℕ, MemLp id j (μ N : Measure ℝ))
    (hmom : ∀ j : ℕ, Tendsto (fun N ↦ ∫ x : ℝ, x ^ j ∂(μ N : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ j ∂(gaussianReal 0 1)))) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N ↦ charFun (μ N : Measure ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 1) t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm, htail⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((FloorSemiring.tendsto_pow_div_factorial_atTop (t ^ 2 / 2)).eventually
      (gt_mem_nhds (by linarith : 0 < ε / 4)))).exists
  let n := 2 * m - 1
  have hn : n + 1 = 2 * m := by dsimp [n]; omega
  let K := t ^ (2 * m) / ((2 * m).factorial : ℝ)
  have hterm : K * (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) < ε / 4 := by
    rw [(normal_moment_formula (2 * m)).2]
    exact (gaussian_remainder_coeff t m).trans_lt htail
  have hsmall := ((hmom (2 * m)).const_mul K).eventually
    (gt_mem_nhds (show K * (∫ x : ℝ, x ^ (2 * m) ∂(gaussianReal 0 1)) < ε / 4 from hterm))
  have hclose := Metric.tendsto_nhds.mp (tendsto_charPolynomial hmom n t) (ε / 4) (by linarith)
  filter_upwards [hsmall, hclose] with N hN hpoly
  have hμ := charFun_remainder (hint N) n ht
  have hg := charFun_remainder
    (fun j ↦ memLp_id_gaussianReal' (μ := 0) (v := 1) (j : ℝ≥0∞) (by simp)) n ht
  simp only [hn, (even_two_mul m).pow_abs] at hμ hg
  rw [dist_eq_norm] at hpoly ⊢
  calc
    _ ≤ ‖charFun (μ N : Measure ℝ) t - charPolynomial (μ N : Measure ℝ) n t‖ +
        ‖charPolynomial (μ N : Measure ℝ) n t - charPolynomial (gaussianReal 0 1) n t‖ +
        ‖charPolynomial (gaussianReal 0 1) n t - charFun (gaussianReal 0 1) t‖ :=
      (norm_sub_le_norm_sub_add_norm_sub ..).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub ..) le_rfl)
    _ < ε := by
      rw [norm_sub_rev (charPolynomial (gaussianReal 0 1) n t)]
      exact lt_of_le_of_lt (add_le_add (add_le_add hμ hpoly.le) hg)
        (by dsimp [K] at hN hterm; linarith)

/-- G03. Moment convergence to the standard Gaussian implies weak convergence. -/
theorem gaussian_moment_method : GaussianMomentCriterion := by
  intro μ hint hmom
  have hLp (N j : ℕ) : MemLp id j (μ N : Measure ℝ) := memLp_id_of_integrable_powers (hint N) j
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  change Tendsto (fun N ↦ charFun (μ N : Measure ℝ) t) atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := tendsto_charFun_pos hLp hmom (neg_pos.mpr ht)
    have h' := (Complex.continuous_conj.tendsto _).comp h
    simpa only [Function.comp_def, ← charFun_neg, neg_neg] using h'
  · simp
  · exact tendsto_charFun_pos hLp hmom ht

end ErdosKac
