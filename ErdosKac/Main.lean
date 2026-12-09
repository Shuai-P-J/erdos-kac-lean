import ErdosKac.MethodOfMoments
import ErdosKac.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ErdosKac
open Filter Finset Set Topology MeasureTheory ProbabilityTheory

noncomputable def normalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

noncomputable def countBelow (N : ℕ) (x t : ℝ) : ℕ := by
  classical
  exact ((sample N).filter fun n ↦ normalizedAt x n ≤ t).card

/-- E01. Weak convergence of the positive-integer empirical laws. -/
def ErdosKacWeak : Prop := Tendsto empiricalLaw atTop (𝓝 standardNormal)

/-- E02. Integer endpoint, positive integers up to N, normalized by N. -/
def ErdosKacNatCDF : Prop :=
  ∀ t : ℝ, Tendsto (fun N : ℕ ↦ (countBelow N N t : ℝ) / N) atTop (𝓝 (normalCDF t))

/-- E03. Note §1 with the proportion restored. Only the sample endpoint is floored. -/
def ErdosKacRealCDF : Prop :=
  ∀ t : ℝ, Tendsto (fun x : ℝ ↦ (countBelow ⌊x⌋₊ x t : ℝ) / x) atTop (𝓝 (normalCDF t))

/-- E01. Fixed-order arithmetic moment convergence implies weak convergence of the empirical laws. -/
theorem erdos_kac_weak : ErdosKacWeak := by
  apply gaussian_moment_method empiricalLaw integrable_pow_empiricalLaw
  intro k
  rw [(normal_moment_formula k).2]
  refine (all_normalized_moments k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (empirical_moment_identity N k hN).symm

private theorem empirical_Iic (N : ℕ) (hN : 0 < N) (t : ℝ) :
    (empiricalLaw N : Measure ℝ).real (Iic t) = (countBelow N N t : ℝ) / N := by
  rw [measureReal_def, empiricalLaw_measure N hN,
    Measure.map_apply Measurable.of_discrete measurableSet_Iic]
  have hs : (sample N).Nonempty := ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  change ((PMF.uniformOfFinset (sample N) hs).toMeasure (normalized N ⁻¹' Iic t)).toReal = _
  rw [PMF.toMeasure_uniformOfFinset_apply hs _
    ((Measurable.of_discrete : Measurable (normalized N)) measurableSet_Iic)]
  simp [countBelow, Set.mem_preimage, Set.mem_Iic]

/-- E02. Integer endpoint version of the classical Erdős–Kac theorem. -/
theorem erdos_kac_nat_cdf : ErdosKacNatCDF := by
  intro t
  let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hzero : (standardNormal : Measure ℝ) (frontier (Iic t)) = 0 := by
    change gaussianReal 0 1 (frontier (Iic t)) = 0
    simp
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' erdos_kac_weak hzero
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top (standardNormal : Measure ℝ) (Iic t))).comp h
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact empirical_Iic N hN t

private theorem normalCDF_continuous : Continuous normalCDF := by
  have heq (t : ℝ) : normalCDF t = ∫ x in Iic t, gaussianPDFReal 0 1 x := by
    rw [normalCDF, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero]
    exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))
  rw [funext heq]
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have h : IntegrableOn (gaussianPDFReal 0 1) (Iic (t + 1)) :=
    (integrable_gaussianPDFReal _ _).integrableOn
  exact (h.continuousOn_Iic_primitive_Iic t (by simp)).continuousAt (Iic_mem_nhds (by linarith))

private theorem log_sub_tendsto_zero {f g : ℝ → ℝ}
    (h : Tendsto (fun x ↦ f x / g x) atTop (𝓝 1))
    (hf : Tendsto f atTop atTop) (hg : Tendsto g atTop atTop) :
    Tendsto (fun x ↦ Real.log (f x) - Real.log (g x)) atTop (𝓝 0) := by
  have ht := ((Real.continuousAt_log one_ne_zero).tendsto.comp h)
  rw [Real.log_one] at ht
  refine ht.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0, hg.eventually_gt_atTop 0] with x hx hx'
  exact Real.log_div hx.ne' hx'.ne'

private theorem div_tendsto_one_of_sub {f g : ℝ → ℝ}
    (h : Tendsto (fun x ↦ f x - g x) atTop (𝓝 0)) (hg : Tendsto g atTop atTop) :
    Tendsto (fun x ↦ f x / g x) atTop (𝓝 1) := by
  have ht := (h.div_atTop hg).add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with x hx
  rw [sub_div, div_self hx.ne', sub_add_cancel]

private theorem logLog_floor_sub_tendsto_zero :
    Tendsto (fun x : ℝ ↦ logLog ⌊x⌋₊ - logLog x) atTop (𝓝 0) := by
  have hf : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hlog := Real.tendsto_log_atTop
  have hd := log_sub_tendsto_zero tendsto_nat_floor_div_atTop hf tendsto_id
  have hr := div_tendsto_one_of_sub hd hlog
  exact log_sub_tendsto_zero hr (hlog.comp hf) hlog

private theorem countBelow_mono (N : ℕ) (x : ℝ) : Monotone (countBelow N x) := by
  intro s t hst
  unfold countBelow
  apply Finset.card_le_card
  intro n hn
  exact mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.trans hst⟩

private theorem countBelow_floor_moving (g : ℝ → ℝ) {t : ℝ}
    (hg : Tendsto g atTop (𝓝 t)) :
    Tendsto (fun x : ℝ ↦ (countBelow ⌊x⌋₊ ⌊x⌋₊ (g x) : ℝ) / (⌊x⌋₊ : ℝ)) atTop
      (𝓝 (normalCDF t)) := by
  have hF (s : ℝ) : Tendsto
      (fun x : ℝ ↦ (countBelow ⌊x⌋₊ ⌊x⌋₊ s : ℝ) / (⌊x⌋₊ : ℝ)) atTop (𝓝 (normalCDF s)) :=
    (erdos_kac_nat_cdf s).comp tendsto_nat_floor_atTop
  have hmono (x : ℝ) : Monotone (fun s ↦ (countBelow ⌊x⌋₊ ⌊x⌋₊ s : ℝ) / (⌊x⌋₊ : ℝ)) :=
    fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast countBelow_mono ⌊x⌋₊ ⌊x⌋₊ h)
      (Nat.cast_nonneg _)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    have hc : ContinuousWithinAt normalCDF (Iio t) t :=
      normalCDF_continuous.continuousAt.continuousWithinAt
    have h₁ : ∀ᶠ s in 𝓝[<] t, a < normalCDF s :=
      hc.eventually (lt_mem_nhds ha)
    obtain ⟨s, has, hst⟩ := (h₁.and self_mem_nhdsWithin).exists
    filter_upwards [(hF s).eventually (lt_mem_nhds has), hg.eventually (lt_mem_nhds hst)] with x hx hx'
    exact hx.trans_le (hmono x hx'.le)
  · intro b hb
    have hc : ContinuousWithinAt normalCDF (Ioi t) t :=
      normalCDF_continuous.continuousAt.continuousWithinAt
    have h₁ : ∀ᶠ s in 𝓝[>] t, normalCDF s < b :=
      hc.eventually (gt_mem_nhds hb)
    obtain ⟨s, hsb, hts⟩ := (h₁.and self_mem_nhdsWithin).exists
    filter_upwards [(hF s).eventually (gt_mem_nhds hsb), hg.eventually (gt_mem_nhds hts)] with x hx hx'
    exact (hmono x hx'.le).trans_lt hx

/-- E03. The classical Erdős–Kac theorem with a real sample endpoint. -/
theorem erdos_kac_real_cdf : ErdosKacRealCDF := by
  intro t
  let L (x : ℝ) := logLog x
  let Ln (x : ℝ) := logLog ⌊x⌋₊
  let a (x : ℝ) := Real.sqrt (Ln x) / Real.sqrt (L x)
  let b (x : ℝ) := (Ln x - L x) / Real.sqrt (L x)
  let threshold (x : ℝ) := (t - b x) / a x
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hf : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
  have hLn : Tendsto Ln atTop atTop := hL.comp hf
  have hdiff : Tendsto (fun x ↦ Ln x - L x) atTop (𝓝 0) := logLog_floor_sub_tendsto_zero
  have ha : Tendsto a atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (div_tendsto_one_of_sub hdiff hL)
    rw [Real.sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [hLn.eventually_ge_atTop 0] with x hx
    exact Real.sqrt_div hx _
  have hb : Tendsto b atTop (𝓝 0) :=
    hdiff.div_atTop ((Real.tendsto_sqrt_atTop).comp hL)
  have ht : Tendsto threshold atTop (𝓝 t) := by
    change Tendsto ((fun x : ℝ ↦ t - b x) / a) atTop (𝓝 t)
    simpa only [sub_zero, div_one] using
      ((tendsto_const_nhds (x := t)).sub hb).div ha one_ne_zero
  have h := (countBelow_floor_moving threshold ht).mul
    (tendsto_nat_floor_div_atTop :
      Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1))
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hLn.eventually_gt_atTop 0, hL.eventually_gt_atTop 0,
    (tendsto_nat_floor_atTop (α := ℝ)).eventually_gt_atTop 0,
    eventually_gt_atTop (0 : ℝ)] with x hLn' hL' hn hxpos
  have hdn := Real.sqrt_pos.2 hLn'
  have hd := Real.sqrt_pos.2 hL'
  have ha' : 0 < a x := div_pos hdn hd
  have hfilter :
      ((sample ⌊x⌋₊).filter fun n ↦ normalizedAt (⌊x⌋₊ : ℝ) n ≤ threshold x) =
      ((sample ⌊x⌋₊).filter fun n ↦ normalizedAt x n ≤ t) := by
    ext n
    simp only [mem_filter, and_congr_right_iff]
    intro _
    have hnormalize : normalizedAt x n =
        a x * normalizedAt (⌊x⌋₊ : ℝ) n + b x := by
      change ((omega n : ℝ) - L x) / Real.sqrt (L x) =
        Real.sqrt (Ln x) / Real.sqrt (L x) * (((omega n : ℝ) - Ln x) / Real.sqrt (Ln x)) +
          (Ln x - L x) / Real.sqrt (L x)
      field_simp [hd.ne', hdn.ne']
      ring
    dsimp only [threshold]
    rw [le_div_iff₀ ha', hnormalize]
    constructor <;> intro hx <;> linarith
  have hcnt : countBelow ⌊x⌋₊ ⌊x⌋₊ (threshold x) = countBelow ⌊x⌋₊ x t :=
    congrArg Finset.card hfilter
  rw [hcnt]
  have hn' : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp [hn', hxpos.ne']

end ErdosKac
