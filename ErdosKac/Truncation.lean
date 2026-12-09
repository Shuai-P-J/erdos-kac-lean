import ErdosKac.PrimeEstimates
import ErdosKac.MomentEstimates
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ErdosKac
open Asymptotics Filter Finset Topology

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

/-- T05. Bound the moment error caused by the omitted primes and the change of centering. -/
def RemoveTruncation : Prop :=
  ∀ k : ℕ, 0 < k → Asymptotics.IsBigO atTop
    (fun N : ℕ ↦ average N (fun n ↦ ((omega n : ℝ) - logLog N) ^ k) -
      average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ k))
    (fun N : ℕ ↦ logLog N ^ (((k : ℝ) - 1) / 2))

/-- T06. Fixed-order moment convergence for all orders including zero, Note §2. -/
def MomentLimits : Prop :=
  ∀ k : ℕ, Tendsto (fun N ↦ empiricalMoment N k) atTop (𝓝 (gaussianMomentCoeff k))

private theorem cutoff_pow (N k j : ℕ) :
    cutoff N k ^ j = (N : ℝ) ^ ((j : ℝ) / (2 * (k : ℝ))) := by
  rw [cutoff, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  congr 1
  ring

private theorem cutoff_ge_one {N : ℕ} (hN : 1 ≤ N) (k : ℕ) : 1 ≤ cutoff N k :=
  Real.one_le_rpow (by exact_mod_cast hN) (by positivity)

private theorem cutoff_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N ↦ cutoff N k) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : 0 < (2 * (k : ℝ))⁻¹)).comp
    tendsto_natCast_atTop_atTop

private theorem logLog_cutoff {N k : ℕ} (hN : 1 < N) (hk : 0 < k) :
    logLog (cutoff N k) = logLog N - Real.log (2 * (k : ℝ)) := by
  have hN' : 1 < (N : ℝ) := by exact_mod_cast hN
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN'
  have hk' : 0 < 2 * (k : ℝ) := by positivity
  unfold logLog cutoff
  rw [Real.log_rpow (zero_lt_one.trans hN'),
    Real.log_mul (inv_ne_zero hk'.ne') hlog.ne', Real.log_inv]
  ring

private theorem primesUpTo_card_le {z : ℝ} (hz : 0 ≤ z) :
    ((primesUpTo z).primes.card : ℝ) ≤ z := by
  have hc : (Nat.primesLE ⌊z⌋₊).card ≤ ⌊z⌋₊ := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    exact (card_filter_le _ _).trans_eq (by simp)
  exact (by exact_mod_cast hc : ((primesUpTo z).primes.card : ℝ) ≤ (⌊z⌋₊ : ℕ)).trans
    (Nat.floor_le hz)

/-- T01. The fixed-order cutoff preserves the logarithmic main term and kills the counting error. -/
theorem cutoff_asymptotics : CutoffAsymptotics := by
  intro k hk
  have hshift : (fun N : ℕ ↦ logLog (cutoff N k) - logLog N) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine (isBigO_const_const (-Real.log (2 * (k : ℝ))) one_ne_zero atTop).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    rw [logLog_cutoff hN hk]
    ring
  have htransfer (f : ℝ → ℝ)
      (hf : (fun z ↦ f z - logLog z) =O[atTop] (fun _ ↦ (1 : ℝ))) :
      (fun N : ℕ ↦ f (cutoff N k) - logLog N) =O[atTop] (fun _ ↦ (1 : ℝ)) := by
    refine ((hf.comp_tendsto (cutoff_tendsto hk)).add hshift).congr_left fun N ↦ ?_
    simp only [Function.comp_apply]
    ring
  refine ⟨htransfer _ mertens_prime_reciprocals, htransfer _ prime_variance_estimate.1, ?_⟩
  intro j _ hj
  have hupper : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.squeeze' hupper (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hz := cutoff_ge_one hN k
  calc
    _ ≤ cutoff N k ^ j / N :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (primesUpTo_card_le (zero_le_one.trans hz)) _) hN'.le
    _ ≤ cutoff N k ^ k / N :=
      div_le_div_of_nonneg_right (pow_le_pow_right₀ hz hj) hN'.le
    _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [cutoff_pow, show (k : ℝ) / (2 * (k : ℝ)) = 1 / 2 by field_simp]
      calc
        _ = (N : ℝ) ^ (1 / 2 : ℝ) / (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hN', show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]

/-- T02. The omitted distinct prime factors have product at most the sample endpoint. -/
theorem large_prime_factor_bound : LargePrimeFactorBound := by
  intro k N hk n hn
  have hn' := mem_Icc.mp hn
  have hnpos : 0 < n := hn'.1
  let z := cutoff N k
  let large := n.primeFactors.filter (fun p : ℕ ↦ z < (p : ℝ))
  change large.card ≤ 2 * k
  by_contra! h
  have hz : 1 ≤ z := cutoff_ge_one (hn'.1.trans hn'.2) k
  have hl : large.Nonempty := card_pos.mp (by omega)
  have hdvd : (∏ p ∈ large, p) ∣ n :=
    (prod_dvd_prod_of_subset large n.primeFactors id (filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd n)
  have hbase : z ^ (2 * k) = (N : ℝ) := by
    have hk' : (2 * (k : ℝ)) ≠ 0 := by positivity
    dsimp [z]
    rw [cutoff_pow, Nat.cast_mul, Nat.cast_ofNat, div_self hk', Real.rpow_one]
  have hprod : z ^ large.card < ∏ p ∈ large, (p : ℝ) := by
    rw [← prod_const]
    exact prod_lt_prod_of_nonempty (fun _ _ ↦ zero_lt_one.trans_le hz)
      (fun _ hp ↦ (mem_filter.mp hp).2) hl
  have hle : (∏ p ∈ large, (p : ℝ)) ≤ N := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Nat.le_of_dvd hnpos hdvd).trans hn'.2
  exact (not_lt_of_ge (hle.trans_eq hbase.symm))
    ((pow_le_pow_right₀ hz h.le).trans_lt hprod)

/-- T03. The missing prime factors and the change of centering are uniformly bounded. -/
theorem centered_omega_truncation : CenteredOmegaTruncation := by
  intro k hk
  obtain ⟨C, hC⟩ := isBigO_iff.mp (cutoff_asymptotics k hk).1
  refine ⟨(2 * (k : ℝ)) + C, ?_⟩
  filter_upwards [hC] with N hN
  intro n hn
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hN
  have hcount : (largePrimeCount (cutoff N k) n : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast large_prime_factor_bound k N hk n hn
  rw [omega_split (mem_Icc.mp hn).1, truncated_eq_sum_indicators_sub_harmonic]
  calc
    _ = |(largePrimeCount (cutoff N k) n : ℝ) +
          (primeHarmonic (primesUpTo (cutoff N k)) - logLog N)| := by
      congr 1
      ring
    _ ≤ |(largePrimeCount (cutoff N k) n : ℝ)| +
          |primeHarmonic (primesUpTo (cutoff N k)) - logLog N| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact add_le_add hcount hN

private theorem logLog_nat_tendsto : Tendsto (fun N : ℕ ↦ logLog N) atTop atTop :=
  (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

private theorem eventually_one_le_logLog : ∀ᶠ N : ℕ in atTop, 1 ≤ logLog N :=
  logLog_nat_tendsto.eventually (eventually_ge_atTop 1)

private theorem logLog_rpow_isBigO {a b : ℝ} (hab : a ≤ b) :
    (fun N : ℕ ↦ logLog N ^ a) =O[atTop] (fun N : ℕ ↦ logLog N ^ b) := by
  apply Eventually.isBigO
  filter_upwards [eventually_one_le_logLog] with N hN
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hN) _)]
  exact Real.rpow_le_rpow_of_exponent_le hN hab

private theorem one_isBigO_logLog_pow (m : ℕ) :
    (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun N : ℕ ↦ logLog N ^ m) := by
  simpa only [Real.rpow_zero, Real.rpow_natCast] using
    (logLog_rpow_isBigO (Nat.cast_nonneg m))

private theorem isBigO_logLog_of_sub {f : ℕ → ℝ}
    (h : (fun N ↦ f N - logLog N) =O[atTop] (fun _ ↦ (1 : ℝ))) :
    f =O[atTop] (fun N : ℕ ↦ logLog N) := by
  have h1 := (one_isBigO_logLog_pow 1).congr_right fun N ↦ pow_one (logLog N)
  exact ((h.trans h1).add (isBigO_refl _ _)).congr_left fun N ↦ sub_add_cancel _ _

private theorem cutoff_moment_error_isBigO {k j m : ℕ} (hk : 0 < k) (hj : 1 ≤ j)
    (hjk : j ≤ k) {error : ℕ → ℝ} {C : ℝ}
    (h : ∀ N : ℕ, 0 < N → |error N| ≤ C * (
      (1 + primeHarmonic (primesUpTo (cutoff N k))) ^ m +
        ((primesUpTo (cutoff N k)).primes.card : ℝ) ^ j / N)) :
    error =O[atTop] (fun N : ℕ ↦ logLog N ^ m) := by
  obtain ⟨hH, _, hcount⟩ := cutoff_asymptotics k hk
  have h1 := (one_isBigO_logLog_pow 1).congr_right fun N ↦ pow_one (logLog N)
  have hHpow := (h1.add (isBigO_logLog_of_sub hH)).pow m
  have hbounded : (fun N : ℕ ↦ ((primesUpTo (cutoff N k)).primes.card : ℝ) ^ j / N)
      =O[atTop] (fun _ ↦ (1 : ℝ)) := (hcount j hj hjk).isBigO_one ℝ
  have hsmall := hbounded.trans (one_isBigO_logLog_pow m)
  refine (Eventually.isBigO ?_).trans ((hHpow.add hsmall).const_mul_left C)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hn
  simpa only [Real.norm_eq_abs] using h N hn

private theorem even_cutoff_error_isBigO {k m : ℕ} (hm : 0 < m) (hkm : 2 * m ≤ k) :
    (fun N : ℕ ↦ average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ (2 * m)) -
      gaussianMomentCoeff (2 * m) * varianceSum (primesUpTo (cutoff N k)) ^ m)
      =O[atTop] (fun N : ℕ ↦ logLog N ^ (m - 1)) := by
  obtain ⟨C, _, hC⟩ := truncated_even_moment m hm
  exact cutoff_moment_error_isBigO (by omega) (by omega) hkm
    (fun N hN ↦ hC (primesUpTo (cutoff N k)) N hN)

private theorem odd_cutoff_moment_isBigO {k m : ℕ} (hkm : 2 * m + 1 ≤ k) :
    (fun N : ℕ ↦ average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ (2 * m + 1)))
      =O[atTop] (fun N : ℕ ↦ logLog N ^ m) := by
  obtain ⟨C, _, hC⟩ := truncated_odd_moment m
  exact cutoff_moment_error_isBigO (by omega) (by omega) hkm
    (fun N hN ↦ hC (primesUpTo (cutoff N k)) N hN)

private theorem even_cutoff_moment_isBigO {k m : ℕ} (hkm : 2 * m ≤ k) :
    (fun N : ℕ ↦ average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ (2 * m)))
      =O[atTop] (fun N : ℕ ↦ logLog N ^ m) := by
  by_cases hm : m = 0
  · subst m
    refine (isBigO_const_const (1 : ℝ) one_ne_zero atTop).congr' ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      simp [average_one hN]
    · exact Eventually.of_forall fun N ↦ by simp
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hv := isBigO_logLog_of_sub (cutoff_asymptotics k (by omega)).2.1
  have hmain := (hv.pow m).const_mul_left (gaussianMomentCoeff (2 * m))
  have herr := (even_cutoff_error_isBigO hm' hkm).trans
    (IsBigO.pow_of_le_right eventually_one_le_logLog (Nat.sub_le m 1))
  exact (herr.add hmain).congr_left fun N ↦ sub_add_cancel _ _

private theorem average_mono_on_sample (N : ℕ) {f g : ℕ → ℝ}
    (h : ∀ n ∈ sample N, f n ≤ g n) : average N f ≤ average N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg N)

private theorem average_nonneg (N : ℕ) {f : ℕ → ℝ}
    (h : ∀ n ∈ sample N, 0 ≤ f n) : 0 ≤ average N f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg N)

private theorem average_add (N : ℕ) (f g : ℕ → ℝ) :
    average N (fun n ↦ f n + g n) = average N f + average N g := by
  simp only [average, sum_add_distrib, add_div]

private theorem average_div (N : ℕ) (f : ℕ → ℝ) (d : ℝ) :
    average N (fun n ↦ f n / d) = average N f / d := by
  rw [average, ← sum_div, average, div_div, div_div, mul_comm d]

/-- T04. Bound a lower power of the normalized absolute value by one plus its next even power. -/
theorem truncated_absolute_moments : TruncatedAbsoluteMoments := by
  intro k j hj
  let m := (j + 1) / 2
  have hjm : j ≤ 2 * m := by dsimp [m]; omega
  have hmk : 2 * m ≤ k := by dsimp [m]; omega
  obtain ⟨C, hC⟩ := isBigO_iff.mp (even_cutoff_moment_isBigO hmk)
  refine isBigO_iff.mpr ⟨1 + C, ?_⟩
  filter_upwards [hC, eventually_one_le_logLog, eventually_gt_atTop (0 : ℕ)] with N hC hL hN
  let f (n : ℕ) := truncated (primesUpTo (cutoff N k)) n
  let d := Real.sqrt (logLog N)
  have hd : 0 < d := Real.sqrt_pos.2 (zero_lt_one.trans_le hL)
  have hd_even : d ^ (2 * m) = logLog N ^ m := by
    rw [pow_mul, Real.sq_sqrt (zero_le_one.trans hL)]
  have hd_lower : d ^ j = logLog N ^ ((j : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ (zero_le_one.trans hL), Real.rpow_natCast]
  have hhigh : average N (fun n ↦ (|f n| / d) ^ (2 * m)) ≤ C := by
    simp_rw [div_pow, (even_two_mul m).pow_abs]
    rw [average_div, div_le_iff₀ (pow_pos hd _), hd_even]
    have hbound := (le_abs_self (average N fun n ↦ f n ^ (2 * m)))
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hL) m)] at hC
    exact hbound.trans hC
  have hle : average N (fun n ↦ (|f n| / d) ^ j) ≤ 1 + C := by
    calc
      _ ≤ average N (fun n ↦ 1 + (|f n| / d) ^ (2 * m)) := by
        refine average_mono_on_sample N fun n _ ↦ ?_
        let a := |f n| / d
        have ha : 0 ≤ a := div_nonneg (abs_nonneg _) hd.le
        change a ^ j ≤ 1 + a ^ (2 * m)
        by_cases h : a ≤ 1
        · exact (pow_le_one₀ ha h).trans (le_add_of_nonneg_right (pow_nonneg ha _))
        · exact (pow_le_pow_right₀ (le_of_not_ge h) hjm).trans (le_add_of_nonneg_left zero_le_one)
      _ = 1 + average N (fun n ↦ (|f n| / d) ^ (2 * m)) := by
        rw [average_add, average_one hN]
      _ ≤ _ := add_le_add le_rfl hhigh
  simp_rw [div_pow] at hle
  rw [average_div, div_le_iff₀ (pow_pos hd _), hd_lower] at hle
  have havg := average_nonneg N (f := fun n ↦ |f n| ^ j) (fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
  rw [Real.norm_of_nonneg havg, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _)]
  exact hle

private theorem average_const (N : ℕ) (hN : 0 < N) (c : ℝ) :
    average N (fun _ ↦ c) = c := by
  rw [average, sum_const, card_sample, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (by exact_mod_cast hN.ne')]

private theorem average_const_mul (N : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    average N (fun n ↦ c * f n) = c * average N f := by
  rw [average, ← mul_sum, average, mul_div_assoc]

private theorem abs_average_sub_le (N : ℕ) (f g : ℕ → ℝ) :
    |average N f - average N g| ≤ average N (fun n ↦ |f n - g n|) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  simp only [average, ← sub_div, abs_div, abs_of_nonneg hN, ← sum_sub_distrib]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hN

private theorem abs_pow_sub_pow_le_of_abs_sub_le {a b C : ℝ} (h : |a - b| ≤ C) (k : ℕ) :
    |a ^ k - b ^ k| ≤ (C * k * 2 ^ (k - 1 - 1)) * (|b| ^ (k - 1) + C ^ (k - 1)) := by
  have hC := (abs_nonneg _).trans h
  have hmax : max |a| |b| ≤ |b| + C := by
    refine max_le ?_ (le_add_of_nonneg_right hC)
    calc
      |a| = |b + (a - b)| := by rw [add_comm, sub_add_cancel]
      _ ≤ |b| + |a - b| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl h
  calc
    _ ≤ |a - b| * k * max |a| |b| ^ (k - 1) := abs_pow_sub_pow_le ..
    _ ≤ C * k * (|b| + C) ^ (k - 1) := by gcongr
    _ ≤ C * k * (2 ^ (k - 1 - 1) * (|b| ^ (k - 1) + C ^ (k - 1))) :=
      mul_le_mul_of_nonneg_left (add_pow_le (abs_nonneg _) hC _) (by positivity)
    _ = _ := by ring

/-- T05. A uniform center error costs one power of the moment scale. -/
theorem remove_truncation : RemoveTruncation := by
  intro k hk
  obtain ⟨C, hC⟩ := centered_omega_truncation k hk
  let prefactor := |C| * (k : ℝ) * 2 ^ (k - 1 - 1)
  let rest (N : ℕ) := average N (fun n ↦ |truncated (primesUpTo (cutoff N k)) n| ^ (k - 1))
  have hrest := truncated_absolute_moments k (k - 1) (by omega)
  have hconst : (fun _ : ℕ ↦ |C| ^ (k - 1)) =O[atTop] (fun N : ℕ ↦ logLog N ^ (((k - 1 : ℕ) : ℝ) / 2)) :=
    (isBigO_const_const _ one_ne_zero _).trans
      (by simpa only [Real.rpow_zero] using
        (logLog_rpow_isBigO (by positivity : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 2)))
  have hnorm : (fun N ↦ prefactor * (rest N + |C| ^ (k - 1))) =O[atTop]
      (fun N : ℕ ↦ logLog N ^ (((k : ℝ) - 1) / 2)) := by
    refine ((hrest.add hconst).const_mul_left prefactor).congr_right fun N ↦ ?_
    rw [Nat.cast_sub hk, Nat.cast_one]
  refine (Eventually.isBigO ?_).trans hnorm
  filter_upwards [hC, eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  rw [Real.norm_eq_abs]
  calc
    _ ≤ average N (fun n ↦ |((omega n : ℝ) - logLog N) ^ k -
          truncated (primesUpTo (cutoff N k)) n ^ k|) := abs_average_sub_le N _ _
    _ ≤ average N (fun n ↦ prefactor *
          (|truncated (primesUpTo (cutoff N k)) n| ^ (k - 1) + |C| ^ (k - 1))) := by
      refine average_mono_on_sample N fun n hn ↦ ?_
      exact abs_pow_sub_pow_le_of_abs_sub_le ((hN n hn).trans (le_abs_self C)) k
    _ = _ := by rw [average_const_mul, average_add, average_const N hNpos]

private theorem logLog_rpow_isLittleO {a b : ℝ} (hab : a < b) :
    (fun N : ℕ ↦ logLog N ^ a) =o[atTop] (fun N : ℕ ↦ logLog N ^ b) := by
  have hpos : ∀ᶠ N : ℕ in atTop, 0 < logLog N ^ b :=
    eventually_one_le_logLog.mono fun _ hN ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _
  refine isLittleO_of_tendsto' (hpos.mono fun _ hN hz ↦ (hN.ne' hz).elim) ?_
  refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp logLog_nat_tendsto).congr' ?_
  filter_upwards [eventually_one_le_logLog] with N hN
  change logLog N ^ (-(b - a)) = logLog N ^ a / logLog N ^ b
  rw [neg_sub, Real.rpow_sub (zero_lt_one.trans_le hN)]

private theorem cutoff_variance_div_logLog_tendsto {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ varianceSum (primesUpTo (cutoff N k)) / logLog N) atTop (𝓝 1) := by
  have hsmall : (fun _ : ℕ ↦ (1 : ℝ)) =o[atTop] (fun N : ℕ ↦ logLog N) := by
    simpa only [Real.rpow_zero, Real.rpow_one] using
      (logLog_rpow_isLittleO zero_lt_one : (fun N : ℕ ↦ logLog N ^ (0 : ℝ))
        =o[atTop] (fun N : ℕ ↦ logLog N ^ (1 : ℝ)))
  have h := ((cutoff_asymptotics k hk).2.1.trans_isLittleO hsmall).tendsto_div_nhds_zero
  have hsum := h.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_one_le_logLog] with N hN
  simp only [sub_div, div_self (zero_lt_one.trans_le hN).ne', sub_add_cancel]

private theorem scaled_cutoff_moment_limit {k : ℕ} (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ average N (fun n ↦ truncated (primesUpTo (cutoff N k)) n ^ k) /
      logLog N ^ ((k : ℝ) / 2)) atTop (𝓝 (gaussianMomentCoeff k)) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega] at hk ⊢
    have hm' : 0 < m := by omega
    have hgap : (((m - 1 : ℕ) : ℝ)) < (m : ℝ) := by exact_mod_cast Nat.sub_lt hm' zero_lt_one
    have hsmall := (even_cutoff_error_isBigO hm' le_rfl).trans_isLittleO (by
      simpa only [Real.rpow_natCast] using logLog_rpow_isLittleO hgap)
    have hmain := ((cutoff_variance_div_logLog_tendsto hk).pow m).const_mul
      (gaussianMomentCoeff (2 * m))
    simp only [one_pow, mul_one] at hmain
    have hpower (N : ℕ) : logLog N ^ (((2 * m : ℕ) : ℝ) / 2) = logLog N ^ m := by
      have he : (((2 * m : ℕ) : ℝ) / 2) = (m : ℝ) := by push_cast; ring
      exact (congrArg (fun e : ℝ ↦ logLog N ^ e) he).trans (Real.rpow_natCast _ _)
    have hsum := hsmall.tendsto_div_nhds_zero.add hmain
    rw [zero_add] at hsum
    refine hsum.congr' (Eventually.of_forall fun N ↦ ?_)
    simp only [div_pow, ← mul_div_assoc, ← add_div, sub_add_cancel, hpower]
  · subst k
    have hgap : (m : ℝ) < ((↑(2 * m + 1 : ℕ) : ℝ) / 2) := by push_cast; linarith
    have hsmall := (odd_cutoff_moment_isBigO (m := m) le_rfl).trans_isLittleO (by
      simpa only [Real.rpow_natCast] using logLog_rpow_isLittleO hgap)
    simpa only [gaussianMomentCoeff, if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m))] using
      hsmall.tendsto_div_nhds_zero

/-- T06. The normalized arithmetic moments converge in every fixed order, Note §§2, 5. -/
theorem all_normalized_moments : MomentLimits := by
  intro k
  by_cases hk : k = 0
  · subst k
    have h : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hzero : gaussianMomentCoeff 0 = 1 := by simp [gaussianMomentCoeff]
    rw [hzero]
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with N hN
    exact (empiricalMoment_zero hN).symm
  have hk' : 0 < k := Nat.pos_of_ne_zero hk
  have hgap : (((k : ℝ) - 1) / 2) < (k : ℝ) / 2 := by linarith
  have herr := ((remove_truncation k hk').trans_isLittleO (logLog_rpow_isLittleO hgap)).tendsto_div_nhds_zero
  have hsum := herr.add (scaled_cutoff_moment_limit hk')
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_one_le_logLog] with N hN
  have hnorm : empiricalMoment N k =
      average N (fun n ↦ ((omega n : ℝ) - logLog N) ^ k) / logLog N ^ ((k : ℝ) / 2) := by
    simp only [empiricalMoment, normalizedAt, div_pow, average_div,
      Real.rpow_div_two_eq_sqrt _ (zero_le_one.trans hN), Real.rpow_natCast]
  rw [hnorm, sub_div, sub_add_cancel]

end ErdosKac
