import ErdosKac.WeightedMoments
import ErdosKac.GaussianMoments
import ErdosKac.PrimeEstimates

namespace ErdosKac.Sieve

open Filter Finset Topology
open scoped Classical

variable {P : PrimeSet}

/-- The uniform moment of the centered sieve sum after division by its model scale. -/
noncomputable def normalizedMoment (S : Data P) (g : ↥P.primes → ℝ) (k : ℕ) : ℝ :=
  momentSum S g k / ((S.size : ℝ) * Real.sqrt (modelVariance S g) ^ k)

noncomputable def normalizedError (S : Data P) (g : ↥P.primes → ℝ) (k : ℕ) : ℝ :=
  (mass S + k) ^ k * errorSum S k / ((S.size : ℝ) * Real.sqrt (modelVariance S g) ^ k)

private theorem normalized_bound {A N w c R E : ℝ} (hN : 0 < N) (hw : 0 < w)
    (h : |A - N * (c * w)| ≤ N * R + E) :
    |A / (N * w) - c| ≤ R / w + E / (N * w) := by
  have hd := mul_pos hN hw
  have heq : A / (N * w) - c = (A - N * (c * w)) / (N * w) := by
    field_simp [hN.ne', hw.ne']
  rw [heq, abs_div, abs_of_pos hd]
  calc
    _ ≤ (N * R + E) / (N * w) := div_le_div_of_nonneg_right h hd.le
    _ = _ := by rw [add_div]; field_simp [hN.ne', hw.ne']

private theorem augmented_pow_le {v : ℝ} (hv : 1 ≤ v) (m : ℕ) :
    (1 + v) ^ m ≤ 2 ^ m * v ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) _

private theorem even_normalized_bound (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (hN : 0 < S.size) (hV : 1 ≤ modelVariance S g) {m : ℕ} (hm : 0 < m) :
    |normalizedMoment S g (2 * m) - gaussianMomentCoeff (2 * m)| ≤
      evenRemainder m * 2 ^ (m - 1) / modelVariance S g + normalizedError S g (2 * m) := by
  let v := modelVariance S g
  have hv : 0 < v := zero_lt_one.trans_le hV
  have hn : 0 < (S.size : ℝ) := by exact_mod_cast hN
  have hpow : Real.sqrt v ^ (2 * m) = v ^ m := by rw [pow_mul, Real.sq_sqrt hv.le]
  unfold normalizedMoment normalizedError
  rw [hpow]
  refine (normalized_bound hn (pow_pos hv _) (weighted_even S g hg m)).trans ?_
  gcongr ?_ + _
  calc
    _ ≤ (evenRemainder m * (2 ^ (m - 1) * v ^ (m - 1))) / v ^ m :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (augmented_pow_le hV _) (evenRemainder_nonneg m))
        (pow_nonneg hv.le _)
    _ = _ := by
      have hvm : v ^ m = v ^ (m - 1) * v := (congrArg (v ^ ·)
        (Nat.sub_add_cancel hm).symm).trans (pow_succ _ _)
      change evenRemainder m * (2 ^ (m - 1) * v ^ (m - 1)) / v ^ m =
        evenRemainder m * 2 ^ (m - 1) / v
      rw [hvm]
      field_simp [hv.ne']

private theorem odd_normalized_bound (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (hN : 0 < S.size) (hV : 1 ≤ modelVariance S g) (m : ℕ) :
    |normalizedMoment S g (2 * m + 1) - gaussianMomentCoeff (2 * m + 1)| ≤
      oddRemainder m * 2 ^ m / Real.sqrt (modelVariance S g) + normalizedError S g (2 * m + 1) := by
  let v := modelVariance S g
  have hv : 0 < v := zero_lt_one.trans_le hV
  have hroot := Real.sqrt_pos.2 hv
  have hn : 0 < (S.size : ℝ) := by exact_mod_cast hN
  have hpow : Real.sqrt v ^ (2 * m + 1) = v ^ m * Real.sqrt v := by
    rw [pow_succ, pow_mul, Real.sq_sqrt hv.le]
  have hcoeff : gaussianMomentCoeff (2 * m + 1) = 0 := by
    simp [gaussianMomentCoeff, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one m)]
  unfold normalizedMoment normalizedError
  rw [hpow, hcoeff]
  refine (normalized_bound hn (mul_pos (pow_pos hv _) hroot)
    (by simpa only [zero_mul, mul_zero, sub_zero] using weighted_odd S g hg m)).trans ?_
  gcongr ?_ + _
  calc
    _ ≤ (oddRemainder m * (2 ^ m * v ^ m)) / (v ^ m * Real.sqrt v) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (augmented_pow_le hV _) (oddRemainder_nonneg m))
        (mul_nonneg (pow_nonneg hv.le _) hroot.le)
    _ = _ := by
      change oddRemainder m * (2 ^ m * v ^ m) / (v ^ m * Real.sqrt v) =
        oddRemainder m * 2 ^ m / Real.sqrt v
      field_simp [hv.ne', hroot.ne']

set_option maxHeartbeats 800000 in
/-- S05. At a fixed order, a vanishing normalized sieve discrepancy gives the Gaussian moment. -/
theorem normalized_sieve_moment {Q : ℕ → PrimeSet} (S : ∀ n, Data (Q n))
    (g : ∀ n, ↥(Q n).primes → ℝ) (hg : ∀ n p, |g n p| ≤ 1)
    (hN : ∀ᶠ n in atTop, 0 < (S n).size)
    (hV : Tendsto (fun n ↦ modelVariance (S n) (g n)) atTop atTop)
    (k : ℕ)
    (hE : Tendsto (fun n ↦ normalizedError (S n) (g n) k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ normalizedMoment (S n) (g n) k) atTop (𝓝 (gaussianMomentCoeff k)) := by
  by_cases hk : k = 0
  · subst k
    have h : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    rw [show gaussianMomentCoeff 0 = 1 by simp [gaussianMomentCoeff]]
    refine h.congr' ?_
    filter_upwards [hN] with n hn
    simp [normalizedMoment, momentSum, hn.ne']
  have hV' := hV.eventually_ge_atTop 1
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have he : k = 2 * m := by omega
    rw [he] at hE ⊢
    have hlim := (tendsto_const_nhds (x := evenRemainder m * 2 ^ (m - 1))).div_atTop hV
    have htotal := hlim.add hE
    rw [zero_add] at htotal
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htotal
    filter_upwards [hN, hV'] with n hn hv
    exact even_normalized_bound (S n) (g n) (hg n) hn hv (by omega)
  · subst k
    have hroot := Real.tendsto_sqrt_atTop.comp hV
    have hlim := (tendsto_const_nhds (x := oddRemainder m * 2 ^ m)).div_atTop hroot
    have htotal := hlim.add hE
    rw [zero_add] at htotal
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ htotal
    filter_upwards [hN, hV'] with n hn hv
    exact odd_normalized_bound (S n) (g n) (hg n) hn hv m

noncomputable def finiteMoment {N : ℕ} (f : Fin N → ℝ) (k : ℕ) : ℝ :=
  (∑ i, f i ^ k) / N

private theorem normalizedMoment_eq (S : Data P) (g : ↥P.primes → ℝ) (k : ℕ) :
    normalizedMoment S g k =
      finiteMoment (fun i ↦ centered S g (S.value i) / Real.sqrt (modelVariance S g)) k := by
  simp only [normalizedMoment, momentSum, finiteMoment, div_pow, sum_div, div_div]
  rw [mul_comm]

private theorem lower_abs_pow_le {v : ℝ} (hv : 0 ≤ v) {j m : ℕ} (hm : j ≤ m) :
    v ^ j ≤ 1 + v ^ m := by
  by_cases h : v ≤ 1
  · exact (pow_le_one₀ hv h).trans (le_add_of_nonneg_right (pow_nonneg hv _))
  · exact (pow_le_pow_right₀ (le_of_not_ge h) hm).trans (le_add_of_nonneg_left zero_le_one)

private theorem moment_perturb_le {N k j : ℕ} {f z : Fin N → ℝ} {δ : ℝ}
    (hN : 0 < N) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (h : ∀ i, |f i - z i| ≤ δ)
    (hj : k - 1 ≤ j) (hjEven : Even j) :
    |finiteMoment f k - finiteMoment z k| ≤
      (δ * k * 2 ^ (k - 1 - 1)) * (2 + finiteMoment z j) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let K : ℝ := δ * k * 2 ^ (k - 1 - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb (i : Fin N) : |f i ^ k - z i ^ k| ≤ K * (2 + z i ^ j) := by
    have hmax : max |f i| |z i| ≤ |z i| + δ := by
      refine max_le ?_ (le_add_of_nonneg_right hδ)
      calc
        _ = |z i + (f i - z i)| := by rw [add_comm, sub_add_cancel]
        _ ≤ |z i| + |f i - z i| := abs_add_le _ _
        _ ≤ _ := add_le_add_right (h i) _
    calc
      _ ≤ |f i - z i| * k * max |f i| |z i| ^ (k - 1) := abs_pow_sub_pow_le ..
      _ ≤ δ * k * (|z i| + δ) ^ (k - 1) := by
        have hm : 0 ≤ max |f i| |z i| := (abs_nonneg _).trans (le_max_left _ _)
        exact mul_le_mul (mul_le_mul_of_nonneg_right (h i) (Nat.cast_nonneg _))
          (pow_le_pow_left₀ hm hmax _) (pow_nonneg hm _) (mul_nonneg hδ (Nat.cast_nonneg _))
      _ ≤ δ * k * (2 ^ (k - 1 - 1) * (|z i| ^ (k - 1) + δ ^ (k - 1))) :=
        mul_le_mul_of_nonneg_left (add_pow_le (abs_nonneg _) hδ _) (by positivity)
      _ = K * (|z i| ^ (k - 1) + δ ^ (k - 1)) := by rw [← mul_assoc]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        have ha := lower_abs_pow_le (abs_nonneg (z i)) hj
        rw [hjEven.pow_abs] at ha
        linarith [pow_le_one₀ hδ hδ' (n := k - 1)]
  unfold finiteMoment
  rw [← sub_div, abs_div, abs_of_pos hn, ← sum_sub_distrib]
  calc
    _ ≤ (∑ i, |f i ^ k - z i ^ k|) / N :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hn.le
    _ ≤ (∑ i, K * (2 + z i ^ j)) / N :=
      div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ hb i) hn.le
    _ = _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn.ne']
      ring

/-- A02. Transfer a fixed normalized moment across a uniformly bounded truncation error
and a change of variance scale. The cutoff data may depend on the fixed moment order. -/
theorem halberstam_moment_from_sieve {Q : ℕ → PrimeSet} (S : ∀ n, Data (Q n))
    (g : ∀ n, ↥(Q n).primes → ℝ) (hg : ∀ n p, |g n p| ≤ 1)
    (F : ∀ n, Fin (S n).size → ℝ) (A B : ℕ → ℝ)
    (hN : ∀ᶠ n in atTop, 0 < (S n).size)
    (hV : Tendsto (fun n ↦ modelVariance (S n) (g n)) atTop atTop)
    (hB : ∀ᶠ n in atTop, 0 < B n)
    (hscale : Tendsto (fun n ↦ modelVariance (S n) (g n) / B n) atTop (𝓝 1))
    {C : ℝ} (hC : 0 ≤ C)
    (htrunc : ∀ᶠ n in atTop, ∀ i, |(F n i - A n) - centered (S n) (g n) ((S n).value i)| ≤ C)
    (k : ℕ)
    (herror : ∀ j ≤ k, Tendsto (fun n ↦ normalizedError (S n) (g n) j) atTop (𝓝 0)) :
    Tendsto (fun n ↦ finiteMoment (fun i ↦ (F n i - A n) / Real.sqrt (B n)) k)
      atTop (𝓝 (gaussianMomentCoeff k)) := by
  let V (n : ℕ) := modelVariance (S n) (g n)
  let Y (n : ℕ) (i : Fin (S n).size) := centered (S n) (g n) ((S n).value i) / Real.sqrt (V n)
  let X (n : ℕ) (i : Fin (S n).size) := (F n i - A n) / Real.sqrt (V n)
  let δ (n : ℕ) := C / Real.sqrt (V n)
  let j := 2 * (k / 2)
  have hj : j ≤ k := by dsimp [j]; omega
  have hj' : k - 1 ≤ j := by dsimp [j]; omega
  have hje : Even j := even_two_mul _
  have hY (r : ℕ) (hr : r ≤ k) :
      Tendsto (fun n ↦ finiteMoment (Y n) r) atTop (𝓝 (gaussianMomentCoeff r)) := by
    simpa only [normalizedMoment_eq] using normalized_sieve_moment S g hg hN hV r (herror r hr)
  have hδ : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x := C)).div_atTop (Real.tendsto_sqrt_atTop.comp hV)
  have hroot : ∀ᶠ n in atTop, 0 < Real.sqrt (V n) :=
    (Real.tendsto_sqrt_atTop.comp hV).eventually_gt_atTop 0
  have hδsmall : ∀ᶠ n in atTop, δ n ≤ 1 := hδ.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hsmall : Tendsto (fun n ↦ (δ n * (k : ℝ) * 2 ^ (k - 1 - 1)) *
      (2 + finiteMoment (Y n) j)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((hδ.mul tendsto_const_nhds).mul tendsto_const_nhds).mul
      ((tendsto_const_nhds (x := (2 : ℝ))).add (hY j hj))
  have hd : Tendsto (fun n ↦ finiteMoment (X n) k - finiteMoment (Y n) k) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hsmall
    filter_upwards [hN, hδsmall, hroot, htrunc] with n hn hdel hd htr
    apply moment_perturb_le hn (div_nonneg hC hd.le) hdel _ hj' hje
    intro i
    dsimp only [X, Y, δ]
    rw [← sub_div, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (htr i) hd.le
  have hX : Tendsto (fun n ↦ finiteMoment (X n) k) atTop (𝓝 (gaussianMomentCoeff k)) := by
    refine (by simpa only [zero_add] using hd.add (hY k le_rfl)
      : Tendsto (fun n ↦ (finiteMoment (X n) k - finiteMoment (Y n) k) + finiteMoment (Y n) k)
          atTop (𝓝 (gaussianMomentCoeff k))).congr (fun _ ↦ sub_add_cancel ..)
  have hratio : Tendsto (fun n ↦ Real.sqrt (V n / B n) ^ k) atTop (𝓝 1) := by
    simpa only [V, Function.comp_def, Real.sqrt_one, one_pow] using
      ((Real.continuous_sqrt.tendsto 1).comp hscale).pow k
  refine (by simpa only [mul_one] using hX.mul hratio :
    Tendsto (fun n ↦ finiteMoment (X n) k * Real.sqrt (V n / B n) ^ k) atTop
      (𝓝 (gaussianMomentCoeff k))).congr' ?_
  filter_upwards [hroot, hB] with n hn hb
  have hv : 0 ≤ V n := modelVariance_nonneg (S n) (g n)
  have hre (i : Fin (S n).size) :
      (F n i - A n) / Real.sqrt (B n) = X n i * Real.sqrt (V n / B n) := by
    rw [Real.sqrt_div hv]
    dsimp only [X]
    field_simp [hn.ne', (Real.sqrt_pos.2 hb).ne']
  simp only [hre, finiteMoment, mul_pow, ← sum_mul, mul_div_right_comm]

end ErdosKac.Sieve
