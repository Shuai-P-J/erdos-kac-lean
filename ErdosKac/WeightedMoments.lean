import ErdosKac.Sieve
import ErdosKac.PartitionCount

namespace ErdosKac.Sieve

open Finset
open scoped Classical

variable {P : PrimeSet}

noncomputable def localVariance (S : Data P) (g : ↥P.primes → ℝ)
    (p : ↥P.primes) : ℝ :=
  g p ^ 2 * (S.density p * (1 - S.density p))

private theorem localVariance_nonneg (S : Data P) (g : ↥P.primes → ℝ) (p) :
    0 ≤ localVariance S g p := by
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (S.density_nonneg p)
    (sub_nonneg.mpr (S.density_le_one p)))

theorem modelVariance_nonneg (S : Data P) (g : ↥P.primes → ℝ) :
    0 ≤ modelVariance S g :=
  sum_nonneg fun p _ ↦ localVariance_nonneg S g p

private theorem local_moment_one (b w : ℝ) : localMoment b w 1 = 0 := by
  unfold localMoment
  ring

private theorem local_moment_two (S : Data P) (g : ↥P.primes → ℝ) (p) :
    localMoment (S.density p) (g p) 2 = localVariance S g p := by
  unfold localMoment localVariance
  ring

private theorem bernoulli_moment_bound {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {a : ℕ}
    (ha : 2 ≤ a) :
    |b * (1 - b) ^ a + (1 - b) * (-b) ^ a| ≤ b * (1 - b) := by
  have hc : 0 ≤ 1 - b := sub_nonneg.mpr hb'
  calc
    _ ≤ |b * (1 - b) ^ a| + |(1 - b) * (-b) ^ a| := abs_add_le _ _
    _ = b * (1 - b) ^ a + (1 - b) * b ^ a := by
      simp only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hb, abs_of_nonneg hc]
    _ ≤ b * (1 - b) ^ 2 + (1 - b) * b ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc (by linarith) ha) hb)
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb hb' ha) hc)
    _ = _ := by ring

private theorem local_moment_bound (S : Data P) (g : ↥P.primes → ℝ) {p : ↥P.primes}
    (hg : |g p| ≤ 1) {a : ℕ} (ha : 2 ≤ a) :
    |localMoment (S.density p) (g p) a| ≤ localVariance S g p := by
  unfold localMoment localVariance
  rw [abs_mul, abs_pow, ← sq_abs]
  exact mul_le_mul (pow_le_pow_of_le_one (abs_nonneg _) hg ha)
    (bernoulli_moment_bound (S.density_nonneg p) (S.density_le_one p) ha)
    (abs_nonneg _) (sq_nonneg _)

private theorem local_variance_le_one (S : Data P) (g : ↥P.primes → ℝ) (p)
    (hg : |g p| ≤ 1) : localVariance S g p ≤ 1 := by
  unfold localVariance
  have hsq : g p ^ 2 ≤ 1 := by
    rw [← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) hg _
  have hb : S.density p * (1 - S.density p) ≤ 1 := by
    exact (mul_le_of_le_one_right (S.density_nonneg p) (by linarith [S.density_nonneg p])).trans
      (S.density_le_one p)
  simpa using mul_le_mul hsq hb
    (mul_nonneg (S.density_nonneg p) (sub_nonneg.mpr (S.density_le_one p))) zero_le_one

private theorem labelled_tuple_moment (S : Data P) (g : ↥P.primes → ℝ)
    {k : ℕ} (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes) :
    tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π, l⟩) =
      ∏ t : ↥π.parts, localMoment (S.density (l t)) (g (l t)) t.val.card := by
  rw [tupleMoment, labelled_support, prod_map]
  simp only [labelled_multiplicity]

private theorem pairing_weight (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ)
    (π : PairPartitions m) :
    (∑ l : ↥π.val.parts ↪ ↥P.primes,
      tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π.val, l⟩)) =
      injectiveSum (localVariance S g) m := by
  let e := π.val.parts.equivFinOfCardEq (pair_block_count π)
  unfold injectiveSum
  refine Fintype.sum_equiv (Equiv.embeddingCongr e (Equiv.refl _)) _ _ fun l ↦ ?_
  rw [labelled_tuple_moment]
  refine Fintype.prod_equiv e _ _ fun t ↦ ?_
  simp [Equiv.embeddingCongr, π.property t.val t.property, local_moment_two, e]

/-- S02. Perfect pairings of weighted centered indicators give the Gaussian coefficient. -/
theorem paired_model (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ) :
    (∑ u : PrimeTuple P (2 * m), if ∀ p ∈ support u, multiplicity u p = 2 then tupleMoment S g u else 0) =
      gaussianMomentCoeff (2 * m) * injectiveSum (localVariance S g) m := by
  rw [sum_by_partition]
  calc
    _ = ∑ π : PositionPartition (2 * m), if ∀ t ∈ π.parts, t.card = 2 then
          ∑ l : ↥π.parts ↪ ↥P.primes, tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π, l⟩)
        else 0 := by
      refine sum_congr rfl fun π _ ↦ ?_
      simp only [labelled_forall_multiplicity (f := (· = 2))]
      split <;> simp_all
    _ = ∑ π : PairPartitions m, ∑ l : ↥π.val.parts ↪ ↥P.primes,
        tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π.val, l⟩) := by
      rw [← sum_filter]
      exact sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = _ := by
      simp only [pairing_weight, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        pairing_count_real]

private theorem nonpaired_partition_bound (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) {k : ℕ} (π : PositionPartition k) :
    (∑ l : ↥π.parts ↪ ↥P.primes, if ∀ t ∈ π.parts, t.card = 2 then 0
      else |tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π, l⟩)|) ≤
      if (∀ t ∈ π.parts, 2 ≤ t.card) ∧ ¬ (∀ t ∈ π.parts, t.card = 2)
        then modelVariance S g ^ π.parts.card else 0 := by
  by_cases hpair : ∀ t ∈ π.parts, t.card = 2
  · have h : ¬ ((∀ t ∈ π.parts, 2 ≤ t.card) ∧ ¬ (∀ t ∈ π.parts, t.card = 2)) :=
      fun hn ↦ hn.2 hpair
    simp only [if_pos hpair, if_neg h, sum_const_zero, le_refl]
  simp only [hpair, not_false_eq_true, and_true, if_false]
  split
  · rename_i hlarge
    calc
      _ ≤ ∑ l : ↥π.parts ↪ ↥P.primes, ∏ t, localVariance S g (l t) := by
        refine sum_le_sum fun l _ ↦ ?_
        rw [labelled_tuple_moment, abs_prod]
        exact prod_le_prod (fun _ _ ↦ abs_nonneg _) fun t _ ↦
          local_moment_bound S g (hg (l t)) (hlarge t t.property)
      _ ≤ modelVariance S g ^ π.parts.card := by
        simpa only [Fintype.card_coe, modelVariance, localVariance] using
          (sum_embedding_prod_le (α := ↥π.parts) (localVariance S g) (localVariance_nonneg S g))
  · rename_i hlarge
    push Not at hlarge
    obtain ⟨t, ht, hs⟩ := hlarge
    have htpos := card_pos.mpr (π.nonempty_of_mem_parts ht)
    have hone : t.card = 1 := by omega
    have hz (l : ↥π.parts ↪ ↥P.primes) :
        tupleMoment S g (PositionPartition.labelledEquiv _ ⟨π, l⟩) = 0 := by
      rw [labelled_tuple_moment]
      exact prod_eq_zero (mem_univ (⟨t, ht⟩ : ↥π.parts))
        (by simp only [hone, local_moment_one])
    simp only [hz, abs_zero, sum_const_zero, le_refl]

private theorem nonpaired_model_bound (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (k : ℕ) :
    (∑ u : PrimeTuple P k, if ∀ p ∈ support u, multiplicity u p = 2 then 0 else |tupleMoment S g u|) ≤
    (Fintype.card (PositionPartition k) : ℝ) * (1 + modelVariance S g) ^ ((k - 1) / 2) := by
  let bound := (1 + modelVariance S g) ^ ((k - 1) / 2)
  have hv := modelVariance_nonneg S g
  have hbound : 0 ≤ bound := pow_nonneg (by linarith) _
  change _ ≤ _ * bound
  rw [sum_by_partition]
  calc
    _ ≤ ∑ _π : PositionPartition k, bound := by
      refine sum_le_sum fun π _ ↦ ?_
      simp only [labelled_forall_multiplicity (f := (· = 2))]
      apply (nonpaired_partition_bound S g hg π).trans
      split
      · rename_i h
        obtain ⟨hle, heq⟩ := no_singletons_support π h.1
        have hne : 2 * π.parts.card ≠ k := fun hsize ↦ h.2 (heq.mp hsize)
        have hsize : π.parts.card ≤ (k - 1) / 2 := by omega
        exact
          (pow_le_pow_left₀ hv (by linarith : modelVariance S g ≤ 1 + modelVariance S g) _).trans
            (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + modelVariance S g) hsize)
      · exact hbound
    _ = _ := by simp

private theorem nonpaired_model_by_size (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (k : ℕ) :
    (∑ u : PrimeTuple P k, if ∀ p ∈ support u, multiplicity u p = 2 then 0 else |tupleMoment S g u|) ≤
      ∑ s ∈ range ((k - 1) / 2 + 1),
        (Fintype.card (NonSingletonPartitions k s) : ℝ) * modelVariance S g ^ s := by
  let active := (univ : Finset (PositionPartition k)).filter fun π ↦
    (∀ t ∈ π.parts, 2 ≤ t.card) ∧ ¬ (∀ t ∈ π.parts, t.card = 2)
  let v := modelVariance S g
  rw [sum_by_partition]
  simp only [labelled_forall_multiplicity (f := (· = 2))]
  refine (sum_le_sum fun π _ ↦ nonpaired_partition_bound S g hg π).trans ?_
  change (∑ π : PositionPartition k, if (∀ t ∈ π.parts, 2 ≤ t.card) ∧
    ¬ (∀ t ∈ π.parts, t.card = 2) then v ^ π.parts.card else 0) ≤ _
  rw [← sum_filter]
  have hsizes (π : PositionPartition k) (hπ : π ∈ active) :
      π.parts.card ∈ range ((k - 1) / 2 + 1) := by
    have h := (mem_filter.mp hπ).2
    obtain ⟨hle, heq⟩ := no_singletons_support π h.1
    have hne : 2 * π.parts.card ≠ k := fun hs ↦ h.2 (heq.mp hs)
    exact mem_range.mpr (by omega)
  change (∑ π ∈ active, v ^ π.parts.card) ≤ _
  rw [← sum_fiberwise_of_maps_to hsizes]
  refine sum_le_sum fun s _ ↦ ?_
  calc
    _ = ∑ _π ∈ active with _π.parts.card = s, v ^ s := by
      exact sum_congr rfl fun π hπ ↦ by rw [(mem_filter.mp hπ).2]
    _ ≤ ∑ _π ∈ (univ : Finset (PositionPartition k)) with
        _π.parts.card = s ∧ ∀ t ∈ _π.parts, 2 ≤ t.card, v ^ s := by
      refine sum_le_sum_of_subset_of_nonneg (fun π hπ ↦ ?_) (fun _ _ _ ↦ pow_nonneg (modelVariance_nonneg S g) _)
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hπ).2, (mem_filter.mp (mem_filter.mp hπ).1).2.1⟩
    _ = _ := by
      rw [Fintype.card_subtype]
      simp only [sum_const, nsmul_eq_mul, v]

private theorem nonpaired_model_uniform (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (m δ a : ℕ) (ha : a ≤ m)
    (hsize : (2 * m + δ - 1) / 2 = m - a)
    (hv : ((2 * m + δ : ℕ) : ℝ) ^ 3 ≤ modelVariance S g) :
    (∑ u : PrimeTuple P (2 * m + δ),
      if ∀ p ∈ support u, multiplicity u p = 2 then 0 else |tupleMoment S g u|) ≤
      2 * (((2 * m + δ).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ))) *
        ((2 * m + δ : ℕ) : ℝ) ^ (3 * a + δ) * modelVariance S g ^ (m - a) := by
  let k := 2 * m + δ
  let V := modelVariance S g
  let C : ℝ := (k.factorial : ℝ) / (2 ^ m * (m.factorial : ℝ))
  let D := C * (k : ℝ) ^ (3 * a + δ) * V ^ (m - a)
  have hV : 0 ≤ V := modelVariance_nonneg S g
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  change _ ≤ 2 * C * (k : ℝ) ^ (3 * a + δ) * V ^ (m - a)
  calc
    _ ≤ ∑ s ∈ range (m - a + 1), (Fintype.card (NonSingletonPartitions k s) : ℝ) * V ^ s := by
      simpa only [hsize, k, V] using nonpaired_model_by_size S g hg k
    _ = ∑ j ∈ range (m - a + 1),
        (Fintype.card (NonSingletonPartitions k (m - a - j)) : ℝ) * V ^ (m - a - j) := by
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun s ↦ (Fintype.card (NonSingletonPartitions k s) : ℝ) * V ^ s)
          (m - a + 1)).symm
    _ ≤ ∑ j ∈ range (m - a + 1), D * (1 / 2 : ℝ) ^ j := by
      refine sum_le_sum fun j hj ↦ ?_
      have hj' : j ≤ m - a := by have := mem_range.mp hj; omega
      let s := m - a - j
      have hs : s ≤ m := by dsimp [s]; omega
      have hd : m - s + (k - 2 * s) = 3 * j + (3 * a + δ) := by dsimp [s, k]; omega
      have hfac : 2 ^ j ≤ (k - 2 * s).factorial := by
        calc
          _ ≤ 2 ^ j * j.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ ≤ (2 * j).factorial := Nat.two_pow_mul_factorial_le_factorial_two_mul j
          _ ≤ _ := Nat.factorial_le (by dsimp [k, s]; omega)
      have hb := nonSingleton_card_mul_factorial_le k m s hs (by dsimp [k]; omega)
      rw [hd] at hb
      change (Fintype.card (NonSingletonPartitions k s) : ℝ) * V ^ s ≤ _
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ j)]
      have hkpow : ((k : ℝ) ^ 3) ^ j ≤ V ^ j := pow_le_pow_left₀ (by positivity) hv _
      calc
        _ = ((Fintype.card (NonSingletonPartitions k s) : ℝ) * 2 ^ j) * V ^ s := by ring
        _ ≤ ((Fintype.card (NonSingletonPartitions k s) : ℝ) * (k - 2 * s).factorial) * V ^ s := by
          gcongr
          exact_mod_cast hfac
        _ ≤ (C * (k : ℝ) ^ (3 * j + (3 * a + δ))) * V ^ s :=
          mul_le_mul_of_nonneg_right hb (pow_nonneg hV _)
        _ = (C * (k : ℝ) ^ (3 * a + δ)) * (((k : ℝ) ^ 3) ^ j * V ^ s) := by
          rw [pow_add, pow_mul]; ring
        _ ≤ (C * (k : ℝ) ^ (3 * a + δ)) * (V ^ j * V ^ s) := by
          gcongr
        _ = D := by rw [← pow_add, show j + s = m - a by dsimp [s]; omega]
    _ = D * (∑ j ∈ range (m - a + 1), (1 / 2 : ℝ) ^ j) := by rw [mul_sum]
    _ ≤ _ := by
      have hgeom : (∑ j ∈ range (m - a + 1), (1 / 2 : ℝ) ^ j) ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, div_neg, ← neg_div]
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)).2
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - a + 1) := by positivity
        linarith
      calc
        _ ≤ D * 2 := mul_le_mul_of_nonneg_left hgeom hD
        _ = _ := by unfold D; ring

private theorem weighted_pair_error (S : Data P) (g : ↥P.primes → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (m : ℕ) :
    |injectiveSum (localVariance S g) m - modelVariance S g ^ m| ≤
      (m.choose 2 : ℝ) * modelVariance S g ^ (m - 1) := by
  rw [abs_sub_comm]
  have hV := modelVariance_nonneg S g
  by_cases hm : m ≤ 1
  · have hz := weighted_collision_eq_zero (localVariance S g) hm
    change modelVariance S g ^ m - injectiveSum (localVariance S g) m = 0 at hz
    rw [hz, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hV _)
  obtain ⟨hnonneg, hbound⟩ := weighted_collision_bound (localVariance S g) (localVariance_nonneg S g)
    m (by omega)
  change 0 ≤ modelVariance S g ^ m - injectiveSum (localVariance S g) m at hnonneg
  rw [abs_of_nonneg hnonneg]
  have hsquares : (∑ p, localVariance S g p ^ 2) ≤ modelVariance S g := by
    refine sum_le_sum fun p _ ↦ ?_
    rw [pow_two]
    exact mul_le_of_le_one_right (localVariance_nonneg S g p) (local_variance_le_one S g p (hg p))
  calc
    _ ≤ (m.choose 2 : ℝ) * (∑ p, localVariance S g p ^ 2) * modelVariance S g ^ (m - 2) := hbound
    _ ≤ (m.choose 2 : ℝ) * modelVariance S g * modelVariance S g ^ (m - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg _))
        (pow_nonneg hV _)
    _ = (m.choose 2 : ℝ) * modelVariance S g ^ (m - 1) := by
      rw [show m - 1 = m - 2 + 1 by omega, pow_succ]
      ring

noncomputable def evenRemainder (m : ℕ) : ℝ :=
  Fintype.card (PositionPartition (2 * m)) +
    |gaussianMomentCoeff (2 * m)| * (m.choose 2 : ℝ)

noncomputable def oddRemainder (m : ℕ) : ℝ := Fintype.card (PositionPartition (2 * m + 1))

theorem evenRemainder_nonneg (m : ℕ) : 0 ≤ evenRemainder m := by
  unfold evenRemainder
  positivity

theorem oddRemainder_nonneg (m : ℕ) : 0 ≤ oddRemainder m := by
  unfold oddRemainder
  positivity

private theorem even_model_split (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ) :
    model S g (2 * m) - gaussianMomentCoeff (2 * m) * injectiveSum (localVariance S g) m =
      ∑ u : PrimeTuple P (2 * m), if ∀ p ∈ support u, multiplicity u p = 2
        then 0 else tupleMoment S g u := by
  rw [← paired_model, model, ← sum_sub_distrib]
  refine sum_congr rfl fun u _ ↦ ?_
  by_cases h : ∀ p ∈ support u, multiplicity u p = 2
  · simp only [if_pos h, sub_self]
  · simp only [if_neg h, sub_zero]

theorem model_even (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1) (m : ℕ) :
    |model S g (2 * m) - gaussianMomentCoeff (2 * m) * modelVariance S g ^ m| ≤
      evenRemainder m * (1 + modelVariance S g) ^ (m - 1) := by
  let c := gaussianMomentCoeff (2 * m)
  have hrest : |model S g (2 * m) - c * injectiveSum (localVariance S g) m| ≤
      (Fintype.card (PositionPartition (2 * m)) : ℝ) * (1 + modelVariance S g) ^ (m - 1) := by
    rw [even_model_split S g m]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [apply_ite abs, abs_zero, show (2 * m - 1) / 2 = m - 1 by omega] using
      nonpaired_model_bound S g hg (2 * m)
  have hpair :
      |c * injectiveSum (localVariance S g) m - c * modelVariance S g ^ m| ≤
        |c| * (m.choose 2 : ℝ) * (1 + modelVariance S g) ^ (m - 1) := by
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((weighted_pair_error S g hg m).trans ?_) (abs_nonneg _)
    have hV := modelVariance_nonneg S g
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV (by linarith) _) (Nat.cast_nonneg _)
  exact (abs_sub_le _ (c * injectiveSum (localVariance S g) m) _).trans
    (by simpa only [evenRemainder, add_mul] using add_le_add hrest hpair)

theorem model_odd (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1) (m : ℕ) :
    |model S g (2 * m + 1)| ≤ oddRemainder m * (1 + modelVariance S g) ^ m := by
  have hno (u : PrimeTuple P (2 * m + 1)) : ¬ ∀ p ∈ support u, multiplicity u p = 2 := by
    intro hpair
    have heq := (no_singletons_card_le u (fun p hp ↦ (hpair p hp).ge)).2.mpr hpair
    omega
  refine (abs_sum_le_sum_abs (fun u : PrimeTuple P (2 * m + 1) ↦ tupleMoment S g u) univ).trans ?_
  simpa only [hno, if_false, show (2 * m + 1 - 1) / 2 = m by omega, oddRemainder] using
    nonpaired_model_bound S g hg (2 * m + 1)

/-- S03. The even fixed-order sieve estimate for weights bounded in modulus by one. -/
theorem weighted_even (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1) (m : ℕ) :
    |momentSum S g (2 * m) -
      S.size * (gaussianMomentCoeff (2 * m) * modelVariance S g ^ m)| ≤
      S.size * (evenRemainder m * (1 + modelVariance S g) ^ (m - 1)) +
        (mass S + (2 * m : ℕ)) ^ (2 * m) * errorSum S (2 * m) := by
  have hcount := moment_comparison S g zero_le_one hg (2 * m)
  simp only [one_pow, one_mul] at hcount
  have hmodel := mul_le_mul_of_nonneg_left (model_even S g hg m) (Nat.cast_nonneg S.size)
  calc
    _ ≤ |momentSum S g (2 * m) - S.size * model S g (2 * m)| +
        |S.size * model S g (2 * m) -
          S.size * (gaussianMomentCoeff (2 * m) * modelVariance S g ^ m)| := abs_sub_le _ _ _
    _ ≤ _ := by
      rw [← mul_sub, abs_mul, Nat.abs_cast]
      exact (add_le_add hcount hmodel).trans_eq (add_comm ..)

/-- S04. The odd fixed-order sieve estimate, with no pairing main term. -/
theorem weighted_odd (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1) (m : ℕ) :
    |momentSum S g (2 * m + 1)| ≤
      S.size * (oddRemainder m * (1 + modelVariance S g) ^ m) +
        (mass S + (2 * m + 1 : ℕ)) ^ (2 * m + 1) * errorSum S (2 * m + 1) := by
  have hcount := moment_comparison S g zero_le_one hg (2 * m + 1)
  simp only [one_pow, one_mul] at hcount
  have hmodel := mul_le_mul_of_nonneg_left (model_odd S g hg m) (Nat.cast_nonneg S.size)
  calc
    _ ≤ |momentSum S g (2 * m + 1) - S.size * model S g (2 * m + 1)| +
        |S.size * model S g (2 * m + 1)| := by simpa only [sub_zero] using
          (abs_sub_le (momentSum S g (2 * m + 1)) (S.size * model S g (2 * m + 1)) 0)
    _ ≤ _ := by
      rw [abs_mul, Nat.abs_cast]
      exact (add_le_add hcount hmodel).trans_eq (add_comm ..)

private theorem centered_scale (S : Data P) (g : ↥P.primes → ℝ) (M : ℝ) (a : ℕ) :
    centered S (fun p ↦ M * g p) a = M * centered S g a := by
  simp only [centered, mul_sum, mul_assoc]

private theorem momentSum_scale (S : Data P) (g : ↥P.primes → ℝ) (M : ℝ) (k : ℕ) :
    momentSum S (fun p ↦ M * g p) k = M ^ k * momentSum S g k := by
  simp only [momentSum, centered_scale, mul_pow, mul_sum]

private theorem modelVariance_scale (S : Data P) (g : ↥P.primes → ℝ) (M : ℝ) :
    modelVariance S (fun p ↦ M * g p) = M ^ 2 * modelVariance S g := by
  simp only [modelVariance, mul_pow, mul_assoc, mul_sum]

private theorem normalize_weights {g : ↥P.primes → ℝ} {M : ℝ} (hM : 0 < M)
    (hg : ∀ p, |g p| ≤ M) : ∀ p, |g p / M| ≤ 1 := by
  intro p
  rw [abs_div, abs_of_pos hM, div_le_one hM]
  exact hg p

/-- S07. Even fixed-order moments for arbitrary bounded weights. -/
theorem weighted_even_scaled (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 < M) (hg : ∀ p, |g p| ≤ M) (m : ℕ) :
    |momentSum S g (2 * m) - S.size * (gaussianMomentCoeff (2 * m) * modelVariance S g ^ m)| ≤
      M ^ (2 * m) * (S.size * (evenRemainder m *
        (1 + modelVariance S (fun p ↦ g p / M)) ^ (m - 1)) +
        (mass S + (2 * m : ℕ)) ^ (2 * m) * errorSum S (2 * m)) := by
  let unitWeight (p : ↥P.primes) := g p / M
  have hval : (fun p ↦ M * unitWeight p) = g := funext fun _ ↦ by dsimp [unitWeight]; field_simp
  have hm := momentSum_scale S unitWeight M (2 * m)
  have hv := modelVariance_scale S unitWeight M
  rw [hval] at hm hv
  rw [hm, hv, mul_pow, ← pow_mul]
  have hr : S.size * (gaussianMomentCoeff (2 * m) * (M ^ (2 * m) * modelVariance S unitWeight ^ m)) =
      M ^ (2 * m) * (S.size * (gaussianMomentCoeff (2 * m) * modelVariance S unitWeight ^ m)) := by ring
  rw [hr, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hM.le _)]
  exact mul_le_mul_of_nonneg_left (weighted_even S unitWeight (normalize_weights hM hg) m)
    (pow_nonneg hM.le _)

/-- S08. Odd fixed-order moments for arbitrary bounded weights. -/
theorem weighted_odd_scaled (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 < M) (hg : ∀ p, |g p| ≤ M) (m : ℕ) :
    |momentSum S g (2 * m + 1)| ≤
      M ^ (2 * m + 1) * (S.size * (oddRemainder m *
        (1 + modelVariance S (fun p ↦ g p / M)) ^ m) +
        (mass S + (2 * m + 1 : ℕ)) ^ (2 * m + 1) * errorSum S (2 * m + 1)) := by
  let unitWeight (p : ↥P.primes) := g p / M
  have hval : (fun p ↦ M * unitWeight p) = g := funext fun _ ↦ by dsimp [unitWeight]; field_simp
  have hm := momentSum_scale S unitWeight M (2 * m + 1)
  rw [hval] at hm
  rw [hm, abs_mul, abs_of_nonneg (pow_nonneg hM.le _)]
  exact mul_le_mul_of_nonneg_left (weighted_odd S unitWeight (normalize_weights hM hg) m)
    (pow_nonneg hM.le _)

/-- Even model moments have a remainder with an absolute constant, uniform in the order. -/
theorem model_even_uniform (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1)
    (m : ℕ) (hm : 0 < m) (hv : ((2 * m : ℕ) : ℝ) ^ 3 ≤ modelVariance S g) :
    |model S g (2 * m) - gaussianMomentCoeff (2 * m) * modelVariance S g ^ m| ≤
      3 * gaussianMomentCoeff (2 * m) * ((2 * m : ℕ) : ℝ) ^ 3 *
        modelVariance S g ^ (m - 1) := by
  let c := gaussianMomentCoeff (2 * m)
  let V := modelVariance S g
  let K : ℝ := (2 * m : ℕ)
  have hc : 0 ≤ c := by rw [show c = _ from (pairing_count_real m).symm]; positivity
  have hV : 0 ≤ V := modelVariance_nonneg S g
  have hrest : |model S g (2 * m) - c * injectiveSum (localVariance S g) m| ≤
      2 * c * K ^ 3 * V ^ (m - 1) := by
    rw [even_model_split S g m]
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [apply_ite abs, abs_zero]
    have h := nonpaired_model_uniform S g hg m 0 1 (by omega) (by omega) hv
    have hcoeff : c = ((2 * m).factorial : ℝ) / (2 ^ m * (m.factorial : ℝ)) := by
      unfold c gaussianMomentCoeff
      rw [if_pos (even_two_mul m), show 2 * m / 2 = m by omega]
    rw [hcoeff]
    exact h
  have hchoose : (m.choose 2 : ℝ) ≤ K ^ 3 := by
    have hK : 1 ≤ K := by unfold K; exact_mod_cast (show 1 ≤ 2 * m by omega)
    calc
      _ ≤ (m : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow m 2
      _ ≤ K ^ 2 := pow_le_pow_left₀ (by positivity) (by unfold K; exact_mod_cast (show m ≤ 2 * m by omega)) _
      _ ≤ _ := pow_le_pow_right₀ hK (by decide)
  have hpair : |c * injectiveSum (localVariance S g) m - c * V ^ m| ≤ c * K ^ 3 * V ^ (m - 1) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
    calc
      _ ≤ c * ((m.choose 2 : ℝ) * V ^ (m - 1)) :=
        mul_le_mul_of_nonneg_left (weighted_pair_error S g hg m) hc
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hchoose (pow_nonneg hV _)) hc
  calc
    _ ≤ |model S g (2 * m) - c * injectiveSum (localVariance S g) m| +
        |c * injectiveSum (localVariance S g) m - c * V ^ m| := abs_sub_le _ _ _
    _ ≤ 2 * c * K ^ 3 * V ^ (m - 1) + c * K ^ 3 * V ^ (m - 1) := add_le_add hrest hpair
    _ = _ := by change _ = 3 * c * K ^ 3 * V ^ (m - 1); ring

/-- For odd order, an equivalent form of the paper's uniform bound uses the preceding
even Gaussian coefficient. -/
theorem model_odd_uniform (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1)
    (m : ℕ) (hv : ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ modelVariance S g) :
    |model S g (2 * m + 1)| ≤
      2 * gaussianMomentCoeff (2 * m) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * modelVariance S g ^ m := by
  have hno (u : PrimeTuple P (2 * m + 1)) : ¬ ∀ p ∈ support u, multiplicity u p = 2 := by
    intro hp
    have he := (no_singletons_card_le u (fun p hm ↦ (hp p hm).ge)).2.mpr hp
    omega
  refine (abs_sum_le_sum_abs (fun u : PrimeTuple P (2 * m + 1) ↦ tupleMoment S g u) univ).trans ?_
  have h := nonpaired_model_uniform S g hg m 1 0 (by omega) (by omega) hv
  simp only [hno, if_false, Nat.sub_zero] at h
  refine h.trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, gaussianMomentCoeff, if_pos (even_two_mul m),
    show 2 * m / 2 = m by omega]
  ring

private theorem variance_le_mass (S : Data P) (g : ↥P.primes → ℝ) (hg : ∀ p, |g p| ≤ 1) :
    modelVariance S g ≤ mass S := by
  refine sum_le_sum fun p _ ↦ ?_
  have hb := S.density_nonneg p
  have hv : 0 ≤ S.density p * (1 - S.density p) :=
    mul_nonneg hb (sub_nonneg.mpr (S.density_le_one p))
  have hsq : g p ^ 2 ≤ 1 := by
    rw [← sq_abs, ← one_pow 2]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg p) _
  exact (mul_le_of_le_one_left hv hsq).trans (mul_le_of_le_one_right hb (by linarith))

/-- Uniform even-order sieve estimate, with explicit constants and weight bound. -/
theorem weighted_even_uniform (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ) (hm : 0 < m)
    {M : ℝ} (hM : 0 < M) (hg : ∀ p, |g p| ≤ M)
    (hv : ((2 * m : ℕ) : ℝ) ^ 3 * M ^ 2 ≤ modelVariance S g) :
    |momentSum S g (2 * m) - S.size * (gaussianMomentCoeff (2 * m) * modelVariance S g ^ m)| ≤
      S.size * (3 * gaussianMomentCoeff (2 * m) * ((2 * m : ℕ) : ℝ) ^ 3 * M ^ 2 *
        modelVariance S g ^ (m - 1)) +
      Real.exp 1 * M ^ (2 * m) * mass S ^ (2 * m) * errorSum S (2 * m) := by
  let w := fun p ↦ g p / M
  have hw := normalize_weights hM hg
  have hgw : g = (fun p ↦ M * w p) := by
    funext p
    exact (mul_div_cancel₀ (g p) hM.ne').symm
  have hvar : modelVariance S g = M ^ 2 * modelVariance S w := by
    conv_lhs => rw [hgw]
    exact modelVariance_scale S w M
  have hvw : ((2 * m : ℕ) : ℝ) ^ 3 ≤ modelVariance S w := by
    rw [hvar, mul_comm (M ^ 2)] at hv
    exact (mul_le_mul_iff_left₀ (pow_pos hM 2)).mp hv
  have hcount := moment_comparison_uniform S w zero_le_one hw (show 0 < 2 * m by omega)
    (hvw.trans (variance_le_mass S w hw))
  simp only [one_pow, mul_one] at hcount
  have hmodel := mul_le_mul_of_nonneg_left (model_even_uniform S w hw m hm hvw) (Nat.cast_nonneg S.size)
  have hall := (abs_sub_le (momentSum S w (2 * m)) (S.size * model S w (2 * m))
    (S.size * (gaussianMomentCoeff (2 * m) * modelVariance S w ^ m))).trans
    (add_le_add hcount (by simpa only [← mul_sub, abs_mul, Nat.abs_cast] using hmodel))
  have hmoment : momentSum S g (2 * m) = M ^ (2 * m) * momentSum S w (2 * m) := by
    conv_lhs => rw [hgw]
    exact momentSum_scale S w M _
  rw [hmoment, hvar, mul_pow, ← pow_mul]
  have hmain : (S.size : ℝ) * (gaussianMomentCoeff (2 * m) *
        (M ^ (2 * m) * modelVariance S w ^ m)) =
      M ^ (2 * m) * (S.size * (gaussianMomentCoeff (2 * m) * modelVariance S w ^ m)) := by ring
  rw [hmain, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hM.le _)]
  refine (mul_le_mul_of_nonneg_left hall (pow_nonneg hM.le _)).trans_eq ?_
  rw [mul_pow, ← pow_mul, show 2 * m = 2 + 2 * (m - 1) by omega, pow_add]
  ring

/-- Uniform odd-order sieve estimate, in terms of the preceding even coefficient. -/
theorem weighted_odd_uniform (S : Data P) (g : ↥P.primes → ℝ) (m : ℕ)
    {M : ℝ} (hM : 0 < M) (hg : ∀ p, |g p| ≤ M)
    (hv : ((2 * m + 1 : ℕ) : ℝ) ^ 3 * M ^ 2 ≤ modelVariance S g) :
    |momentSum S g (2 * m + 1)| ≤
      S.size * (2 * gaussianMomentCoeff (2 * m) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 * M *
        modelVariance S g ^ m) +
      Real.exp 1 * M ^ (2 * m + 1) * mass S ^ (2 * m + 1) * errorSum S (2 * m + 1) := by
  let w := fun p ↦ g p / M
  have hw := normalize_weights hM hg
  have hgw : g = (fun p ↦ M * w p) := by
    funext p
    exact (mul_div_cancel₀ (g p) hM.ne').symm
  have hvar : modelVariance S g = M ^ 2 * modelVariance S w := by
    conv_lhs => rw [hgw]
    exact modelVariance_scale S w M
  have hvw : ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ modelVariance S w := by
    rw [hvar, mul_comm (M ^ 2)] at hv
    exact (mul_le_mul_iff_left₀ (pow_pos hM 2)).mp hv
  have hcount := moment_comparison_uniform S w zero_le_one hw (show 0 < 2 * m + 1 by omega)
    (hvw.trans (variance_le_mass S w hw))
  simp only [one_pow, mul_one] at hcount
  have hmodel := mul_le_mul_of_nonneg_left (model_odd_uniform S w hw m hvw) (Nat.cast_nonneg S.size)
  have hall := (abs_sub_le (momentSum S w (2 * m + 1)) (S.size * model S w (2 * m + 1)) 0).trans
    (add_le_add hcount (by simpa only [sub_zero, abs_mul, Nat.abs_cast] using hmodel))
  have hmoment : momentSum S g (2 * m + 1) = M ^ (2 * m + 1) * momentSum S w (2 * m + 1) := by
    conv_lhs => rw [hgw]
    exact momentSum_scale S w M _
  rw [hmoment, hvar, abs_mul, abs_of_nonneg (pow_nonneg hM.le _)]
  have hh := mul_le_mul_of_nonneg_left hall (pow_nonneg hM.le (2 * m + 1))
  simp only [sub_zero] at hh
  refine hh.trans_eq ?_
  rw [mul_pow, ← pow_mul, pow_succ M (2 * m)]
  ring

/-- The unweighted sieve proposition is the constant-one case. -/
theorem unweighted_even_uniform (S : Data P) (m : ℕ) (hm : 0 < m)
    (hv : ((2 * m : ℕ) : ℝ) ^ 3 ≤ modelVariance S (fun _ ↦ 1)) :
    |momentSum S (fun _ ↦ 1) (2 * m) -
        S.size * (gaussianMomentCoeff (2 * m) * modelVariance S (fun _ ↦ 1) ^ m)| ≤
      S.size * (3 * gaussianMomentCoeff (2 * m) * ((2 * m : ℕ) : ℝ) ^ 3 *
        modelVariance S (fun _ ↦ 1) ^ (m - 1)) +
      Real.exp 1 * mass S ^ (2 * m) * errorSum S (2 * m) := by
  simpa only [one_pow, mul_one] using
    weighted_even_uniform S (fun _ ↦ 1) m hm zero_lt_one (fun _ ↦ abs_one.le)
      (by simpa only [one_pow, mul_one] using hv)

/-- The odd unweighted sieve estimate. -/
theorem unweighted_odd_uniform (S : Data P) (m : ℕ)
    (hv : ((2 * m + 1 : ℕ) : ℝ) ^ 3 ≤ modelVariance S (fun _ ↦ 1)) :
    |momentSum S (fun _ ↦ 1) (2 * m + 1)| ≤
      S.size * (2 * gaussianMomentCoeff (2 * m) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 *
        modelVariance S (fun _ ↦ 1) ^ m) +
      Real.exp 1 * mass S ^ (2 * m + 1) * errorSum S (2 * m + 1) := by
  simpa only [one_pow, mul_one] using
    weighted_odd_uniform S (fun _ ↦ 1) m zero_lt_one (fun _ ↦ abs_one.le)
      (by simpa only [one_pow, mul_one] using hv)

end ErdosKac.Sieve
