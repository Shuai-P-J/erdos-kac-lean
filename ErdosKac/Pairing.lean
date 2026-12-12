import ErdosKac.Partitions
import Mathlib.Data.Fintype.Perm

namespace ErdosKac

open Finset Function
open scoped Classical

/-- C03. Unordered pair partitions on the labelled set of 2m positions, GS (10). -/
abbrev PairPartitions (m : ℕ) := {π : PositionPartition (2 * m) //
  ∀ s ∈ π.parts, s.card = 2}

theorem pair_block_count {m : ℕ} (π : PairPartitions m) : π.val.parts.card = m := by
  have h := (no_singletons_support π.val (fun s hs ↦ (π.property s hs).ge)).2.mpr π.property
  omega

private abbrev PairOrders (m : ℕ) :=
  Σ π : PairPartitions m, (↥π.val.parts ≃ Fin m) × (∀ t : ↥π.val.parts, ↥t.val ≃ Fin 2)

private noncomputable def enumerateBlocks {k : ℕ} (π : PositionPartition k) :
    Fin k ≃ Σ t : ↥π.parts, ↥t.val :=
  (Equiv.subtypeUnivEquiv (fun i ↦ mem_univ i)).symm.trans π.equivSigmaParts

private noncomputable def orderPairs {m : ℕ} (d : PairOrders m) :
    Fin (2 * m) ≃ Fin m × Fin 2 :=
  (enumerateBlocks d.1.val).trans
    ((d.2.1.sigmaCongr fun t ↦ d.2.2 t).trans (Equiv.sigmaEquivProd _ _))

private theorem orderPairs_fst {m : ℕ} (d : PairOrders m) (i : Fin (2 * m)) :
    (orderPairs d i).1 = d.2.1 (d.1.val.block i) := rfl

private theorem orderPairs_bijective (m : ℕ) : Bijective (@orderPairs m) := by
  constructor
  · rintro ⟨π, l, e⟩ ⟨ρ, r, d⟩ h
    have hl (i) : l (π.val.block i) = r (ρ.val.block i) :=
      congrArg (fun f : Fin (2 * m) ≃ Fin m × Fin 2 ↦ (f i).1) h
    have hp : π = ρ := Subtype.ext (PositionPartition.eq_of_blocks fun i j ↦ by
      rw [← l.injective.eq_iff, ← r.injective.eq_iff, hl i, hl j])
    subst ρ
    have hl' : l = r := Equiv.ext fun t ↦ by
      obtain ⟨i, rfl⟩ := π.val.block_surjective t
      exact hl i
    subst r
    have hd : e = d := funext fun t ↦ Equiv.ext fun x ↦ by
      have he := congrArg (fun f : Fin (2 * m) ≃ Fin m × Fin 2 ↦
        (f ((enumerateBlocks π.val).symm ⟨t, x⟩)).2) h
      simpa [orderPairs, Equiv.trans_apply, Equiv.sigmaCongr, Equiv.sigmaEquivProd] using he
    subst d
    rfl
  · intro e
    let f (i : Fin (2 * m)) := (e i).1
    obtain ⟨⟨π, l⟩, h⟩ := (PositionPartition.labelledEquiv (k := 2 * m) (Fin m)).surjective f
    have hl (i) : l (π.block i) = (e i).1 := congrFun h i
    have hl' : Surjective l := fun j ↦
      ⟨π.block (e.symm (j, 0)), by rw [hl, e.apply_symm_apply]⟩
    let labels : ↥π.parts ≃ Fin m := Equiv.ofBijective l ⟨l.injective, hl'⟩
    let view := (enumerateBlocks π).symm.trans e
    have hv (t : ↥π.parts) (x : ↥t.val) : (view ⟨t, x⟩).1 = l t := by
      have hi : π.block ((enumerateBlocks π).symm ⟨t, x⟩) = t :=
        congrArg Sigma.fst ((enumerateBlocks π).apply_symm_apply ⟨t, x⟩)
      exact (hl _).symm.trans (congrArg l hi)
    let orient (t : ↥π.parts) : ↥t.val ≃ Fin 2 :=
      Equiv.ofBijective (fun x ↦ (view ⟨t, x⟩).2) (by
        constructor
        · intro x y hxy
          have he : view ⟨t, x⟩ = view ⟨t, y⟩ :=
            Prod.ext ((hv t x).trans (hv t y).symm) hxy
          simpa using view.injective he
        · intro j
          obtain ⟨⟨s, x⟩, hx⟩ := view.surjective (l t, j)
          have hs : s = t := l.injective ((hv s x).symm.trans (congrArg Prod.fst hx))
          subst s
          exact ⟨x, congrArg Prod.snd hx⟩)
    have hπ : ∀ s ∈ π.parts, s.card = 2 := fun s hs ↦
      s.card_eq_of_equiv_fin (orient ⟨s, hs⟩)
    refine ⟨⟨⟨π, hπ⟩, labels, orient⟩, Equiv.ext fun i ↦ Prod.ext (hl i) ?_⟩
    change (view (enumerateBlocks π i)).2 = (e i).2
    simp [view]

/-- C03. Ordering the blocks and the two positions in each block gives all bijective arrays. -/
theorem pairing_count (m : ℕ) :
    Nat.card (PairPartitions m) * 2 ^ m * m.factorial = (2 * m).factorial := by
  classical
  let σ := Equiv.ofBijective (@orderPairs m) (orderPairs_bijective m)
  let e : Fin (2 * m) ≃ Fin m × Fin 2 :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  have h := Fintype.card_congr σ
  rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_sigma] at h
  have hc (π : PairPartitions m) :
      Fintype.card ((↥π.val.parts ≃ Fin m) × (∀ t : ↥π.val.parts, ↥t.val ≃ Fin 2)) =
        m.factorial * 2 ^ m := by
    have hparts : Fintype.card ↥π.val.parts = m := by simp [pair_block_count π]
    rw [Fintype.card_prod, Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using hparts)),
      hparts, Fintype.card_pi]
    have horient (t : ↥π.val.parts) : Fintype.card (↥t.val ≃ Fin 2) = 2 := by
      rw [Fintype.card_equiv (t.val.equivFinOfCardEq (π.property t.val t.property))]
      simp [π.property t.val t.property]
    simp [horient, pair_block_count π]
  simpa [hc, Nat.card_eq_fintype_card, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using h

/-- The factorial quotient counts pair partitions for every order, including zero. -/
theorem pairing_count_eq_div (m : ℕ) :
    Nat.card (PairPartitions m) = (2 * m).factorial / (2 ^ m * m.factorial) := by
  rw [← pairing_count, mul_assoc, Nat.mul_div_cancel _ (by positivity)]

noncomputable def injectiveWeight (P : PrimeSet) (m : ℕ) : ℝ :=
  ∑ q : Fin m ↪ ↥P.primes, ∏ i, varianceWeight (q i)

theorem pairing_count_real (m : ℕ) :
    (Nat.card (PairPartitions m) : ℝ) = gaussianMomentCoeff (2 * m) := by
  unfold gaussianMomentCoeff
  rw [if_pos (even_two_mul m), show (2 * m) / 2 = m by omega]
  apply (eq_div_iff (by positivity)).2
  rw [← mul_assoc]
  exact_mod_cast pairing_count m

private theorem pair_weight (P : PrimeSet) (m : ℕ) (π : PairPartitions m) :
    (∑ l : ↥π.val.parts ↪ ↥P.primes,
      tupleMean (PositionPartition.labelledEquiv _ ⟨π.val, l⟩)) = injectiveWeight P m := by
  classical
  let e := π.val.parts.equivFinOfCardEq (pair_block_count π)
  unfold injectiveWeight
  refine Fintype.sum_equiv (Equiv.embeddingCongr e (Equiv.refl _)) _ _ fun l ↦ ?_
  rw [labelled_tupleMean]
  refine Fintype.prod_equiv e _ _ fun t ↦ ?_
  simp [Equiv.embeddingCongr, π.property t.val t.property, local_moment_two, e]

/-- C04. The tuples with only pairs contribute the labelled pairing sum, GS (10). -/
theorem paired_weighted_sum (P : PrimeSet) (m : ℕ) :
    (∑ u : PrimeTuple P (2 * m), if ∀ p ∈ support u, multiplicity u p = 2 then tupleMean u else 0) =
      gaussianMomentCoeff (2 * m) * injectiveWeight P m := by
  classical
  rw [sum_by_partition]
  calc
    _ = ∑ π : PositionPartition (2 * m), if ∀ t ∈ π.parts, t.card = 2 then
          ∑ l : ↥π.parts ↪ ↥P.primes, tupleMean (PositionPartition.labelledEquiv _ ⟨π, l⟩)
        else 0 := by
      refine sum_congr rfl fun π _ ↦ ?_
      simp only [labelled_forall_multiplicity (f := (· = 2))]
      split <;> simp_all
    _ = ∑ π : PairPartitions m, ∑ l : ↥π.val.parts ↪ ↥P.primes,
        tupleMean (PositionPartition.labelledEquiv _ ⟨π.val, l⟩) := by
      rw [← sum_filter]
      exact sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = _ := by
      simp only [pair_weight, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        pairing_count_real]

private theorem sum_embeddings_eq_filter {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (w : (α → β) → ℝ) :
    (∑ l : α ↪ β, w l) = ∑ f ∈ (univ : Finset (α → β)) with Injective f, w f := by
  classical
  let e : (α ↪ β) ↪ (α → β) := ⟨fun l ↦ l, DFunLike.coe_injective⟩
  have he : univ.map e = (univ : Finset (α → β)).filter Injective := by
    ext f
    simp only [mem_map, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨l, hl⟩ ↦ hl ▸ l.injective, fun hf ↦ ⟨⟨f, hf⟩, rfl⟩⟩
  rw [← he, sum_map]
  rfl

private theorem sum_label_products {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β] (w : β → ℝ) :
    (∑ l : α → β, ∏ i, w (l i)) = (∑ p, w p) ^ Fintype.card α := by
  classical
  rw [← Fintype.prod_sum (fun (_ : α) (p : β) ↦ w p)]
  simp

private abbrev Outside {m : ℕ} (T : Finset (Fin m)) := ↥((univ : Finset (Fin m)) \ T)

private def ConstantOn {m : ℕ} {β : Type*} (T : Finset (Fin m)) (f : Fin m → β) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, f i = f j

private noncomputable def collapsePair {m : ℕ} {β : Type*} (T : Finset (Fin m))
    {a : Fin m} (ha : a ∈ T) :
    {f : Fin m → β // ConstantOn T f} ≃ β × (Outside T → β) where
  toFun f := (f.val a, fun j ↦ f.val j)
  invFun g := ⟨fun i ↦ if hi : i ∈ T then g.1 else g.2 ⟨i, by simp [hi]⟩, by
    intro i hi j hj
    simp [hi, hj]⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact (dif_pos hi).trans (f.property a ha i hi)
    · exact dif_neg hi
  right_inv g := by
    apply Prod.ext
    · exact dif_pos ha
    · funext j
      exact dif_neg (mem_sdiff.mp j.property).2

private theorem sum_collision_weight {m : ℕ} {β : Type*} [Fintype β]
    (T : Finset (Fin m)) (hT : T.card = 2) (w : β → ℝ) :
    (∑ f : Fin m → β, if ConstantOn T f then ∏ i, w (f i) else 0) =
      (∑ p, w p ^ 2) * (∑ p, w p) ^ (m - 2) := by
  classical
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < T.card)
  let e := collapsePair (β := β) T ha
  have hp (f : {f : Fin m → β // ConstantOn T f}) :
      (∏ i, w (f.val i)) = w (e f).1 ^ 2 * ∏ i : Outside T, w ((e f).2 i) := by
    have he : (∏ i ∈ T, w (f.val i)) = w (f.val a) ^ 2 := by
      calc
        _ = ∏ _i ∈ T, w (f.val a) := prod_congr rfl fun i hi ↦ congrArg w (f.property i hi a ha)
        _ = _ := by simp [hT]
    change (∏ i, w (f.val i)) = w (f.val a) ^ 2 * ∏ i : Outside T, w (f.val i)
    rw [prod_coe_sort (univ \ T) (fun i ↦ w (f.val i)), ← he, mul_comm,
      prod_sdiff (subset_univ T)]
  calc
    _ = ∑ f : {f : Fin m → β // ConstantOn T f}, ∏ i, w (f.val i) := by
      rw [← sum_filter]
      exact sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = ∑ g : β × (Outside T → β), w g.1 ^ 2 * ∏ i, w (g.2 i) :=
      Fintype.sum_equiv e _ _ hp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have hout : Fintype.card (Outside T) = m - 2 := by
        rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ T), card_univ, Fintype.card_fin, hT]
      have hsum := sum_label_products (α := Outside T) w
      rw [hout] at hsum
      calc
        _ = ∑ p : β, w p ^ 2 * (∑ q, w q) ^ (m - 2) := by
          refine sum_congr rfl fun p _ ↦ ?_
          change (∑ g : Outside T → β, w p ^ 2 * ∏ i, w (g i)) = _
          rw [← mul_sum, hsum]
        _ = _ := by rw [sum_mul]

private theorem varianceSum_eq_sum (P : PrimeSet) :
    varianceSum P = ∑ p : ↥P.primes, varianceWeight p :=
  (sum_coe_sort P.primes varianceWeight).symm

/-- The sum of products of arbitrary weights over distinct labels. -/
noncomputable def injectiveSum {P : PrimeSet} (v : ↥P.primes → ℝ) (m : ℕ) : ℝ :=
  ∑ q : Fin m ↪ ↥P.primes, ∏ i, v (q i)

theorem sum_embedding_prod_le {α β : Type*} [DecidableEq α] [Fintype α] [Fintype β]
    (v : β → ℝ) (hv : ∀ j, 0 ≤ v j) :
    (∑ f : α ↪ β, ∏ i, v (f i)) ≤ (∑ j, v j) ^ Fintype.card α := by
  rw [← sum_label_products (α := α) v,
    sum_embeddings_eq_filter (fun f : α → β ↦ ∏ i, v (f i))]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun f _ _ ↦
    prod_nonneg fun i _ ↦ hv (f i)

private theorem collision_difference {P : PrimeSet} (v : ↥P.primes → ℝ) (m : ℕ) :
    (∑ p, v p) ^ m - injectiveSum v m =
      ∑ f : PrimeTuple P m, if Injective f then 0 else ∏ i, v (f i) := by
  classical
  have h := sum_label_products (α := Fin m) (β := ↥P.primes) v
  rw [Fintype.card_fin] at h
  rw [← h, injectiveSum,
    sum_embeddings_eq_filter (fun f : PrimeTuple P m ↦ ∏ i, v (f i)),
    sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun f _ ↦ ?_
  by_cases hf : Injective f <;> simp [hf]

/-- There are no collisions in an empty or a one-position tuple. -/
theorem weighted_collision_eq_zero {P : PrimeSet} (v : ↥P.primes → ℝ) {m : ℕ} (hm : m ≤ 1) :
    (∑ p, v p) ^ m - injectiveSum v m = 0 := by
  classical
  have : Subsingleton (Fin m) := ⟨fun i j ↦ Fin.ext (by omega)⟩
  rw [collision_difference v]
  simp [injective_of_subsingleton]

/-- C05. A union bound over unordered pairs of colliding positions. -/
theorem weighted_collision_bound {P : PrimeSet} (v : ↥P.primes → ℝ)
    (hv : ∀ p, 0 ≤ v p) (m : ℕ) (_hm : 2 ≤ m) :
    let D := (∑ p, v p) ^ m - injectiveSum v m
    0 ≤ D ∧ D ≤ (m.choose 2 : ℝ) * (∑ p, v p ^ 2) * (∑ p, v p) ^ (m - 2) := by
  classical
  dsimp only
  rw [collision_difference v]
  let w (f : PrimeTuple P m) := ∏ i, v (f i)
  let pairs := (univ : Finset (Fin m)).powersetCard 2
  have hw (f : PrimeTuple P m) : 0 ≤ w f := prod_nonneg fun i _ ↦ hv (f i)
  refine ⟨sum_nonneg (fun f _ ↦ by
    split
    · exact le_rfl
    · exact hw f), ?_⟩
  calc
    _ ≤ ∑ f : PrimeTuple P m, ∑ T ∈ pairs, if ConstantOn T f then w f else 0 := by
      refine sum_le_sum fun f _ ↦ ?_
      have hnonneg (T : Finset (Fin m)) : 0 ≤ (if ConstantOn T f then w f else 0) := by
        split
        · exact hw f
        · exact le_rfl
      by_cases h : Injective f
      · exact if_pos h ▸ sum_nonneg fun T _ ↦ hnonneg T
      · rw [if_neg h]
        simp only [Injective, not_forall] at h
        obtain ⟨i, j, he, hne⟩ := h
        have hmem : {i, j} ∈ pairs := mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩
        have hc : ConstantOn {i, j} f := by
          intro x hx y hy
          simp only [mem_insert, mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [he]
        simpa only [if_pos hc] using single_le_sum (fun T _ ↦ hnonneg T) hmem
    _ = _ := by
      rw [sum_comm]
      calc
        _ = ∑ _T ∈ pairs, (∑ p, v p ^ 2) * (∑ p, v p) ^ (m - 2) := by
          refine sum_congr rfl fun T hT ↦ ?_
          exact sum_collision_weight T (mem_powersetCard.mp hT).2
            v
        _ = _ := by
          simp [pairs, card_powersetCard, mul_assoc]

theorem collision_difference_eq_zero (P : PrimeSet) {m : ℕ} (hm : m ≤ 1) :
    varianceSum P ^ m - injectiveWeight P m = 0 := by
  simpa only [varianceSum_eq_sum, injectiveWeight, injectiveSum] using
    weighted_collision_eq_zero (fun p : ↥P.primes ↦ varianceWeight p) hm

/-- C05 specialized to the classical local variance weights. -/
theorem collision_bound (P : PrimeSet) (m : ℕ) (hm : 2 ≤ m) :
    let D := varianceSum P ^ m - injectiveWeight P m
    0 ≤ D ∧ D ≤ (m.choose 2 : ℝ) * (∑ p ∈ P.primes, varianceWeight p ^ 2) * varianceSum P ^ (m - 2) := by
  have hv (p : ↥P.primes) : 0 ≤ varianceWeight p := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (P.isPrime p p.property).one_lt.le)))
  have hs : (∑ p : ↥P.primes, varianceWeight p ^ 2) = ∑ p ∈ P.primes, varianceWeight p ^ 2 :=
    sum_coe_sort P.primes (fun p : ℕ ↦ varianceWeight p ^ 2)
  simpa only [varianceSum_eq_sum, injectiveWeight, injectiveSum, ← hs] using
    weighted_collision_bound (fun p : ↥P.primes ↦ varianceWeight p) hv m hm

/-- C06. The non-pairing part with no singleton labels, GS (11) at fixed order. -/
theorem nonpair_contribution (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    (∑ u : PrimeTuple P k,
      if (∀ p ∈ support u, 2 ≤ multiplicity u p) ∧ (∃ p ∈ support u, 2 < multiplicity u p)
      then |tupleMean u| else 0) ≤ C * (1 + primeHarmonic P) ^ ((k - 1) / 2) := by
  classical
  refine ⟨(Fintype.card (PositionPartition k) : ℝ) + 1, by positivity, fun P ↦ ?_⟩
  let limit := (1 + primeHarmonic P) ^ ((k - 1) / 2)
  have hb (p : ℕ) : 0 ≤ b p := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hH : 0 ≤ primeHarmonic P := sum_nonneg fun p _ ↦ hb p
  have hlimit : 0 ≤ limit := pow_nonneg (by linarith) _
  change _ ≤ _ * limit
  rw [sum_by_partition]
  calc
    _ ≤ ∑ _π : PositionPartition k, limit := by
      refine sum_le_sum fun π _ ↦ ?_
      simp only [labelled_forall_multiplicity (f := (2 ≤ ·)),
        labelled_exists_multiplicity (f := (2 < ·))]
      split
      · rename_i hg
        have hπ := no_singletons_support π hg.1
        have hlt : 2 * π.parts.card < k := lt_of_le_of_ne hπ.1 (by
          intro he
          obtain ⟨t, ht, hlarge⟩ := hg.2
          have ht' := hπ.2.mp he t ht
          omega)
        have hsize : π.parts.card ≤ (k - 1) / 2 := by omega
        calc
          _ ≤ ∑ l : ↥π.parts ↪ ↥P.primes, ∏ t : ↥π.parts, b (l t) := by
            refine sum_le_sum fun l _ ↦ ?_
            rw [labelled_tupleMean, abs_prod]
            exact prod_le_prod (fun _ _ ↦ abs_nonneg _) fun t _ ↦
              (local_moment_bound (P.isPrime (l t) (l t).property)
                (hg.1 t.val t.property)).1.trans
                (local_moment_bound (P.isPrime (l t) (l t).property)
                  (hg.1 t.val t.property)).2
          _ ≤ ∑ l : ↥π.parts → ↥P.primes, ∏ t : ↥π.parts, b (l t) := by
            rw [sum_embeddings_eq_filter (fun f : ↥π.parts → ↥P.primes ↦ ∏ t, b (f t))]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ _ ↦
              prod_nonneg fun t _ ↦ hb (l t))
          _ = primeHarmonic P ^ π.parts.card := by
            rw [sum_label_products (α := ↥π.parts) (fun p : ↥P.primes ↦ b p),
              Fintype.card_coe, sum_coe_sort P.primes b, primeHarmonic]
          _ ≤ limit :=
            (pow_le_pow_left₀ hH (by linarith : primeHarmonic P ≤ 1 + primeHarmonic P) _).trans
              (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + primeHarmonic P) hsize)
      · simpa using hlimit
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hlimit

/-- Singleton terms vanish, so the same bound holds for the entire non-pairing remainder. -/
theorem nonpair_contribution_all (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    (∑ u : PrimeTuple P k, if ∀ p ∈ support u, multiplicity u p = 2
      then 0 else |tupleMean u|) ≤ C * (1 + primeHarmonic P) ^ ((k - 1) / 2) := by
  classical
  obtain ⟨C, hC, h⟩ := nonpair_contribution k
  refine ⟨C, hC, fun P ↦ ?_⟩
  have he (u : PrimeTuple P k) :
      (if ∀ p ∈ support u, multiplicity u p = 2 then 0 else |tupleMean u|) =
      if (∀ p ∈ support u, 2 ≤ multiplicity u p) ∧ (∃ p ∈ support u, 2 < multiplicity u p)
      then |tupleMean u| else 0 := by
    by_cases hno : ∀ p ∈ support u, 2 ≤ multiplicity u p
    · by_cases hpair : ∀ p ∈ support u, multiplicity u p = 2
      · have hnlarge : ¬∃ p ∈ support u, 2 < multiplicity u p := by
          rintro ⟨p, hp, hlt⟩
          rw [hpair p hp] at hlt
          exact (lt_irrefl 2) hlt
        rw [if_pos hpair, if_neg (fun h ↦ hnlarge h.2)]
      · have hlarge : ∃ p ∈ support u, 2 < multiplicity u p := by
          push Not at hpair
          obtain ⟨p, hp, hne⟩ := hpair
          exact ⟨p, hp, lt_of_le_of_ne (hno p hp) (Ne.symm hne)⟩
        rw [if_neg hpair, if_pos ⟨hno, hlarge⟩]
    · push Not at hno
      obtain ⟨p, hp, hsmall⟩ := hno
      have hpos : 0 < multiplicity u p := by
        obtain ⟨i, _, hi⟩ := mem_image.mp hp
        exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have hz := singleton_vanishes hp (show multiplicity u p = 1 by omega)
      simp [hz]
  simp_rw [he]
  exact h P

end ErdosKac
