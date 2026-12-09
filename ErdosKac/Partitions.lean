import ErdosKac.LocalMoments
import Mathlib.Order.Partition.Finpartition
import Mathlib.Data.Fintype.Sigma

namespace ErdosKac

open Finset Function

abbrev PositionPartition (k : ℕ) := Finpartition (univ : Finset (Fin k))

noncomputable instance (k : ℕ) : Fintype (PositionPartition k) :=
  letI : Finite (PositionPartition k) := Finite.of_injective Finpartition.parts fun _ _ h ↦
    Finpartition.ext h
  Fintype.ofFinite _

namespace PositionPartition

/-- The block containing a specified position, as an element of the block set. -/
noncomputable def block {k : ℕ} (π : PositionPartition k) (i : Fin k) : ↥π.parts :=
  ⟨π.part i, π.part_mem.mpr (mem_univ i)⟩

theorem block_surjective {k : ℕ} (π : PositionPartition k) : Surjective π.block := by
  intro t
  obtain ⟨i, _, hi⟩ := π.part_surjOn t.property
  exact ⟨i, Subtype.ext hi⟩

theorem mem_block_iff {k : ℕ} (π : PositionPartition k) {i j : Fin k} :
    j ∈ (π.block i).val ↔ π.block j = π.block i := by
  change j ∈ π.part i ↔ _
  rw [π.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- A partition is determined by the relation of being in the same block. -/
theorem eq_of_blocks {k : ℕ} {π ρ : PositionPartition k}
    (h : ∀ i j, π.block i = π.block j ↔ ρ.block i = ρ.block j) : π = ρ := by
  have hb (i : Fin k) : (π.block i).val = (ρ.block i).val := by
    ext j
    rw [π.mem_block_iff, ρ.mem_block_iff, h]
  apply Finpartition.ext
  ext t
  constructor
  · intro ht
    obtain ⟨i, hi⟩ := π.block_surjective ⟨t, ht⟩
    have hv : (π.block i).val = t := congrArg Subtype.val hi
    rw [← hv, hb]
    exact (ρ.block i).property
  · intro ht
    obtain ⟨i, hi⟩ := ρ.block_surjective ⟨t, ht⟩
    have hv : (ρ.block i).val = t := congrArg Subtype.val hi
    rw [← hv, ← hb]
    exact (π.block i).property

/-- The fibers of any label function on the positions. -/
noncomputable def fibers {k : ℕ} {β : Type*} (f : Fin k → β) : PositionPartition k := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker f)

theorem mem_fibers {k : ℕ} {β : Type*} (f : Fin k → β) (i j : Fin k) :
    j ∈ ((fibers f).block i).val ↔ f i = f j := by
  classical
  exact Finpartition.mem_part_ofSetoid_iff_rel

theorem fibers_block_eq {k : ℕ} {β : Type*} (f : Fin k → β) (i j : Fin k) :
    (fibers f).block i = (fibers f).block j ↔ f i = f j := by
  rw [← (fibers f).mem_block_iff (i := j) (j := i), mem_fibers, eq_comm]

/-- Distinct labels on blocks reconstruct the original tuple. -/
noncomputable def labelledEquiv {k : ℕ} (β : Type*) :
    (Σ π : PositionPartition k, ↥π.parts ↪ β) ≃ (Fin k → β) :=
  Equiv.ofBijective (fun u i ↦ u.2 (u.1.block i)) (by
    constructor
    · rintro ⟨π, l⟩ ⟨ρ, r⟩ h
      have he : ∀ i, l (π.block i) = r (ρ.block i) := congrFun h
      have hp : π = ρ := eq_of_blocks fun i j ↦ by
        rw [← l.injective.eq_iff, ← r.injective.eq_iff, he i, he j]
      subst ρ
      have hl : l = r := by
        ext t
        obtain ⟨i, rfl⟩ := π.block_surjective t
        exact he i
      cases hl
      rfl
    · intro f
      let π := fibers f
      let representative (t : ↥π.parts) := Classical.choose (π.block_surjective t)
      have hr (t : ↥π.parts) : π.block (representative t) = t :=
        Classical.choose_spec (π.block_surjective t)
      let l : ↥π.parts ↪ β := ⟨fun t ↦ f (representative t), fun {s t} h ↦ by
        have he := (fibers_block_eq f _ _).mpr h
        change π.block (representative s) = π.block (representative t) at he
        simpa only [hr] using he⟩
      refine ⟨⟨π, l⟩, funext fun i ↦ ?_⟩
      exact (fibers_block_eq f _ _).mp (hr (π.block i)))

theorem labelledEquiv_apply {k : ℕ} {β : Type*}
    (u : Σ π : PositionPartition k, ↥π.parts ↪ β) (i : Fin k) :
    labelledEquiv β u i = u.2 (u.1.block i) := rfl

end PositionPartition

/-- C01. The fiber partition of the prime labels. -/
noncomputable def fiberPartition {P k} (u : PrimeTuple P k) : PositionPartition k :=
  PositionPartition.fibers u

/-- C01. The bijection between tuples and partitions with distinct prime labels. -/
noncomputable def tuplePartitionEquiv (P : PrimeSet) (k : ℕ) :
    PrimeTuple P k ≃ (Σ π : PositionPartition k, ↥π.parts ↪ ↥P.primes) :=
  (PositionPartition.labelledEquiv _).symm

theorem fiberPartition_labelled {k : ℕ} {β : Type*} (π : PositionPartition k)
    (l : ↥π.parts ↪ β) :
    PositionPartition.fibers (PositionPartition.labelledEquiv β ⟨π, l⟩) = π := by
  apply PositionPartition.eq_of_blocks
  intro i j
  rw [PositionPartition.fibers_block_eq, PositionPartition.labelledEquiv_apply,
    PositionPartition.labelledEquiv_apply, l.injective.eq_iff]

/-- The multiplicity of a label is the size of its block. -/
theorem labelled_multiplicity {P : PrimeSet} {k : ℕ} (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes)
    (t : ↥π.parts) :
    multiplicity (PositionPartition.labelledEquiv _ ⟨π, l⟩) (l t) = t.val.card := by
  unfold multiplicity
  congr 1
  ext i
  rw [mem_filter, PositionPartition.labelledEquiv_apply, l.injective.eq_iff]
  simp only [mem_univ, true_and]
  exact ⟨fun h ↦ (π.part_eq_iff_mem t.property).mp (congrArg Subtype.val h),
    fun h ↦ Subtype.ext ((π.part_eq_iff_mem t.property).mpr h)⟩

theorem labelled_support {P : PrimeSet} {k : ℕ} (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes) :
    support (PositionPartition.labelledEquiv _ ⟨π, l⟩) = univ.map l := by
  ext p
  simp only [support, mem_image, mem_univ, true_and, mem_map,
    PositionPartition.labelledEquiv_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨π.block i, hi⟩, fun ⟨t, ht⟩ ↦ by
    obtain ⟨i, rfl⟩ := π.block_surjective t
    exact ⟨i, ht⟩⟩

theorem labelled_forall_multiplicity {P : PrimeSet} {k : ℕ}
    (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes) (f : ℕ → Prop) :
    (∀ p ∈ support (PositionPartition.labelledEquiv _ ⟨π, l⟩),
      f (multiplicity (PositionPartition.labelledEquiv _ ⟨π, l⟩) p)) ↔
      ∀ t ∈ π.parts, f t.card := by
  rw [labelled_support]
  constructor
  · intro h t ht
    simpa only [labelled_multiplicity] using
      h (l ⟨t, ht⟩) (mem_map.mpr ⟨⟨t, ht⟩, mem_univ _, rfl⟩)
  · intro h p hp
    obtain ⟨t, _, rfl⟩ := mem_map.mp hp
    rw [labelled_multiplicity]
    exact h t.val t.property

theorem labelled_exists_multiplicity {P : PrimeSet} {k : ℕ}
    (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes) (f : ℕ → Prop) :
    (∃ p ∈ support (PositionPartition.labelledEquiv _ ⟨π, l⟩),
      f (multiplicity (PositionPartition.labelledEquiv _ ⟨π, l⟩) p)) ↔
      ∃ t ∈ π.parts, f t.card := by
  rw [labelled_support]
  constructor
  · rintro ⟨p, hp, hf⟩
    obtain ⟨t, _, rfl⟩ := mem_map.mp hp
    exact ⟨t.val, t.property, by simpa only [labelled_multiplicity] using hf⟩
  · rintro ⟨t, ht, hf⟩
    exact ⟨l ⟨t, ht⟩, mem_map.mpr ⟨⟨t, ht⟩, mem_univ _, rfl⟩,
      by simpa only [labelled_multiplicity] using hf⟩

theorem sum_by_partition {P : PrimeSet} {k : ℕ} (f : PrimeTuple P k → ℝ) :
    ∑ u, f u = ∑ π : PositionPartition k, ∑ l : ↥π.parts ↪ ↥P.primes,
      f (PositionPartition.labelledEquiv _ ⟨π, l⟩) := by
  classical
  calc
    _ = ∑ u : (Σ π : PositionPartition k, ↥π.parts ↪ ↥P.primes),
        f (PositionPartition.labelledEquiv _ u) :=
      (Fintype.sum_equiv (PositionPartition.labelledEquiv _) _ _ fun _ ↦ rfl).symm
    _ = _ := Fintype.sum_sigma _

theorem labelled_tupleMean {P : PrimeSet} {k : ℕ} (π : PositionPartition k) (l : ↥π.parts ↪ ↥P.primes) :
    tupleMean (PositionPartition.labelledEquiv _ ⟨π, l⟩) =
      ∏ t : ↥π.parts, localMean (l t) t.val.card := by
  rw [tupleMean, labelled_support, prod_map]
  simp only [labelled_multiplicity]

theorem fiber_partition_count (P : PrimeSet) (k : ℕ) (u : PrimeTuple P k) :
    (fiberPartition u).parts.card = (support u).card := by
  obtain ⟨⟨π, l⟩, rfl⟩ := (PositionPartition.labelledEquiv _).surjective u
  rw [fiberPartition, fiberPartition_labelled, labelled_support, card_map, card_univ, Fintype.card_coe]

/-- C02. A partition into blocks of size at least two attains the bound exactly for pairs. -/
theorem no_singletons_support {k : ℕ} (π : PositionPartition k)
    (h : ∀ s ∈ π.parts, 2 ≤ s.card) :
    2 * π.parts.card ≤ k ∧ (2 * π.parts.card = k ↔ ∀ s ∈ π.parts, s.card = 2) := by
  have hsum : (∑ s ∈ π.parts, s.card) = k := by simpa using π.sum_card_parts
  have htwo : (∑ _s ∈ π.parts, (2 : ℕ)) = 2 * π.parts.card := by simp [Nat.mul_comm]
  constructor
  · exact htwo.symm.le.trans ((sum_le_sum h).trans_eq hsum)
  constructor
  · intro heq s hs
    by_contra hne
    have hlt := sum_lt_sum h ⟨s, hs, lt_of_le_of_ne (h s hs) (Ne.symm hne)⟩
    omega
  · intro hp
    exact htwo.symm.trans ((sum_congr rfl fun s hs ↦ (hp s hs).symm).trans hsum)

/-- C02 in terms of the support and multiplicities of the prime tuple. -/
theorem no_singletons_card_le {P : PrimeSet} {k : ℕ} (u : PrimeTuple P k)
    (h : ∀ p ∈ support u, 2 ≤ multiplicity u p) :
    (support u).card ≤ k / 2 ∧
      (2 * (support u).card = k ↔ ∀ p ∈ support u, multiplicity u p = 2) := by
  obtain ⟨⟨π, l⟩, rfl⟩ := (PositionPartition.labelledEquiv _).surjective u
  have hc : (support (PositionPartition.labelledEquiv _ ⟨π, l⟩)).card = π.parts.card := by
    rw [labelled_support, card_map, card_univ, Fintype.card_coe]
  have hl := no_singletons_support π ((labelled_forall_multiplicity π l (2 ≤ ·)).mp h)
  rw [hc, labelled_forall_multiplicity π l (· = 2)]
  exact ⟨by omega, hl.2⟩

end ErdosKac
