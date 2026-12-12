import ErdosKac.Pairing
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fin.Embedding

namespace ErdosKac

open Finset Function
open scoped Classical

abbrev NonSingletonPartitions (k s : ℕ) :=
  {π : PositionPartition k // π.parts.card = s ∧ ∀ t ∈ π.parts, 2 ≤ t.card}

private abbrev Arranged (k s : ℕ) :=
  Σ π : NonSingletonPartitions k s,
    (↥π.val.parts ≃ Fin s) × (↥π.val.parts → Equiv.Perm (Fin 2))

private abbrev Unpaired {k s : ℕ} (e : (Fin s × Fin 2) ↪ Fin k) :=
  ↥((univ : Finset (Fin k)) \ univ.map e)

private abbrev Encoding (k s : ℕ) :=
  Σ e : (Fin s × Fin 2) ↪ Fin k, Unpaired e → Fin s

private noncomputable def pickPair {k s : ℕ} (π : NonSingletonPartitions k s)
    (t : ↥π.val.parts) : Fin 2 ↪ ↥t.val :=
  (Fin.castLEEmb (π.property.2 t t.property)).trans (t.val.equivFinOfCardEq rfl).symm.toEmbedding

private theorem block_eq_of_mem {k : ℕ} (π : PositionPartition k) {t : ↥π.parts} {i : Fin k}
    (hi : i ∈ t.val) : π.block i = t := by
  obtain ⟨j, hj⟩ := π.block_surjective t
  exact (π.mem_block_iff (i := j) (j := i)).mp (by simpa only [hj] using hi) |>.trans hj

private noncomputable def pairSlot {k s : ℕ} (d : Arranged k s) (i : Fin s × Fin 2) : Fin k :=
  let t := d.2.1.symm i.1
  (pickPair d.1 t (d.2.2 t i.2)).val

private theorem pairSlot_block {k s : ℕ} (d : Arranged k s) (i : Fin s × Fin 2) :
    d.1.val.block (pairSlot d i) = d.2.1.symm i.1 :=
  block_eq_of_mem _ (pickPair d.1 (d.2.1.symm i.1) (d.2.2 (d.2.1.symm i.1) i.2)).property

private noncomputable def pairedCore {k s : ℕ} (d : Arranged k s) : (Fin s × Fin 2) ↪ Fin k :=
  ⟨pairSlot d, by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hij := d.2.1.symm.injective (by
      simpa only [pairSlot_block] using congrArg d.1.val.block he)
    change i = j at hij
    subst j
    have hxy : x = y := (d.2.2 (d.2.1.symm i)).injective
      ((pickPair d.1 (d.2.1.symm i)).injective (Subtype.ext he))
    subst y
    rfl⟩

private noncomputable def encode {k s : ℕ} (d : Arranged k s) : Encoding k s :=
  ⟨pairedCore d, fun i ↦ d.2.1 (d.1.val.block i)⟩

private noncomputable def recoveredLabel {k s : ℕ} (e : Encoding k s) (i : Fin k) : Fin s :=
  if h : i ∈ univ.map e.1 then (Classical.choose (mem_map.mp h)).1
  else e.2 ⟨i, mem_sdiff.mpr ⟨mem_univ i, h⟩⟩

private theorem recover_encode {k s : ℕ} (d : Arranged k s) (i : Fin k) :
    recoveredLabel (encode d) i = d.2.1 (d.1.val.block i) := by
  unfold recoveredLabel
  split
  · rename_i hi
    have he := (Classical.choose_spec (mem_map.mp hi)).2
    change pairSlot d _ = i at he
    let a := Classical.choose (mem_map.mp hi)
    have ha : d.2.1 (d.1.val.block (pairSlot d a)) = a.1 := by
      rw [pairSlot_block, Equiv.apply_symm_apply]
    exact ha.symm.trans (congrArg (fun j ↦ d.2.1 (d.1.val.block j)) he)
  · rfl

private theorem encode_injective (k s : ℕ) : Injective (@encode k s) := by
  rintro ⟨π, l, o⟩ ⟨ρ, r, d⟩ he
  have hs (i) : l (π.val.block i) = r (ρ.val.block i) := by
    simpa only [recover_encode] using congrArg (fun e ↦ recoveredLabel e i) he
  have hp : π = ρ := Subtype.ext (PositionPartition.eq_of_blocks fun i j ↦ by
    rw [← l.injective.eq_iff, ← r.injective.eq_iff, hs i, hs j])
  subst ρ
  have hl : l = r := Equiv.ext fun t ↦ by
    obtain ⟨i, rfl⟩ := π.val.block_surjective t
    exact hs i
  subst r
  have hc := congrArg Sigma.fst he
  have ho : o = d := funext fun t ↦ Equiv.ext fun j ↦ by
    have hh := congrArg (fun (e : (Fin s × Fin 2) ↪ Fin k) ↦ e (l t, j)) hc
    change pairSlot ⟨π, l, o⟩ (l t, j) = pairSlot ⟨π, l, d⟩ (l t, j) at hh
    change (pickPair π (l.symm (l t)) (o (l.symm (l t)) j)).val =
      (pickPair π (l.symm (l t)) (d (l.symm (l t)) j)).val at hh
    rw [Equiv.symm_apply_apply] at hh
    exact (pickPair π t).injective (Subtype.ext hh)
  subst d
  rfl

/-- The count of s-block partitions without singletons. Each block supplies two core
positions, and every remaining position chooses one of the s block labels. -/
theorem nonSingleton_card_mul_le (k s : ℕ) :
    Fintype.card (NonSingletonPartitions k s) * (s.factorial * 2 ^ s) ≤
      k.descFactorial (2 * s) * s ^ (k - 2 * s) := by
  have hLeft : Fintype.card (Arranged k s) =
      Fintype.card (NonSingletonPartitions k s) * (s.factorial * 2 ^ s) := by
    rw [Fintype.card_sigma]
    have h (π : NonSingletonPartitions k s) : Fintype.card ↥π.val.parts = s := by
      simp [π.property.1]
    have hl (π : NonSingletonPartitions k s) : Fintype.card (↥π.val.parts ≃ Fin s) = s.factorial := by
      let e := π.val.parts.equivFinOfCardEq π.property.1
      rw [Fintype.card_congr (Equiv.equivCongr e (Equiv.refl _)), Fintype.card_perm, Fintype.card_fin]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      hl, h, show Nat.factorial 2 = 2 by decide, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
  have hRight : Fintype.card (Encoding k s) = k.descFactorial (2 * s) * s ^ (k - 2 * s) := by
    rw [Fintype.card_sigma]
    have ho (e : (Fin s × Fin 2) ↪ Fin k) : Fintype.card (Unpaired e) = k - 2 * s := by
      rw [Fintype.card_coe, card_sdiff_of_subset (subset_univ _), card_univ, card_map]
      simp [Nat.mul_comm]
    simp only [Fintype.card_fun, Fintype.card_fin, ho, sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_embedding_eq, Fintype.card_prod, Nat.mul_comm s 2]
    norm_cast
  rw [← hLeft, ← hRight]
  exact Fintype.card_le_of_injective _ (encode_injective k s)

/-- Keep the leftover factorial in the partition bound. This supplies a summable
factor when grouping moment terms by their distance from a complete pairing. -/
theorem nonSingleton_card_mul_factorial_le (k m s : ℕ) (hs : s ≤ m)
    (hm : 2 * m ≤ k) :
    (Fintype.card (NonSingletonPartitions k s) : ℝ) * ((k - 2 * s).factorial : ℝ) ≤
      ((k.factorial : ℝ) / (2 ^ m * (m.factorial : ℝ))) * (k : ℝ) ^ (m - s + (k - 2 * s)) := by
  let l := k - 2 * s
  let j := m - s
  let u : ℝ := (k.factorial : ℝ) / (2 ^ m * (m.factorial : ℝ))
  have hd : (l.factorial : ℝ) * (k.descFactorial (2 * s) : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial (show 2 * s ≤ k by omega)
  have hcount : (Fintype.card (NonSingletonPartitions k s) : ℝ) * (s.factorial * 2 ^ s) ≤
      (k.descFactorial (2 * s) : ℝ) * (s : ℝ) ^ l := by
    exact_mod_cast nonSingleton_card_mul_le k s
  have hfac : (s.factorial : ℝ) * (m.descFactorial j : ℝ) = (m.factorial : ℝ) := by
    exact_mod_cast (show s.factorial * m.descFactorial j = m.factorial by
      simpa only [show m - j = s by dsimp [j]; omega] using
        (Nat.factorial_mul_descFactorial (n := m) (k := j) (by dsimp [j]; omega)))
  have hratio : (2 ^ j * (m.descFactorial j : ℝ)) * (s.factorial * 2 ^ s) =
      2 ^ m * (m.factorial : ℝ) := by
    calc
      _ = 2 ^ (j + s) * ((s.factorial : ℝ) * m.descFactorial j) := by rw [pow_add]; ring
      _ = _ := by rw [hfac, show j + s = m by dsimp [j]; omega]
  have hmj : (2 : ℝ) ^ j * m.descFactorial j ≤ (k : ℝ) ^ j := by
    calc
      _ ≤ (2 : ℝ) ^ j * (m : ℝ) ^ j :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.descFactorial_le_pow m j) (by positivity)
      _ = (2 * (m : ℝ)) ^ j := by rw [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) _
  have hu : 0 ≤ u := by unfold u; positivity
  change _ * (l.factorial : ℝ) ≤ u * (k : ℝ) ^ (j + l)
  apply (mul_le_mul_iff_right₀ (show 0 < (s.factorial : ℝ) * 2 ^ s by positivity)).mp
  calc
    _ = ((Fintype.card (NonSingletonPartitions k s) : ℝ) * (s.factorial * 2 ^ s)) *
        (l.factorial : ℝ) := by ring
    _ ≤ ((k.descFactorial (2 * s) : ℝ) * (s : ℝ) ^ l) * (l.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = (k.factorial : ℝ) * (s : ℝ) ^ l := by
      rw [show (↑(k.descFactorial (2 * s)) * (s : ℝ) ^ l) * (l.factorial : ℝ) =
        (l.factorial : ℝ) * (k.descFactorial (2 * s) : ℝ) * (s : ℝ) ^ l by ring, hd]
    _ ≤ (k.factorial : ℝ) * (k : ℝ) ^ l :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast show s ≤ k by omega) _) (by positivity)
    _ = u * (2 ^ j * (m.descFactorial j : ℝ)) * (k : ℝ) ^ l * (s.factorial * 2 ^ s) := by
      rw [show u * (2 ^ j * (m.descFactorial j : ℝ)) * (k : ℝ) ^ l * (s.factorial * 2 ^ s) =
        u * ((2 ^ j * (m.descFactorial j : ℝ)) * (s.factorial * 2 ^ s)) * (k : ℝ) ^ l by ring, hratio]
      rw [show u * (2 ^ m * (m.factorial : ℝ)) = (k.factorial : ℝ) from
        div_mul_cancel₀ _ (by positivity)]
    _ ≤ (u * (k : ℝ) ^ j) * (k : ℝ) ^ l * (s.factorial * 2 ^ s) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmj hu)
          (pow_nonneg (Nat.cast_nonneg k) l)) (by positivity)
    _ = _ := by rw [pow_add]; ring

end ErdosKac
