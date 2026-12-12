import ErdosKac.ArithmeticAverage
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

namespace ErdosKac.Sieve

open Finset
open scoped Classical

/-- A sieve sample is indexed, so equal values are counted with multiplicity. -/
structure Data (P : PrimeSet) where
  size : ℕ
  value : Fin size → ℕ
  density : ↥P.primes → ℝ
  density_nonneg : ∀ p, 0 ≤ density p
  density_le_one : ∀ p, density p ≤ 1

variable {P : PrimeSet}

noncomputable def mass (S : Data P) : ℝ := ∑ p, S.density p

/-- The signed discrepancy at the square-free modulus indexed by T. -/
noncomputable def discrepancy (S : Data P) (T : Finset ↥P.primes) : ℝ :=
  (∑ i, indicator (∏ p ∈ T, (p : ℕ)) (S.value i)) -
    (S.size : ℝ) * ∏ p ∈ T, S.density p

noncomputable def moduli (P : PrimeSet) (k : ℕ) : Finset (Finset ↥P.primes) :=
  univ.powerset.filter fun T ↦ T.card ≤ k

noncomputable def errorSum (S : Data P) (k : ℕ) : ℝ :=
  ∑ T ∈ moduli P k, |discrepancy S T|

noncomputable def weightedValue (g : ↥P.primes → ℝ) (a : ℕ) : ℝ :=
  ∑ p, g p * indicator p a

noncomputable def modelMean (S : Data P) (g : ↥P.primes → ℝ) : ℝ :=
  ∑ p, g p * S.density p

noncomputable def modelVariance (S : Data P) (g : ↥P.primes → ℝ) : ℝ :=
  ∑ p, g p ^ 2 * (S.density p * (1 - S.density p))

noncomputable def centered (S : Data P) (g : ↥P.primes → ℝ) (a : ℕ) : ℝ :=
  ∑ p, g p * (indicator p a - S.density p)

theorem centered_eq (S : Data P) (g : ↥P.primes → ℝ) (a : ℕ) :
    centered S g a = weightedValue g a - modelMean S g := by
  simp only [centered, weightedValue, modelMean, mul_sub, sum_sub_distrib]

noncomputable def momentSum (S : Data P) (g : ↥P.primes → ℝ) (k : ℕ) : ℝ :=
  ∑ i, centered S g (S.value i) ^ k

noncomputable def localMoment (b w : ℝ) (a : ℕ) : ℝ :=
  w ^ a * (b * (1 - b) ^ a + (1 - b) * (-b) ^ a)

noncomputable def tupleMoment (S : Data P) (g : ↥P.primes → ℝ) {k : ℕ}
    (u : PrimeTuple P k) : ℝ :=
  ∏ p ∈ support u, localMoment (S.density p) (g p) (multiplicity u p)

noncomputable def model (S : Data P) (g : ↥P.primes → ℝ) (k : ℕ) : ℝ :=
  ∑ u : PrimeTuple P k, tupleMoment S g u

private theorem prod_by_multiplicity {k : ℕ} (u : PrimeTuple P k) (w : ↥P.primes → ℝ) :
    (∏ i, w (u i)) = ∏ p ∈ support u, w p ^ multiplicity u p := by
  have h (i : Fin k) (_ : i ∈ univ) : u i ∈ support u := mem_image_of_mem u (mem_univ i)
  simpa only [multiplicity, prod_const] using (prod_fiberwise_of_maps_to' h w).symm

private theorem indicator_prod (T : Finset ↥P.primes) (a : ℕ) :
    (∏ p ∈ T, indicator p a) = indicator (∏ p ∈ T, (p : ℕ)) a := by
  let Q : PrimeSet := ⟨T.map (Function.Embedding.subtype _), fun p hp ↦ by
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact P.isPrime q q.property⟩
  have hdiv : (∏ p ∈ T, (p : ℕ)) ∣ a ↔ ∀ p ∈ T, (p : ℕ) ∣ a := by
    simpa [Q, prod_map, mem_map] using prod_distinct_primes_dvd Q a
  simp only [indicator, hdiv]
  by_cases h : ∀ p ∈ T, (p : ℕ) ∣ a
  · rw [if_pos h]
    exact prod_eq_one fun p hp ↦ if_pos (h p hp)
  · rw [if_neg h]
    push Not at h
    obtain ⟨p, hp, hnd⟩ := h
    exact prod_eq_zero hp (if_neg hnd)

private abbrev baseCoeff (b : ℝ) (a : ℕ) := (-b) ^ a
private abbrev diffCoeff (b : ℝ) (a : ℕ) := (1 - b) ^ a - baseCoeff b a

private noncomputable def coefficient (S : Data P) (g : ↥P.primes → ℝ) {k : ℕ}
    (u : PrimeTuple P k) (T : Finset ↥P.primes) : ℝ :=
  (∏ i, g (u i)) * ((∏ p ∈ T, diffCoeff (S.density p) (multiplicity u p)) *
    ∏ p ∈ support u \ T, baseCoeff (S.density p) (multiplicity u p))

private theorem tuple_expand (S : Data P) (g : ↥P.primes → ℝ) {k : ℕ}
    (u : PrimeTuple P k) (a : ℕ) :
    (∏ i, g (u i) * (indicator (u i) a - S.density (u i))) =
    ∑ T ∈ (support u).powerset, coefficient S g u T * indicator (∏ p ∈ T, (p : ℕ)) a := by
  rw [prod_mul_distrib, prod_by_multiplicity u (fun p ↦ indicator p a - S.density p)]
  have hsplit (p : ↥P.primes) :
      (indicator p a - S.density p) ^ multiplicity u p =
        diffCoeff (S.density p) (multiplicity u p) * indicator p a +
          baseCoeff (S.density p) (multiplicity u p) := by
    by_cases h : (p : ℕ) ∣ a <;> simp [indicator, h]
  simp_rw [hsplit, prod_add, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_mul_distrib, indicator_prod]
  unfold coefficient
  ring

private theorem model_expand (S : Data P) (g : ↥P.primes → ℝ) {k : ℕ}
    (u : PrimeTuple P k) :
    tupleMoment S g u =
    ∑ T ∈ (support u).powerset, coefficient S g u T * (∏ p ∈ T, S.density p) := by
  unfold tupleMoment localMoment
  rw [prod_mul_distrib, ← prod_by_multiplicity]
  have hsplit (p : ↥P.primes) :
      S.density p * (1 - S.density p) ^ multiplicity u p +
        (1 - S.density p) * (-S.density p) ^ multiplicity u p =
        diffCoeff (S.density p) (multiplicity u p) * S.density p +
          baseCoeff (S.density p) (multiplicity u p) := by ring
  simp_rw [hsplit, prod_add, mul_sum]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [prod_mul_distrib]
  unfold coefficient
  ring

private theorem tuple_discrepancy (S : Data P) (g : ↥P.primes → ℝ) {k : ℕ}
    (u : PrimeTuple P k) :
    (∑ i, ∏ j, g (u j) * (indicator (u j) (S.value i) - S.density (u j))) -
      (S.size : ℝ) * tupleMoment S g u =
      ∑ T ∈ (support u).powerset, coefficient S g u T * discrepancy S T := by
  have hsample : (∑ i, ∏ j, g (u j) * (indicator (u j) (S.value i) - S.density (u j))) =
      ∑ T ∈ (support u).powerset, coefficient S g u T *
        ∑ i, indicator (∏ p ∈ T, (p : ℕ)) (S.value i) := by
    simp_rw [tuple_expand]
    rw [sum_comm]
    exact sum_congr rfl fun T _ ↦ (mul_sum ..).symm
  rw [hsample, model_expand, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [discrepancy, mul_sub]
  ring

private theorem diffCoeff_abs_le_one {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (a : ℕ) :
    |diffCoeff b a| ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [diffCoeff, baseCoeff]
  calc
    _ ≤ |(1 - b) ^ a| + |(-b) ^ a| := abs_sub _ _
    _ = (1 - b) ^ a + b ^ a := by
      rw [abs_pow, abs_pow, abs_neg, abs_of_nonneg hb, abs_of_nonneg (sub_nonneg.mpr hb')]
    _ ≤ (1 - b) ^ 1 + b ^ 1 :=
      add_le_add (pow_le_pow_of_le_one (sub_nonneg.mpr hb') (by linarith) ha)
        (pow_le_pow_of_le_one hb hb' ha)
    _ = 1 := by simp

private noncomputable def retainedDensity (S : Data P) (T : Finset ↥P.primes) (p : ↥P.primes) : ℝ :=
  if p ∈ T then 1 else S.density p

private theorem retainedDensity_nonneg (S : Data P) (T : Finset ↥P.primes) (p) :
    0 ≤ retainedDensity S T p := by
  unfold retainedDensity
  split
  · exact zero_le_one
  · exact S.density_nonneg p

private theorem coefficient_bound (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ p, |g p| ≤ M) {k : ℕ} (u : PrimeTuple P k)
    {T : Finset ↥P.primes} (hT : T ⊆ support u) :
    |coefficient S g u T| ≤ M ^ k * ∏ i, retainedDensity S T (u i) := by
  have hw : (∏ i : Fin k, |g (u i)|) ≤ M ^ k := by
    simpa using prod_le_prod (s := (univ : Finset (Fin k))) (f := fun i : Fin k ↦ |g (u i)|) (g := fun _ ↦ M)
      (fun _ _ ↦ abs_nonneg _) (fun p _ ↦ hg (u p))
  have hD : (∏ p ∈ T, |diffCoeff (S.density p) (multiplicity u p)|) ≤ 1 :=
    prod_le_one (fun _ _ ↦ abs_nonneg _) fun p _ ↦
      diffCoeff_abs_le_one (S.density_nonneg p) (S.density_le_one p) _
  have hB : (∏ p ∈ support u \ T, |baseCoeff (S.density p) (multiplicity u p)|) =
      ∏ p ∈ support u \ T, S.density p ^ multiplicity u p := by
    refine prod_congr rfl fun p _ ↦ ?_
    rw [abs_pow, abs_neg, abs_of_nonneg (S.density_nonneg p)]
  have hprod : (∏ i, retainedDensity S T (u i)) =
      ∏ p ∈ support u \ T, S.density p ^ multiplicity u p := by
    rw [prod_by_multiplicity, ← prod_sdiff hT]
    have hT' : (∏ p ∈ T, retainedDensity S T p ^ multiplicity u p) = 1 :=
      prod_eq_one fun p hp ↦ by simp [retainedDensity, hp]
    rw [hT', mul_one]
    exact prod_congr rfl fun p hp ↦ by simp [retainedDensity, (mem_sdiff.mp hp).2]
  rw [coefficient, abs_mul, abs_mul, abs_prod, abs_prod, abs_prod, hB, hprod]
  have hnonneg : 0 ≤ ∏ p ∈ support u \ T, S.density p ^ multiplicity u p :=
    prod_nonneg fun p _ ↦ pow_nonneg (S.density_nonneg p) _
  have hprod' := mul_le_mul_of_nonneg_right hD hnonneg
  rw [one_mul] at hprod'
  exact mul_le_mul hw hprod'
    (mul_nonneg (prod_nonneg fun _ _ ↦ abs_nonneg _) hnonneg) (pow_nonneg hM _)

private theorem support_card_le {k : ℕ} (u : PrimeTuple P k) : (support u).card ≤ k := by
  simpa [support] using card_image_le (s := (univ : Finset (Fin k))) (f := u)

private theorem retainedDensity_sum_le (S : Data P) (T : Finset ↥P.primes) :
    ∑ p, retainedDensity S T p ≤ mass S + T.card := by
  unfold mass
  calc
    _ ≤ ∑ p, (S.density p + if p ∈ T then (1 : ℝ) else 0) := by
      refine sum_le_sum fun p _ ↦ ?_
      by_cases h : p ∈ T <;> simp [retainedDensity, h, S.density_nonneg p]
    _ = _ := by
      rw [sum_add_distrib, sum_ite_mem]
      have h : (univ : Finset ↥P.primes) ∩ T = T := univ_inter T
      rw [h]
      simp

private theorem fixed_modulus_bound (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ p, |g p| ≤ M) (k : ℕ) {T : Finset ↥P.primes}
    (hT : T.card ≤ k) :
    (∑ u : PrimeTuple P k, if T ⊆ support u then |coefficient S g u T| else 0) ≤
      M ^ k * (mass S + k) ^ k := by
  calc
    _ ≤ ∑ u : PrimeTuple P k, M ^ k * ∏ i, retainedDensity S T (u i) := by
      refine sum_le_sum fun u _ ↦ ?_
      split
      · rename_i hsub
        exact coefficient_bound S g hM hg u hsub
      · exact mul_nonneg (pow_nonneg hM _) (prod_nonneg fun _ _ ↦ retainedDensity_nonneg S T _)
    _ = M ^ k * (∑ p, retainedDensity S T p) ^ k := by rw [← mul_sum, ← Fintype.sum_pow]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sum_nonneg fun p _ ↦ retainedDensity_nonneg S T p) ?_ _) (pow_nonneg hM _)
      apply (retainedDensity_sum_le S T).trans
      gcongr

/-- S01. Exact weighted sieve comparison, summed over all ordered prime tuples. -/
theorem moment_comparison (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ p, |g p| ≤ M) (k : ℕ) :
    |momentSum S g k - S.size * model S g k| ≤
      M ^ k * (mass S + k) ^ k * errorSum S k := by
  have hexpand : momentSum S g k - S.size * model S g k =
      ∑ u : PrimeTuple P k, ∑ T ∈ (support u).powerset,
        coefficient S g u T * discrepancy S T := by
    unfold momentSum centered model
    simp_rw [Fintype.sum_pow]
    rw [sum_comm, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun u _ ↦ tuple_discrepancy S g u
  have hset (u : PrimeTuple P k) :
      (moduli P k).filter (fun T ↦ T ⊆ support u) = (support u).powerset := by
    ext T
    simp only [moduli, mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨And.right, fun hsub ↦ ⟨(card_le_card hsub).trans (support_card_le u), hsub⟩⟩
  rw [hexpand]
  calc
    _ ≤ ∑ u : PrimeTuple P k, ∑ T ∈ (support u).powerset,
        |coefficient S g u T| * |discrepancy S T| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ ↦ ?_)
      simpa only [abs_mul] using abs_sum_le_sum_abs
        (fun T ↦ coefficient S g u T * discrepancy S T) (support u).powerset
    _ = ∑ T ∈ moduli P k, (∑ u : PrimeTuple P k,
        if T ⊆ support u then |coefficient S g u T| else 0) * |discrepancy S T| := by
      simp_rw [← hset, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T _ ↦ ?_
      rw [sum_mul]
      exact sum_congr rfl fun u _ ↦ by by_cases h : T ⊆ support u <;> simp [h]
    _ ≤ _ := by
      unfold errorSum
      rw [mul_sum]
      refine sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_right
        (fixed_modulus_bound S g hM hg k (mem_filter.mp hT).2) (abs_nonneg _)

/-- Square-free products distinguish the moduli used in the sieve error sum. -/
theorem modulus_injective (P : PrimeSet) :
    Function.Injective (fun T : Finset ↥P.primes ↦ ∏ p ∈ T, (p : ℕ)) := by
  have hmem (T : Finset ↥P.primes) (p : ↥P.primes) :
      (p : ℕ) ∣ (∏ q ∈ T, (q : ℕ)) ↔ p ∈ T := by
    have hp := P.isPrime p p.property
    rw [(Nat.prime_iff.mp hp).dvd_finsetProd_iff]
    constructor
    · rintro ⟨q, hq, hd⟩
      have he : (p : ℕ) = q :=
        ((Nat.dvd_prime (P.isPrime q q.property)).mp hd).resolve_left hp.ne_one
      exact (Subtype.ext he : p = q) ▸ hq
    · exact fun h ↦ ⟨p, h, dvd_rfl⟩
  intro T U h
  change (∏ p ∈ T, (p : ℕ)) = ∏ p ∈ U, (p : ℕ) at h
  ext p
  rw [← hmem T p, ← hmem U p, h]

/-- S06. The arithmetic discrepancy has the uniform order in GS Proposition 4. -/
theorem moment_comparison_uniform (S : Data P) (g : ↥P.primes → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ p, |g p| ≤ M) {k : ℕ} (hk : 0 < k)
    (hMass : (k : ℝ) ^ 3 ≤ mass S) :
    |momentSum S g k - S.size * model S g k| ≤
      Real.exp 1 * M ^ k * mass S ^ k * errorSum S k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hμ : 0 < mass S := lt_of_lt_of_le (pow_pos (by linarith) _) hMass
  have h2 : (k : ℝ) ^ 2 ≤ mass S := (pow_le_pow_right₀ hk' (by decide : 2 ≤ 3)).trans hMass
  have hExp : (k : ℝ) * (k / mass S) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hμ, ← pow_two]
    exact h2
  have hbase : mass S + k ≤ mass S * Real.exp (k / mass S) := by
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k / mass S)) hμ.le
    have hval : mass S * ((k : ℝ) / mass S + 1) = mass S + k := by
      field_simp [hμ.ne']
      ring
    rwa [hval] at he
  have hpow : (mass S + k) ^ k ≤ mass S ^ k * Real.exp 1 := by
    calc
      _ ≤ (mass S * Real.exp (k / mass S)) ^ k :=
        pow_le_pow_left₀ (add_nonneg hμ.le (Nat.cast_nonneg _)) hbase _
      _ = mass S ^ k * Real.exp (k * (k / mass S)) := by rw [mul_pow, Real.exp_nat_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) (pow_nonneg hμ.le _)
  have he : 0 ≤ errorSum S k := sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (moment_comparison S g hM hg k).trans ?_
  calc
    _ ≤ M ^ k * (mass S ^ k * Real.exp 1) * errorSum S k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (pow_nonneg hM _)) he
    _ = _ := by ring

end ErdosKac.Sieve
