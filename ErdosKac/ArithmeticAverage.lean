import ErdosKac.LocalMoments
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.BigOperators
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace ErdosKac
open scoped ArithmeticFunction.Moebius

/-- B04. Replacing the integer quotient by a real quotient costs at most one. -/
theorem floor_count_error (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(((sample N).filter (d ∣ ·)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  rw [count_multiples, ← Nat.floor_div_eq_div (K := ℝ)]
  have hnonneg : 0 ≤ (N : ℝ) / d := div_nonneg (Nat.cast_nonneg N) (by exact_mod_cast hd.le)
  rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hnonneg))]
  linarith [Nat.lt_floor_add_one ((N : ℝ) / d)]

/-- B05. Distinct primes simultaneously divide n exactly when their product does. -/
theorem prod_distinct_primes_dvd (P : PrimeSet) (n : ℕ) :
    (∏ p ∈ P.primes, p) ∣ n ↔ ∀ p ∈ P.primes, p ∣ n := by
  constructor
  · exact fun h p hp ↦ (Finset.dvd_prod_of_mem id hp).trans h
  · exact Finset.prod_primes_dvd n (fun p hp ↦ Nat.prime_iff.mp (P.isPrime p hp))

private theorem coprime_count_eq_sum (N : ℕ) {m : ℕ} (hm : m ≠ 0) :
    (((sample N).filter (Nat.Coprime · m)).card : ℝ) =
      ∑ d ∈ m.divisors, (μ d : ℝ) * (((sample N).filter (d ∣ ·)).card : ℝ) := by
  have hcoprime (n : ℕ) :
      (if n.Coprime m then 1 else 0 : ℝ) = ∑ d ∈ m.divisors with d ∣ n, (μ d : ℝ) := by
    have hfilter : m.divisors.filter (· ∣ n) = (n.gcd m).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1.1⟩, Nat.gcd_ne_zero_right hm⟩,
        fun h ↦ ⟨⟨h.1.2, hm⟩, h.1.1⟩⟩
    rw [hfilter]
    simpa only [ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply,
      ArithmeticFunction.intCoe_apply, Nat.coprime_iff_gcd_eq_one] using
      (ArithmeticFunction.coe_mul_zeta_apply (f := (μ : ArithmeticFunction ℝ)) (x := n.gcd m))
  calc
    _ = ∑ n ∈ sample N, (if n.Coprime m then 1 else 0 : ℝ) := by
      simp
    _ = ∑ d ∈ m.divisors, ∑ n ∈ sample N, (if d ∣ n then (μ d : ℝ) else 0) := by
      simp_rw [hcoprime, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter (d ∣ ·) (fun _ ↦ (μ d : ℝ)), Finset.sum_const, nsmul_eq_mul,
        mul_comm]

private theorem totient_div_eq_sum {m : ℕ} (hm : 0 < m) :
    (m.totient : ℝ) / m = ∑ d ∈ m.divisors, (μ d : ℝ) / d := by
  have hsum : ∀ (n : ℕ), 0 < n → (∑ d ∈ n.divisors, (d.totient : ℝ)) = n := by
    intro n _
    exact_mod_cast Nat.sum_totient n
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum m hm
  rw [Nat.sum_divisorsAntidiagonal (fun d q ↦ (μ d : ℝ) * q)] at h
  rw [← h, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmul : ((m / d : ℕ) : ℝ) * d = m := by exact_mod_cast Nat.div_mul_cancel hdvd
  field_simp
  rw [mul_assoc, hmul]

/-- B06. The uniform coprime count estimate from Note §3 by Möbius inversion. -/
theorem count_coprime (N : ℕ) {m : ℕ} (hm : 0 < m) :
    |(((sample N).filter (Nat.Coprime · m)).card : ℝ) - N * (m.totient : ℝ) / m|
      ≤ (m.divisors.card : ℝ) := by
  have hmain : (N : ℝ) * m.totient / m =
      ∑ d ∈ m.divisors, (μ d : ℝ) * ((N : ℝ) / d) := by
    rw [mul_div_assoc, totient_div_eq_sum hm, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun d _ ↦ by ring)
  rw [coprime_count_eq_sum N hm.ne', hmain, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ d ∈ m.divisors, |(μ d : ℝ) * ((((sample N).filter (d ∣ ·)).card : ℝ) - (N : ℝ) / d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ m.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [abs_mul]
      simpa only [one_mul] using mul_le_mul hμ
        (floor_count_error N (Nat.pos_of_mem_divisors hd)) (abs_nonneg _) zero_le_one
    _ = _ := by simp

private theorem prod_indicator_eq_indicator_prod {P : PrimeSet} (T : Finset ↥P.primes) (n : ℕ) :
    (∏ p ∈ T, indicator p n) = indicator (∏ p ∈ T, (p : ℕ)) n := by
  let Q : PrimeSet :=
    ⟨T.map (Function.Embedding.subtype _), fun p hp ↦ by
      obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp
      exact P.isPrime q q.property⟩
  have hdiv : (∏ p ∈ T, (p : ℕ)) ∣ n ↔ ∀ p ∈ T, (p : ℕ) ∣ n := by
    simpa [Q, Finset.prod_map, Finset.mem_map] using prod_distinct_primes_dvd Q n
  simp only [indicator, hdiv]
  by_cases h : ∀ p ∈ T, (p : ℕ) ∣ n
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun p hp ↦ if_pos (h p hp))
  · rw [if_neg h]
    push Not at h
    obtain ⟨p, hp, hnd⟩ := h
    exact Finset.prod_eq_zero hp (if_neg hnd)

/-- The two coefficients in the affine expansion of a power of the centered indicator. -/
private theorem subset_factor_bounds {p : ℕ} (hp : p.Prime) (a : ℕ) :
    |(-b p) ^ a| ≤ 1 ∧ |(1 - b p) ^ a - (-b p) ^ a| ≤ 1 := by
  have hb₀ : 0 ≤ b p := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hb₁ : b p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hc₀ : 0 ≤ 1 - b p := sub_nonneg.mpr hb₁
  have hc₁ : 1 - b p ≤ 1 := sub_le_self 1 hb₀
  constructor
  · rw [abs_pow, abs_neg, abs_of_nonneg hb₀]
    exact pow_le_one₀ hb₀ hb₁
  · rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp
    calc
      _ ≤ |(1 - b p) ^ a| + |(-b p) ^ a| := abs_sub _ _
      _ = (1 - b p) ^ a + b p ^ a := by simp only [abs_pow, abs_neg, abs_of_nonneg hc₀,
        abs_of_nonneg hb₀]
      _ ≤ (1 - b p) ^ 1 + b p ^ 1 :=
        add_le_add (pow_le_pow_of_le_one hc₀ hc₁ ha) (pow_le_pow_of_le_one hb₀ hb₁ ha)
      _ = 1 := by simp

/-- A03. GS Proposition 2 with the Blueprint's subset expansion on distinct primes. -/
theorem arithmetic_product_average (P : PrimeSet) (k N : ℕ) (u : PrimeTuple P k) :
    |(∑ n ∈ sample N, ∏ i, centeredFactor (u i) n) - N * tupleMean u| ≤
      2 ^ (support u).card := by
  let Q := support u
  let B (p : ↥P.primes) := (-b p) ^ multiplicity u p
  let D (p : ↥P.primes) := (1 - b p) ^ multiplicity u p - B p
  let modulus (T : Finset ↥P.primes) := ∏ p ∈ T, (p : ℕ)
  let coeff (T : Finset ↥P.primes) := (∏ p ∈ T, D p) * ∏ p ∈ Q \ T, B p
  have hcoeff (T : Finset ↥P.primes) : |coeff T| ≤ 1 := by
    have hb (p : ↥P.primes) := subset_factor_bounds (P.isPrime p p.property) (multiplicity u p)
    dsimp only [coeff]
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    exact mul_le_one₀ (Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun p _ ↦ (hb p).2))
      (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.prod_le_one (fun _ _ ↦ abs_nonneg _) (fun p _ ↦ (hb p).1))
  have hsplit (n : ℕ) (p : ↥P.primes) :
      centeredFactor p n ^ multiplicity u p = D p * indicator p n + B p := by
    by_cases h : (p : ℕ) ∣ n <;>
      simp [centered_indicator_cases, indicator, h, D, B]
  have hexpand (n : ℕ) :
      (∏ i, centeredFactor (u i) n) = ∑ T ∈ Q.powerset, coeff T * indicator (modulus T) n := by
    rw [group_tuple_by_multiplicity]
    simp_rw [hsplit, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp only [coeff, modulus]
    rw [Finset.prod_mul_distrib, prod_indicator_eq_indicator_prod]
    ring
  have hsample : (∑ n ∈ sample N, ∏ i, centeredFactor (u i) n) =
      ∑ T ∈ Q.powerset, coeff T * (((sample N).filter (modulus T ∣ ·)).card : ℝ) := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum]
    simp [indicator]
  have hmodel : (N : ℝ) * tupleMean u =
      ∑ T ∈ Q.powerset, coeff T * ((N : ℝ) / modulus T) := by
    have hlocal (p : ↥P.primes) : localMean p (multiplicity u p) = D p * b p + B p := by
      dsimp only [localMean, D, B]
      ring
    have hinv (T : Finset ↥P.primes) : (∏ p ∈ T, b p) = (modulus T : ℝ)⁻¹ := by
      simp only [b, modulus, Nat.cast_prod, Finset.prod_inv_distrib]
    simp_rw [tupleMean, hlocal, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_mul_distrib, hinv, div_eq_mul_inv]
    dsimp only [coeff]
    ring
  rw [hsample, hmodel, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    _ ≤ ∑ T ∈ Q.powerset, |coeff T *
        ((((sample N).filter (modulus T ∣ ·)).card : ℝ) - (N : ℝ) / modulus T)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ Q.powerset, (1 : ℝ) := by
      refine Finset.sum_le_sum fun T _ ↦ ?_
      have hpos : 0 < modulus T := Finset.prod_pos (fun p _ ↦ (P.isPrime p p.property).pos)
      rw [abs_mul]
      exact mul_le_one₀ (hcoeff T) (abs_nonneg _) (floor_count_error N hpos)
    _ = _ := by simp [Finset.card_powerset, Q]

/-- A04. Summing the A03 error over all ordered tuples. -/
theorem moment_model_comparison (P : PrimeSet) (k N : ℕ) (hN : 0 < N) :
    |average N (fun n ↦ truncated P n ^ k) - modelMoment P k| ≤
      (2 : ℝ) ^ k * (P.primes.card : ℝ) ^ k / N := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hsum : (∑ n ∈ sample N, truncated P n ^ k) =
      ∑ u : PrimeTuple P k, ∑ n ∈ sample N, ∏ i, centeredFactor (u i) n := by
    simp_rw [power_sum_tuple_expansion]
    exact Finset.sum_comm
  have hnorm : average N (fun n ↦ truncated P n ^ k) - modelMoment P k =
      ((∑ n ∈ sample N, truncated P n ^ k) - N * modelMoment P k) / N := by
    unfold average
    rw [sub_div, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hN'.ne']
  rw [hnorm, abs_div, abs_of_pos hN']
  apply div_le_div_of_nonneg_right _ hN'.le
  rw [hsum, modelMoment, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ u : PrimeTuple P k, |(∑ n ∈ sample N, ∏ i, centeredFactor (u i) n) - N * tupleMean u| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _u : PrimeTuple P k, (2 : ℝ) ^ k := by
      refine Finset.sum_le_sum fun u _ ↦ (arithmetic_product_average P k N u).trans ?_
      have hcard : (support u).card ≤ k := by
        simpa [support] using (Finset.card_image_le (s := Finset.univ) (f := u))
      exact pow_le_pow_right₀ (by norm_num) hcard
    _ = _ := by simp [PrimeTuple, mul_comm]

end ErdosKac
