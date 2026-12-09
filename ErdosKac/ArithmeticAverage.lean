import ErdosKac.LocalMoments
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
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

/-- A03. GS Proposition 2 with the Blueprint's subset-expansion error bound. -/
def ArithmeticProductAverage : Prop :=
  ∀ (P : PrimeSet) (k N : ℕ) (u : PrimeTuple P k),
    |(∑ n ∈ sample N, ∏ i, centeredFactor (u i) n) - N * tupleMean u| ≤ 2 ^ (support u).card

/-- A04. Summing the A03 error over all ordered tuples. -/
def MomentModelComparison : Prop :=
  ∀ (P : PrimeSet) (k N : ℕ), 0 < N →
    |average N (fun n ↦ truncated P n ^ k) - modelMoment P k| ≤
      (2 : ℝ) ^ k * (P.primes.card : ℝ) ^ k / N

end ErdosKac
