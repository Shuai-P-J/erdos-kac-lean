import ErdosKac.SieveLimit
import ErdosKac.GaussianMoments
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace ErdosKac.Sieve

open Filter Finset Topology
open scoped Classical

/-- The strongly additive extension of a function on prime labels. -/
noncomputable def additiveFromPrimes (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∑ p ∈ a.primeFactors, w p

theorem additiveFromPrimes_prime (w : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    additiveFromPrimes w p = w p := by simp [additiveFromPrimes, hp.primeFactors]

@[simp] theorem additiveFromPrimes_one (w : ℕ → ℝ) : additiveFromPrimes w 1 = 0 := by
  simp [additiveFromPrimes]

theorem additiveFromPrimes_coprime (w : ℕ → ℝ) {a b : ℕ} (h : a.Coprime b) :
    additiveFromPrimes w (a * b) = additiveFromPrimes w a + additiveFromPrimes w b := by
  simp only [additiveFromPrimes, h.primeFactors_mul, sum_union h.disjoint_primeFactors]

theorem additiveFromPrimes_pow (w : ℕ → ℝ) (a : ℕ) {j : ℕ} (hj : j ≠ 0) :
    additiveFromPrimes w (a ^ j) = additiveFromPrimes w a := by
  rw [additiveFromPrimes, Nat.primeFactors_pow _ hj, additiveFromPrimes]

/-- Multiplicities in the list of polynomial values are retained by indexing with the input primes. -/
noncomputable def polynomialPrimeData (P : PrimeSet) (f : Polynomial ℤ) (n : ℕ)
    (b : ↥P.primes → ℝ) (hb : ∀ p, 0 ≤ b p) (hb' : ∀ p, b p ≤ 1) : Data P where
  size := (Nat.primesLE n).card
  value i :=
    let p : ↥(Nat.primesLE n) := ((Nat.primesLE n).equivFinOfCardEq rfl).symm i
    (f.eval ((p : ℕ) : ℤ)).natAbs
  density := b
  density_nonneg := hb
  density_le_one := hb'

private theorem primeData_moment_eq (P : PrimeSet) (f : Polynomial ℤ) (n : ℕ)
    (b : ↥P.primes → ℝ) (hb : ∀ p, 0 ≤ b p) (hb' : ∀ p, b p ≤ 1)
    (w : ℕ → ℝ) (A B : ℝ) (k : ℕ) :
    finiteMoment (fun i ↦ (additiveFromPrimes w ((polynomialPrimeData P f n b hb hb').value i) - A) /
        Real.sqrt B) k =
      (∑ p ∈ Nat.primesLE n, ((additiveFromPrimes w (f.eval (p : ℤ)).natAbs - A) / Real.sqrt B) ^ k) /
        (Nat.primesLE n).card := by
  let G (p : ℕ) : ℝ := ((additiveFromPrimes w (f.eval (p : ℤ)).natAbs - A) / Real.sqrt B) ^ k
  let e := (Nat.primesLE n).equivFinOfCardEq rfl
  have hs : (∑ i : Fin (Nat.primesLE n).card, G (e.symm i)) = ∑ p ∈ Nat.primesLE n, G p := by
    rw [← sum_coe_sort (Nat.primesLE n) G]
    exact Fintype.sum_equiv e.symm (fun i ↦ G (e.symm i)) (fun p ↦ G p) (fun _ ↦ rfl)
  exact congrArg (fun a : ℝ ↦ a / (Nat.primesLE n).card) hs

/-- A03. Corrected polynomial-at-primes application from explicit sieve estimates.

For the number-theoretic application, b comes from densities of reduced roots.
The discrepancy hypothesis is an analytic input about the sample and the moduli.
The cutoff Q and density data may be chosen separately for each fixed k. -/
theorem polynomial_prime_moment_from_sieve (f : Polynomial ℤ) (w : ℕ → ℝ)
    (Q : ℕ → PrimeSet) (b : ∀ n, ↥(Q n).primes → ℝ)
    (hb : ∀ n p, 0 ≤ b n p) (hb' : ∀ n p, b n p ≤ 1)
    (hw : ∀ p, |w p| ≤ 1) (A B : ℕ → ℝ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let S := fun n ↦ polynomialPrimeData (Q n) f n (b n) (hb n) (hb' n)
    let g := fun n (p : ↥(Q n).primes) ↦ w p
    Tendsto (fun n ↦ modelVariance (S n) (g n)) atTop atTop →
    (∀ᶠ n in atTop, 0 < B n) →
    Tendsto (fun n ↦ modelVariance (S n) (g n) / B n) atTop (𝓝 1) →
    (∀ᶠ n in atTop, ∀ i,
      |(additiveFromPrimes w ((S n).value i) - A n) - centered (S n) (g n) ((S n).value i)| ≤ C) →
    (∀ j ≤ k, Tendsto (fun n ↦ normalizedError (S n) (g n) j) atTop (𝓝 0)) →
    Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, ((additiveFromPrimes w (f.eval (p : ℤ)).natAbs - A n) / Real.sqrt (B n)) ^ k) /
        (Nat.primesLE n).card) atTop (𝓝 (gaussianMomentCoeff k)) := by
  intro S g hV hB hScale htrunc herror
  have hN : ∀ᶠ n in atTop, 0 < (S n).size := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    exact card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨hn, Nat.prime_two⟩⟩
  have h := halberstam_moment_from_sieve S g (fun _ p ↦ hw p)
    (fun n i ↦ additiveFromPrimes w ((S n).value i)) A B hN hV hB hScale hC htrunc k herror
  exact h.congr fun n ↦ primeData_moment_eq (Q n) f n (b n) (hb n) (hb' n) w (A n) (B n) k

/-- Reduced residue class roots represented by integers from 1 to q-1. -/
noncomputable def reducedRoots (f : Polynomial ℤ) (q : ℕ) : Finset ℕ :=
  (Ico 1 q).filter fun a ↦ a.Coprime q ∧ (q : ℤ) ∣ f.eval (a : ℤ)

noncomputable def reducedPrimeDensity (f : Polynomial ℤ) (q : ℕ) : ℝ :=
  (reducedRoots f q).card / ((q - 1 : ℕ) : ℝ)

theorem reducedPrimeDensity_nonneg (f : Polynomial ℤ) (q : ℕ) :
    0 ≤ reducedPrimeDensity f q := by
  unfold reducedPrimeDensity
  positivity

theorem reducedPrimeDensity_le_one (f : Polynomial ℤ) (q : ℕ) (hq : q.Prime) :
    reducedPrimeDensity f q ≤ 1 := by
  have hpos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.sub_pos_of_lt hq.one_lt)
  have hc := card_filter_le (s := Ico 1 q) (p := fun a ↦ a.Coprime q ∧ (q : ℤ) ∣ f.eval (a : ℤ))
  rw [Nat.card_Ico] at hc
  exact (div_le_one hpos).2 (by exact_mod_cast hc)

/-- For polynomial values at the primes, the conditional limit is the moment of the
standard Gaussian measure. The model uses densities of reduced residue class roots. -/
theorem polynomial_prime_gaussian_moment (f : Polynomial ℤ) (w : ℕ → ℝ)
    (Q : ℕ → PrimeSet) (hw : ∀ p, |w p| ≤ 1) (A B : ℕ → ℝ) (k : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    let S := fun n ↦ polynomialPrimeData (Q n) f n (fun p ↦ reducedPrimeDensity f p)
      (fun p ↦ reducedPrimeDensity_nonneg f p)
      (fun p ↦ reducedPrimeDensity_le_one f p ((Q n).isPrime p p.property))
    let g := fun n (p : ↥(Q n).primes) ↦ w p
    Tendsto (fun n ↦ modelVariance (S n) (g n)) atTop atTop →
    (∀ᶠ n in atTop, 0 < B n) →
    Tendsto (fun n ↦ modelVariance (S n) (g n) / B n) atTop (𝓝 1) →
    (∀ᶠ n in atTop, ∀ i,
      |(additiveFromPrimes w ((S n).value i) - A n) - centered (S n) (g n) ((S n).value i)| ≤ C) →
    (∀ j ≤ k, Tendsto (fun n ↦ normalizedError (S n) (g n) j) atTop (𝓝 0)) →
    Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE n, ((additiveFromPrimes w (f.eval (p : ℤ)).natAbs - A n) / Real.sqrt (B n)) ^ k) /
        (Nat.primesLE n).card) atTop (𝓝 (∫ x : ℝ, x ^ k ∂(ProbabilityTheory.gaussianReal 0 1))) := by
  rw [(normal_moment_formula k).2]
  exact polynomial_prime_moment_from_sieve f w Q (fun _ p ↦ reducedPrimeDensity f p)
    (fun _ p ↦ reducedPrimeDensity_nonneg f p)
    (fun n p ↦ reducedPrimeDensity_le_one f p ((Q n).isPrime p p.property)) hw A B k hC

private theorem primeHarmonic_atTop : Tendsto (fun n : ℕ ↦ primeHarmonic (primesUpTo n)) atTop atTop := by
  have h := prime_variance_estimate.2.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply tendsto_atTop.2
  intro t
  filter_upwards [h.eventually_ge_atTop t] with n hn
  have hge : varianceSum (primesUpTo n) ≤ primeHarmonic (primesUpTo n) := by
    rw [varianceSum_eq_primeHarmonic_sub_squares]
    exact sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact hn.trans hge

/-- A04. For the printed application with f(T)=T and F=ω, the proposed second moment
diverges along x=n+1. The all-residue root count is one for each prime. -/
theorem identity_polynomial_second_moment_diverges :
    Tendsto (fun n : ℕ ↦
      (∑ p ∈ Nat.primesLE (n + 1), ((omega p : ℝ) - primeHarmonic (primesUpTo n)) ^ 2) /
        ((Nat.primesLE (n + 1)).card * primeHarmonic (primesUpTo n))) atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    primeHarmonic_atTop.eventually_ge_atTop (max 2 (t + 2))] with n hn hA
  let A := primeHarmonic (primesUpTo n)
  let P' := Nat.primesLE (n + 1)
  have hApos : 0 < A := by
    have htwo := (le_max_left 2 (t + 2)).trans hA
    linarith
  have hsize : 0 < (P'.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨2, Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩⟩
  have hsum : (∑ p ∈ P', ((omega p : ℝ) - A) ^ 2) = P'.card * (1 - A) ^ 2 := by
    calc
      _ = ∑ _p ∈ P', (1 - A) ^ 2 := by
        refine sum_congr rfl fun p hp ↦ ?_
        rw [omega_eq_card_primeFactors, (Nat.mem_primesLE.mp hp).2.primeFactors]
        simp
      _ = _ := by simp [nsmul_eq_mul]
  change t ≤ (∑ p ∈ P', ((omega p : ℝ) - A) ^ 2) / (P'.card * A)
  rw [hsum, mul_div_mul_left _ _ hsize.ne']
  have ht : t + 2 ≤ A := (le_max_right 2 (t + 2)).trans hA
  apply (le_div_iff₀ hApos).2
  nlinarith [mul_nonneg hApos.le (sub_nonneg.mpr ht)]

end ErdosKac.Sieve
