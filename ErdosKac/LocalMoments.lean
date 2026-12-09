import ErdosKac.Indicators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace ErdosKac

abbrev PrimeTuple (P : PrimeSet) (k : ℕ) := Fin k → ↥P.primes
def support {P k} (u : PrimeTuple P k) := Finset.univ.image u
def multiplicity {P k} (u : PrimeTuple P k) (p : ↥P.primes) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = p).card

noncomputable def localMean (p a : ℕ) : ℝ :=
  b p * (1 - b p) ^ a + (1 - b p) * (-b p) ^ a
noncomputable def tupleMean {P k} (u : PrimeTuple P k) : ℝ :=
  ∏ p ∈ support u, localMean p (multiplicity u p)
noncomputable def modelMoment (P : PrimeSet) (k : ℕ) : ℝ := ∑ u : PrimeTuple P k, tupleMean u

/-- L02. A singleton factor vanishes, GS Proposition 2. -/
theorem local_moment_one (p : ℕ) : localMean p 1 = 0 := by unfold localMean; ring

/-- L03. A paired prime contributes its variance, GS (10). -/
theorem local_moment_two (p : ℕ) : localMean p 2 = varianceWeight p := by
  unfold localMean varianceWeight
  ring

/-- L05. Singleton cancellation in the actual tuple product. -/
theorem singleton_vanishes {P k} {u : PrimeTuple P k} {p} (hp : p ∈ support u)
    (ha : multiplicity u p = 1) : tupleMean u = 0 := by
  exact Finset.prod_eq_zero hp (by rw [ha, local_moment_one])

/-- L04. Higher centered local moments are bounded by the local variance. -/
theorem local_moment_bound {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    |localMean p a| ≤ varianceWeight p ∧ varianceWeight p ≤ b p := by
  have hb₀ : 0 ≤ b p := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hb₁ : b p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  have hc₀ : 0 ≤ 1 - b p := sub_nonneg.mpr hb₁
  have hc₁ : 1 - b p ≤ 1 := sub_le_self 1 hb₀
  constructor
  · calc
      |localMean p a| ≤ b p * (1 - b p) ^ a + (1 - b p) * b p ^ a := by
        unfold localMean
        simpa only [abs_mul, abs_pow, abs_neg, abs_of_nonneg hb₀, abs_of_nonneg hc₀] using
          abs_add_le (b p * (1 - b p) ^ a) ((1 - b p) * (-b p) ^ a)
      _ ≤ b p * (1 - b p) ^ 2 + (1 - b p) * b p ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hc₀ hc₁ ha) hb₀)
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb₀ hb₁ ha) hc₀)
      _ = varianceWeight p := by rw [← local_moment_two]; simp [localMean]
  · unfold varianceWeight
    exact mul_le_of_le_one_right hb₀ hc₁

/-- A01. Expand the power as a sum over ordered prime tuples, GS p. 4. -/
theorem power_sum_tuple_expansion (P : PrimeSet) (n k : ℕ) :
    truncated P n ^ k = ∑ u : PrimeTuple P k, ∏ i, centeredFactor (u i) n := by
  rw [truncated, ← Finset.sum_attach]
  exact Fintype.sum_pow (fun p : ↥P.primes ↦ centeredFactor p n) k

/-- A02. Regroup each tuple product by its actual multiplicities. -/
theorem group_tuple_by_multiplicity {P k} (u : PrimeTuple P k) (n : ℕ) :
    (∏ i, centeredFactor (u i) n) =
      ∏ p ∈ support u, centeredFactor p n ^ multiplicity u p := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin k)), u i ∈ support u :=
    fun i hi ↦ Finset.mem_image_of_mem u hi
  simpa only [multiplicity, Finset.prod_const] using
    (Finset.prod_fiberwise_of_maps_to' h (fun p : ↥P.primes ↦ centeredFactor p n)).symm

end ErdosKac
