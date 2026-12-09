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
def LocalMomentBound : Prop :=
  ∀ p a : ℕ, p.Prime → 2 ≤ a → |localMean p a| ≤ varianceWeight p ∧ varianceWeight p ≤ b p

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
