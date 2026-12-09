import ErdosKac.Basic

namespace ErdosKac

/-- The real-valued indicator of divisibility by p. -/
def indicator (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

/-- The reciprocal used to center the divisibility indicator. -/
noncomputable abbrev b (p : ℕ) : ℝ := (p : ℝ)⁻¹

/-- The centered divisibility indicator f_p(n) from Note §4. -/
noncomputable def centeredFactor (p n : ℕ) : ℝ := indicator p n - b p

noncomputable def varianceWeight (p : ℕ) : ℝ := b p * (1 - b p)
noncomputable def primeHarmonic (P : PrimeSet) : ℝ := ∑ p ∈ P.primes, b p
noncomputable def varianceSum (P : PrimeSet) : ℝ := ∑ p ∈ P.primes, varianceWeight p
noncomputable def truncated (P : PrimeSet) (n : ℕ) : ℝ := ∑ p ∈ P.primes, centeredFactor p n

/-- B02. The indicator sum counts each distinct divisor prime once, Note §1. -/
theorem omega_eq_sum_indicators {n : ℕ} (hn : 0 < n) :
    (omega n : ℝ) = ∑ p ∈ Nat.primesLE n, indicator p n := by
  have hs : (Nat.primesLE n).filter (· ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨h.1.2, h.2, hn.ne'⟩, fun h ↦ ⟨⟨Nat.le_of_dvd hn h.2.1, h.1⟩, h.2.1⟩⟩
  simp [indicator, hs, omega_eq_card_primeFactors]

/-- L01. The two values of the centered divisibility indicator, Note §4. -/
theorem centered_indicator_cases (p n : ℕ) :
    centeredFactor p n = if p ∣ n then 1 - b p else -b p := by
  by_cases h : p ∣ n <;> simp [centeredFactor, indicator, h]

/-- L01. The centered indicator has absolute value at most one for prime p. -/
theorem centered_indicator_abs_le_one {p : ℕ} (hp : p.Prime) (n : ℕ) :
    |centeredFactor p n| ≤ 1 := by
  have hb₀ : 0 ≤ b p := inv_nonneg.mpr (Nat.cast_nonneg p)
  have hb₁ : b p ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_lt.le)
  rw [centered_indicator_cases]
  split
  · rw [abs_of_nonneg (sub_nonneg.mpr hb₁)]
    exact sub_le_self _ hb₀
  · simpa [abs_of_nonneg hb₀] using hb₁

/-- The truncated centered sum is the indicator sum minus its reciprocal sum. -/
theorem truncated_eq_sum_indicators_sub_harmonic (P : PrimeSet) (n : ℕ) :
    truncated P n = (∑ p ∈ P.primes, indicator p n) - primeHarmonic P := by
  simp only [truncated, centeredFactor, primeHarmonic, Finset.sum_sub_distrib]

/-- The number of distinct prime factors strictly above the cutoff. -/
noncomputable def largePrimeCount (z : ℝ) (n : ℕ) : ℕ :=
  (n.primeFactors.filter fun p : ℕ ↦ z < (p : ℝ)).card

/-- B07. Splitting the distinct prime factors at the real cutoff. -/
theorem omega_split {n : ℕ} (hn : 0 < n) (z : ℝ) :
    (omega n : ℝ) = (∑ p ∈ (primesUpTo z).primes, indicator p n) + largePrimeCount z n := by
  have hsmall : ((primesUpTo z).primes.filter (· ∣ n)) =
      n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z) := by
    ext p
    simp only [primesUpTo, Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h ↦ ⟨⟨h.1.2, h.2, hn.ne'⟩, (Nat.le_floor_iff' h.1.2.ne_zero).mp h.1.1⟩,
      fun h ↦ ⟨⟨(Nat.le_floor_iff' h.1.1.ne_zero).mpr h.2, h.1.1⟩, h.1.2.1⟩⟩
  have hcard := Finset.card_filter_add_card_filter_not
    (s := n.primeFactors) (fun p : ℕ ↦ (p : ℝ) ≤ z)
  have hsplit : (n.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)).card +
      largePrimeCount z n = n.primeFactors.card := by
    simpa only [largePrimeCount, not_le] using hcard
  simpa [indicator, hsmall, omega_eq_card_primeFactors] using
    congrArg (fun k : ℕ ↦ (k : ℝ)) hsplit.symm

end ErdosKac
