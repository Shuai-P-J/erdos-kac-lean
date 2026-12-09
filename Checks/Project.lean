import ErdosKac

open ErdosKac Filter Topology
open MeasureTheory ProbabilityTheory

/- Re-run after lake build. These definitions elaborate the full target propositions. -/
#print ErdosKacWeak
#print ErdosKacNatCDF
#print ErdosKacRealCDF
#print MertensEstimate
#print GaussianMomentCriterion

example (x : ℝ) (n : ℕ) :
    normalizedAt x n = ((ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log x)) /
      Real.sqrt (Real.log (Real.log x)) := rfl

example : ErdosKacRealCDF =
    (∀ t : ℝ, Tendsto (fun x : ℝ ↦
      (countBelow ⌊x⌋₊ x t : ℝ) / x) atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t)))) := rfl

-- B03 uses Nat division, which is the floor of the real quotient.
example (N d : ℕ) : ((sample N).filter (d ∣ ·)).card = ⌊(N : ℝ) / d⌋₊ := by
  rw [count_multiples, Nat.floor_div_eq_div]

#print axioms card_sample
#print axioms average_one
#print axioms omega_eq_sum_indicators
#print axioms count_multiples
#print axioms floor_count_error
#print axioms prod_distinct_primes_dvd
#print axioms count_coprime
#print axioms omega_split
#print axioms centered_indicator_cases
#print axioms centered_indicator_abs_le_one
#print axioms truncated_eq_sum_indicators_sub_harmonic
#print axioms ErdosKac.Mertens.mertens_second
#print axioms prime_square_sum_bounded
#print axioms mertens_prime_reciprocals
#print axioms varianceSum_eq_primeHarmonic_sub_squares
#print axioms prime_variance_estimate
#print axioms local_moment_one
#print axioms local_moment_two
#print axioms local_moment_bound
#print axioms singleton_vanishes
#print axioms power_sum_tuple_expansion
#print axioms group_tuple_by_multiplicity
#print axioms arithmetic_product_average
#print axioms moment_model_comparison
#print axioms ErdosKacWeak
#print axioms ErdosKacNatCDF
#print axioms ErdosKacRealCDF
