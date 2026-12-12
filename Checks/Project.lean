import ErdosKac
import Lean.Util.CollectAxioms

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

-- State the real-endpoint result using the sample, arithmetic function, and Gaussian explicitly.
example (t : ℝ) :
    Tendsto (fun x : ℝ ↦
      ((Finset.Icc 1 ⌊x⌋₊).filter fun n : ℕ ↦
        ((ArithmeticFunction.cardDistinctFactors n : ℝ) - Real.log (Real.log x)) /
          Real.sqrt (Real.log (Real.log x)) ≤ t).card / x)
      atTop (𝓝 ((gaussianReal 0 1).real (Set.Iic t))) := by
  classical
  exact erdos_kac_real_cdf t

-- B03 uses Nat division, which is the floor of the real quotient.
example (N d : ℕ) : ((sample N).filter (d ∣ ·)).card = ⌊(N : ℝ) / d⌋₊ := by
  rw [count_multiples, Nat.floor_div_eq_div]

example : Nat.card (PairPartitions 0) = 1 :=
  (pairing_count_eq_div 0).trans (by decide)

example : Nat.card (PairPartitions 1) = 1 :=
  (pairing_count_eq_div 1).trans (by decide)

example (P : PrimeSet) :
    (∑ u : PrimeTuple P 0, if ∀ p ∈ support u, multiplicity u p = 2
      then 0 else |tupleMean u|) = 0 := by
  classical
  simp [support]

example (P : PrimeSet) (h : P.primes = ∅) {m : ℕ} (hm : 0 < m) :
    injectiveWeight P m = 0 := by
  classical
  have : IsEmpty ↥P.primes := ⟨fun p ↦ by simpa [h] using p.property⟩
  have : IsEmpty (Fin m ↪ ↥P.primes) := ⟨fun q ↦ isEmptyElim (q ⟨0, hm⟩)⟩
  simp [injectiveWeight]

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
#print axioms tuplePartitionEquiv
#print axioms labelled_multiplicity
#print axioms fiber_partition_count
#print axioms no_singletons_support
#print axioms no_singletons_card_le
#print axioms pairing_count
#print axioms pairing_count_eq_div
#print axioms paired_weighted_sum
#print axioms collision_bound
#print axioms collision_difference_eq_zero
#print axioms nonpair_contribution
#print axioms nonpair_contribution_all
#print axioms model_even_moment
#print axioms model_odd_moment
#print axioms truncated_even_moment
#print axioms truncated_odd_moment
#print axioms cutoff_asymptotics
#print axioms large_prime_factor_bound
#print axioms centered_omega_truncation
#print axioms truncated_absolute_moments
#print axioms remove_truncation
#print axioms all_normalized_moments
#print axioms normal_moment_formula
#print axioms empirical_moment_identity
#print axioms gaussian_moment_method
#print axioms erdos_kac_weak
#print axioms erdos_kac_nat_cdf
#print axioms erdos_kac_real_cdf
#print axioms ErdosKacWeak
#print axioms ErdosKacNatCDF
#print axioms ErdosKacRealCDF

#print axioms ErdosKac.Sieve.modulus_injective
#print axioms ErdosKac.nonSingleton_card_mul_factorial_le
#print axioms ErdosKac.Sieve.moment_comparison_uniform
#print axioms ErdosKac.Sieve.weighted_even_uniform
#print axioms ErdosKac.Sieve.weighted_odd_uniform
#print axioms ErdosKac.Sieve.weighted_odd_uniform_gamma
#print axioms ErdosKac.Sieve.unweighted_even_uniform
#print axioms ErdosKac.Sieve.unweighted_odd_uniform
#print axioms ErdosKac.Sieve.normalized_sieve_moment
#print axioms ErdosKac.Sieve.halberstam_moment_from_sieve
#print axioms ErdosKac.Sieve.polynomial_prime_gaussian_moment
#print axioms ErdosKac.Sieve.identity_polynomial_second_moment_diverges

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``ErdosKac.erdos_kac_real_cdf,
    ``ErdosKac.Sieve.modulus_injective,
    ``ErdosKac.nonSingleton_card_mul_factorial_le,
    ``ErdosKac.Sieve.moment_comparison_uniform,
    ``ErdosKac.Sieve.weighted_even_uniform,
    ``ErdosKac.Sieve.weighted_odd_uniform,
    ``ErdosKac.Sieve.weighted_odd_uniform_gamma,
    ``ErdosKac.Sieve.unweighted_even_uniform,
    ``ErdosKac.Sieve.unweighted_odd_uniform,
    ``ErdosKac.Sieve.normalized_sieve_moment,
    ``ErdosKac.Sieve.halberstam_moment_from_sieve,
    ``ErdosKac.Sieve.polynomial_prime_gaussian_moment,
    ``ErdosKac.Sieve.identity_polynomial_second_moment_diverges]
  for target in targets do
    let axioms ← collectAxioms target
    let unexpected := axioms.filter fun axiomName ↦ !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "Unexpected axioms in {target}: {unexpected.toList}"
