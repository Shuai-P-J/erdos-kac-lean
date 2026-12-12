import Mathlib

/- Re-run with lake env lean Checks/LibraryAudit.lean against the project lockfile. -/
open Filter Topology MeasureTheory ProbabilityTheory

-- B01–B07. Positive interval, distinct factors, floor count and coprimality.
#check Nat.card_Icc
#check ArithmeticFunction.cardDistinctFactors_apply
#check Nat.mem_primeFactors
#check Nat.mem_primesLE
#check Nat.card_multiples'
#check Nat.floor_div_eq_div
#check Nat.floor_le
#check Nat.lt_floor_add_one
#check Nat.le_floor_iff'
#check Finset.prod_primes_dvd
#check ArithmeticFunction.moebius_mul_coe_zeta
#check ArithmeticFunction.coe_moebius_mul_coe_zeta
#check ArithmeticFunction.abs_moebius_le_one
#check ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
#check Nat.sum_totient
#check Nat.totient_eq_mul_prod_factors
#check Finset.card_filter_add_card_filter_not

-- P01–P03. Summability and analytic number theory interfaces.
#check Nat.Primes.summable_rpow
#check Nat.Primes.not_summable_one_div
#check Real.summable_nat_pow_inv
#check riemannZeta_eulerProduct_hasProd
#check isBigO_riemannZeta_sub_one_div
#check Chebyshev.eventually_primeCounting_le
#check Chebyshev.theta_eq_sum_primesLE_log
#check Chebyshev.theta_le_log4_mul_x
#check sum_mul_eq_sub_sub_integral_mul
example : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 : ℝ)) :=
  Nat.Primes.summable_rpow.mpr (by norm_num)

-- L01–L05, A01–A04, C01–C06, M01–M04.
#check Finset.prod_eq_zero
#check Fintype.sum_pow
#check Finset.prod_fiberwise_of_maps_to'
#check Finset.prod_add
#check Finset.card_powerset
#check Finset.abs_prod
#check Finset.prod_le_one
#check Finset.prod_inv_distrib
#check Finset.abs_sum_le_sum_abs
#check Finset.sum_sub_distrib
#check abs_sub_le
#check mul_le_of_le_one_right
#check Finset.card_image_le
#check Fintype.card_fun
#check pow_le_pow_of_le_one
#check pow_le_pow_right₀
#check Fintype.card_piFinset_const
#check Finpartition.ofSetoid
#check Finpartition.mem_part_ofSetoid_iff_rel
#check Finpartition.sum_card_parts
#check Finpartition.equivSigmaParts
#check Finset.equivFinOfCardEq
#check Fintype.card_equiv
#check Fintype.card_sigma
#check Fintype.card_pi
#check Fintype.sum_sigma
#check Fintype.sum_equiv
#check Fintype.prod_equiv
#check Finset.sum_subtype
#check Finset.prod_sdiff
#check Finset.card_powersetCard
#check Equiv.sigmaCongr
#check Equiv.embeddingCongr
#check Fintype.prod_sum
#check Fintype.sum_prod_type
#check Fintype.card_embedding_eq
#check Finset.sum_pow_eq_sum_piAntidiag

-- T01–T06 and E03. Positive sample and integer/real endpoints.
#check Nat.primesLE_card_eq_primeCounting
#check Nat.prod_primeFactors_dvd
#check Real.log_rpow
#check Finset.sum_mul_sq_le_sq_mul_sq
#check add_pow
#check tendsto_rpow_atTop
#check tendsto_rpow_neg_atTop
#check Real.rpow_div_two_eq_sqrt
#check Nat.primesLE_eq_filter_Icc_one
#check Finset.prod_lt_prod_of_nonempty
#check abs_pow_sub_pow_le
#check add_pow_le
#check Asymptotics.IsLittleO.tendsto_div_nhds_zero
#check tendsto_nat_floor_atTop
example : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop

-- G01–G03 and E01–E02. Gaussian moments, Taylor, Lévy and continuity sets.
#check gaussianReal
#check memLp_id_gaussianReal
#check gaussianReal_map_neg
#check mgf_id_gaussianReal
#check integrableExpSet_id_gaussianReal
#check iteratedDeriv_mgf_zero
#check charFun_gaussianReal
#check PMF.uniformOfFinset
#check PMF.toMeasure_uniformOfFinset_apply
#check PMF.integral_eq_tsum
#check PMF.toMeasure_map
#check IntegrableOn.finset
#check iteratedDeriv_fun_mul
#check iteratedDeriv_fun_id_zero
#check iteratedDeriv_charFun
#check intervalIntegral.integral_comp_sub_left
#check IntegrableOn.continuousOn_Iic_primitive_Iic
#check taylor_integral_remainder
#check Complex.norm_exp_ofReal_mul_I
#check taylorWithinEval_charFun_zero
#check FloorSemiring.tendsto_pow_div_factorial_atTop
#check ProbabilityMeasure.tendsto_iff_tendsto_charFun
#check ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
#check nullSingletonClass_gaussianReal
#check cdf_eq_real
#check gaussianReal_apply_eq_integral

example {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (h : ∀ t : ℝ, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun ν t))) :
    Tendsto μ atTop (𝓝 ν) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun h

example (t : ℝ) : gaussianReal 0 1 (frontier (Set.Iic t)) = 0 := by
  let _ := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  simp

-- Sieve extension. Finite-product expansions, partitions, moment orders and reduced roots.
#check Finset.prod_add
#check Finset.prod_fiberwise_of_maps_to'
#check Finset.sum_fiberwise_of_maps_to
#check Fintype.card_embedding_eq
#check Nat.factorial_mul_descFactorial
#check Nat.descFactorial_le_pow
#check Nat.two_pow_mul_factorial_le_factorial_two_mul
#check Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
#check Nat.Coprime.primeFactors_mul
#check Nat.Coprime.disjoint_primeFactors
