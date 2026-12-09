/-
Copyright 2026 Runming He
Released under Apache 2.0 license as described in LICENSES/Apache-2.0-Runming-He.txt.

Adapted from ErdosKac/Proof.lean at 60a2004452b6610ea69302b31bf66bd8365ff60e.
This file isolates the Mertens estimates, reuses Mathlib's Chebyshev bound,
and adapts the proof to the project's pinned Lean and Mathlib.
-/
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace ErdosKac.Mertens

open Real Filter Topology

private theorem ms_log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      Real.log (p : ℝ) * ((n.factorial.factorization p : ℕ) : ℝ) := by
  have hm : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hsub : n.factorial.factorization.support ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp.1).mp hp.2.1), hp.1⟩
  have h1 := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)] at h1
  have h2 : (n.factorial : ℝ) = ((∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      p ^ (n.factorial.factorization p) : ℕ) : ℝ) := by
    rw [h1]
  rw [h2, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
    ring
  · intro p hp
    have := (Finset.mem_filter.1 hp).2.pos
    exact_mod_cast (pow_pos this _).ne'

private theorem ms_legendre_bounds (n p : ℕ) (hp : p.Prime) :
    (n : ℝ) / p - 1 ≤ ((n.factorial.factorization p : ℕ) : ℝ) ∧
    ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (0:ℝ) < (p:ℝ) - 1 := by linarith
  refine ⟨?_, ?_⟩
  · have hv1 : n / p ≤ n.factorial.factorization p := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.factorization_factorial hp (b := n + 1)
          (Nat.lt_succ_of_lt (Nat.log_lt_self p hn.ne'))]
        have h1 : (1:ℕ) ∈ Finset.Ico 1 (n + 1) := Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
        have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun i _ => Nat.zero_le _) h1
        simpa only [pow_one] using this
    have hv1' : ((n / p : ℕ) : ℝ) ≤ ((n.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast hv1
    have h2 : n < n / p * p + p := Nat.lt_div_mul_add hp.pos
    have h2' : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast h2
    have h3 : (n : ℝ) / p < ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hp0]
      linarith [show (((n / p : ℕ) : ℝ) + 1) * p = ((n / p : ℕ) : ℝ) * p + p by ring]
    linarith
  · have hu := Nat.factorization_factorial_le_div_pred hp n
    have hv : ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast hu
    have hc : ((n / (p - 1) : ℕ) : ℝ) ≤ (n : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [hsub] at hc
    have hpp : (0:ℝ) < (p:ℝ) * ((p:ℝ) - 1) := mul_pos hp0 hp1
    have heq : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      rw [eq_comm, div_add_div _ _ hp0.ne' hpp.ne',
        div_eq_div_iff (mul_pos hp0 hpp).ne' hp1.ne']
      ring
    linarith

private theorem ms_log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log n := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  constructor
  · have h := Real.pow_div_factorial_le_exp (n:ℝ) hnpos.le n
    rw [div_le_iff₀ hf] at h
    have h2 := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at h2
    linarith
  · have h : ((n.factorial : ℕ) : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    have h2 := Real.log_le_log hf h
    rw [Real.log_pow] at h2
    exact h2

private theorem ms_tail_const : ∃ D : ℝ, ∀ n : ℕ,
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ D := by
  have hs : Summable (fun m : ℕ => 4 * (m:ℝ) ^ (-(3/2:ℝ))) :=
    (Real.summable_nat_rpow.2 (by norm_num)).mul_left 4
  refine ⟨∑' m : ℕ, 4 * (m:ℝ) ^ (-(3/2:ℝ)), fun n => ?_⟩
  refine le_trans (Finset.sum_le_sum (fun p hp => ?_))
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun m _ _ => by positivity)).trans (hs.sum_le_tsum _ (fun m _ => by positivity)))
  have hpp := (Finset.mem_filter.1 hp).2
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hpos : (0:ℝ) < p := by linarith
  have hlog : Real.log p ≤ (p:ℝ) ^ (1/2:ℝ) / (1/2) := Real.log_le_rpow_div hpos.le (by norm_num)
  have hsq : (p:ℝ) ^ (1/2:ℝ) * (p:ℝ) ^ (1/2:ℝ) = p := by
    rw [← Real.rpow_add hpos]; norm_num
  have hr : (p:ℝ) ^ (-(3/2:ℝ)) * (p:ℝ) ^ (1/2:ℝ) * p = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add_one hpos.ne']; norm_num
  set s := (p:ℝ) ^ (1/2:ℝ) with hsdef
  set q := (p:ℝ) ^ (-(3/2:ℝ)) with hqdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hpos _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hpos _
  have e1 : q * p * p = s := by
    apply mul_right_cancel₀ hs0.ne'
    nlinarith [hr, hsq]
  have e2 : 2 * (q * p) ≤ s := by nlinarith [mul_pos hq0 hpos]
  rw [div_le_iff₀ (by nlinarith)]
  have e3 : 4 * q * (p * (p - 1)) = 4 * (q * p * p) - 4 * (q * p) := by ring
  rw [e3]
  linarith

private theorem ms_mertens_first_nat : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |(∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / p) - Real.log n| ≤ C := by
  obtain ⟨D, hD⟩ := ms_tail_const
  refine ⟨Real.log 4 + 1 + |D|, fun n hn => ?_⟩
  have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlf := ms_log_factorial_eq n
  have hb := ms_log_factorial_bounds n (by omega)
  have hθ : (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      Real.log 4 * n := by
    change (∑ p ∈ n.primesLE, Real.log (p : ℝ)) ≤ Real.log 4 * n
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  have hT := hD n
  have hlow : (n:ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / p)
      - ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ)
      ≤ Real.log (n.factorial : ℝ) := by
    rw [hlf, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have h1 := (ms_legendre_bounds n p hpp).1
    have hlp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    calc (n:ℝ) * (Real.log p / p) - Real.log p = Real.log p * ((n:ℝ) / p - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hlp
  have hup : Real.log (n.factorial : ℝ) ≤
      (n:ℝ) * (∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / p) +
      (n:ℝ) * ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    rw [hlf, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Finset.mem_filter.1 hp).2
    have h2 := (ms_legendre_bounds n p hpp).2
    have hlp : 0 ≤ Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    calc Real.log (p:ℝ) * ((n.factorial.factorization p : ℕ) : ℝ)
        ≤ Real.log p * ((n : ℝ) / p + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul_of_nonneg_left h2 hlp
      _ = _ := by ring
  set A := ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, Real.log (p : ℝ) / p with hA
  set T := ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime,
        Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) with hTdef
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hU : A - Real.log n - Real.log 4 ≤ 0 := by
    by_contra h
    push Not at h
    have := mul_pos hnpos h
    have e : (n:ℝ) * (A - Real.log n - Real.log 4) = n * A - n * Real.log n - Real.log 4 * n := by
      ring
    linarith [hb.1, hb.2]
  have hL : 0 ≤ A + T - Real.log n + 1 := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hnpos h
    have e : (n:ℝ) * (A + T - Real.log n + 1) = n * A + n * T - n * Real.log n + n := by ring
    linarith [hb.1, hb.2]
  rw [abs_le]
  constructor <;> linarith [le_abs_self D, abs_nonneg D]

private theorem ms_abel_identity (f : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Icc 2 n, f m =
      (∑ k ∈ Finset.Icc 2 n, f k * Real.log k) / Real.log n +
      ∑ m ∈ Finset.Ico 2 n, (∑ k ∈ Finset.Icc 2 m, f k * Real.log k) *
        (1 / Real.log m - 1 / Real.log (m + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
      add_zero, Nat.cast_ofNat]
    field_simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1),
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1),
      Finset.sum_Ico_succ_top hn, ih]
    generalize hT : (∑ m ∈ Finset.Ico 2 n, (∑ k ∈ Finset.Icc 2 m, f k * Real.log k) *
        (1 / Real.log m - 1 / Real.log (m + 1))) = T
    generalize hS : (∑ k ∈ Finset.Icc 2 n, f k * Real.log k) = S
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hn1 : Real.log ((n:ℝ) + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
    push_cast
    field_simp
    ring

private theorem ms_loglog_step (m : ℕ) (hm : 2 ≤ m) :
    0 ≤ (Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m)) -
        (1 - Real.log m / Real.log ((m : ℝ) + 1)) ∧
    (Real.log (Real.log ((m : ℝ) + 1)) - Real.log (Real.log m)) -
        (1 - Real.log m / Real.log ((m : ℝ) + 1)) ≤
      1 / (Real.log 2) ^ 2 * (1 / ((m : ℝ) - 1) - 1 / m) := by
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0:ℝ) < m := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha2 : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) hm2
  have hab : Real.log m < Real.log ((m:ℝ) + 1) := Real.log_lt_log hmpos (by linarith)
  have hd : Real.log ((m:ℝ) + 1) - Real.log m ≤ 1 / (m:ℝ) := by
    have h1 : Real.log ((m:ℝ) + 1) - Real.log m = Real.log (((m:ℝ) + 1) / m) := by
      rw [Real.log_div (by linarith) hmpos.ne']
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ) + 1) / m by positivity)
    have h3 : ((m:ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  set a := Real.log (m:ℝ) with ha_def
  set b := Real.log ((m:ℝ) + 1) with hb_def
  have ha : 0 < a := lt_of_lt_of_le hl2 ha2
  have hb : 0 < b := by linarith
  have hdiv : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hu : 0 < b / a := div_pos hb ha
  have hinv : (b / a)⁻¹ = a / b := inv_div b a
  have hd0 : 0 ≤ b - a := by linarith
  rw [hdiv]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hu
    rw [hinv] at this
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hu
    have h2 : b / a - 1 - (1 - a / b) = (b - a) ^ 2 / (a * b) := by
      rw [div_sub_one ha.ne', one_sub_div hb.ne', div_sub_div _ _ ha.ne' hb.ne']
      ring
    have h3 : (b - a) ^ 2 / (a * b) ≤ (1 / (m:ℝ)) ^ 2 / (Real.log 2) ^ 2 := by
      apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hd0 hd 2) (by positivity)
      nlinarith
    have hm1 : (0:ℝ) < (m:ℝ) - 1 := by linarith
    have h4 : (1 / (m:ℝ)) ^ 2 ≤ 1 / ((m:ℝ) - 1) - 1 / m := by
      rw [div_sub_div _ _ hm1.ne' hmpos.ne', div_pow, div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    have h5 : (1 / (m:ℝ)) ^ 2 / (Real.log 2) ^ 2 = 1 / (Real.log 2) ^ 2 * (1 / (m:ℝ)) ^ 2 := by
      ring
    have h6 : 1 / (Real.log 2) ^ 2 * (1 / (m:ℝ)) ^ 2 ≤
        1 / (Real.log 2) ^ 2 * (1 / ((m:ℝ) - 1) - 1 / m) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith

private theorem ms_prime_sum_Icc (g : ℕ → ℝ) (n : ℕ) :
    ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, g p =
      ∑ m ∈ Finset.Icc 2 n, (if m.Prime then g m else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h2.two_le, by omega⟩, h2⟩
  · rintro ⟨⟨_, h2⟩, h3⟩
    exact ⟨by omega, h3⟩

private theorem ms_weight_telescope (n : ℕ) (hn : 2 ≤ n) :
    ∑ m ∈ Finset.Ico 2 n, (1 / Real.log m - 1 / Real.log ((m : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ n), ih]
    push_cast
    ring

private theorem ms_loglog_telescope (n : ℕ) (hn : 2 ≤ n) :
    |1 + ∑ m ∈ Finset.Ico 2 n, (1 - Real.log m / Real.log ((m : ℝ) + 1)) - Real.log (Real.log n)| ≤
      1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2 := by
  have key : ∀ k : ℕ, 2 ≤ k →
      0 ≤ (Real.log (Real.log k) - Real.log (Real.log 2)) -
        ∑ m ∈ Finset.Ico 2 k, (1 - Real.log m / Real.log ((m : ℝ) + 1)) ∧
      (Real.log (Real.log k) - Real.log (Real.log 2)) -
        ∑ m ∈ Finset.Ico 2 k, (1 - Real.log m / Real.log ((m : ℝ) + 1)) ≤
        1 / (Real.log 2) ^ 2 * (1 - 1 / ((k : ℝ) - 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk]
      have hs := ms_loglog_step k hk
      have hk1 : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
      rw [hk1]
      push_cast
      have e : 1 / (Real.log 2) ^ 2 * (1 - 1 / (k : ℝ)) =
          1 / (Real.log 2) ^ 2 * (1 - 1 / ((k : ℝ) - 1)) +
          1 / (Real.log 2) ^ 2 * (1 / ((k : ℝ) - 1) - 1 / k) := by ring
      rw [e]
      constructor <;> linarith [ih.1, ih.2, hs.1, hs.2]
  obtain ⟨h1, h2⟩ := key n hn
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h3 : 0 ≤ 1 / (Real.log 2) ^ 2 * (1 / ((n:ℝ) - 1)) :=
    mul_nonneg (by positivity) (div_nonneg zero_le_one (by linarith))
  have e : 1 / (Real.log 2) ^ 2 * (1 - 1 / ((n:ℝ) - 1)) =
      1 / (Real.log 2) ^ 2 - 1 / (Real.log 2) ^ 2 * (1 / ((n:ℝ) - 1)) := by ring
  have h4 : 0 ≤ 1 / (Real.log 2) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log (Real.log 2)),
    neg_abs_le (Real.log (Real.log 2))]

private theorem ms_reciprocal_nat : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    |(∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 / (p : ℝ))) - Real.log (Real.log n)| ≤ C := by
  obtain ⟨C0, hC0⟩ := ms_mertens_first_nat
  refine ⟨1 + |Real.log (Real.log 2)| + 1 / (Real.log 2) ^ 2 + |C0| / Real.log 2 +
    |C0| / Real.log 2, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => if m.Prime then 1 / (m:ℝ) else 0 := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogpos : ∀ m : ℕ, 2 ≤ m → Real.log 2 ≤ Real.log m := fun m hm =>
    Real.log_le_log (by norm_num) (by exact_mod_cast hm)
  have hlogn : 0 < Real.log n := lt_of_lt_of_le hl2 (hlogpos n hn)
  have h1 : ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 / (p : ℝ)) =
      ∑ m ∈ Finset.Icc 2 n, f m := by
    rw [ms_prime_sum_Icc, hf]
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℝ, ∀ m, ∑ k ∈ Finset.Icc 2 m, f k * Real.log k = A m :=
    ⟨_, fun m => rfl⟩
  have hR : ∀ m, 2 ≤ m → |A m - Real.log m| ≤ C0 := by
    intro m hm
    rw [← hAdef m]
    have : ∑ k ∈ Finset.Icc 2 m, f k * Real.log k =
        ∑ p ∈ (Finset.range (m + 1)).filter Nat.Prime, Real.log (p : ℝ) / p := by
      rw [ms_prime_sum_Icc (fun p => Real.log (p:ℝ) / p) m]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hf]
      dsimp only
      split_ifs <;> ring
    rw [this]
    exact hC0 m hm
  have hsplit : ∀ m ∈ Finset.Ico 2 n, A m * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1)) =
      (1 - Real.log m / Real.log ((m:ℝ) + 1)) +
        (A m - Real.log m) * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1)) := by
    intro m hm
    have hm2 := (Finset.mem_Ico.1 hm).1
    have ha : Real.log m ≠ 0 := (lt_of_lt_of_le hl2 (hlogpos m hm2)).ne'
    have key : Real.log m * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1)) =
        1 - Real.log m / Real.log ((m:ℝ) + 1) := by
      rw [mul_sub, mul_one_div_cancel ha, mul_one_div]
    linear_combination key
  have hw0 : ∀ m ∈ Finset.Ico 2 n, 0 ≤ 1 / Real.log m - 1 / Real.log ((m:ℝ) + 1) := by
    intro m hm
    have hm2 := (Finset.mem_Ico.1 hm).1
    have ha := lt_of_lt_of_le hl2 (hlogpos m hm2)
    have hm2' : (2:ℝ) ≤ m := by exact_mod_cast hm2
    have hb : Real.log m ≤ Real.log ((m:ℝ) + 1) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le ha hb
  rw [h1, ms_abel_identity f n hn]
  simp only [hAdef]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hAn : A n / Real.log n = 1 + (A n - Real.log n) / Real.log n := by
    rw [sub_div, div_self hlogn.ne']
    ring
  rw [hAn]
  have hE1 : |(A n - Real.log n) / Real.log n| ≤ |C0| / Real.log 2 := by
    rw [abs_div, abs_of_pos hlogn]
    exact div_le_div₀ (abs_nonneg _) ((hR n hn).trans (le_abs_self _)) hl2 (hlogpos n hn)
  have hE2 : |∑ m ∈ Finset.Ico 2 n,
      (A m - Real.log m) * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1))| ≤ |C0| / Real.log 2 := by
    calc _ ≤ ∑ m ∈ Finset.Ico 2 n,
          |(A m - Real.log m) * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Ico 2 n, |C0| * (1 / Real.log m - 1 / Real.log ((m:ℝ) + 1)) :=
          Finset.sum_le_sum fun m hm => by
            rw [abs_mul, abs_of_nonneg (hw0 m hm)]
            exact mul_le_mul_of_nonneg_right
              ((hR m (Finset.mem_Ico.1 hm).1).trans (le_abs_self _)) (hw0 m hm)
      _ = |C0| * (1 / Real.log 2 - 1 / Real.log n) := by
          rw [← Finset.mul_sum, ms_weight_telescope n hn]
      _ ≤ |C0| / Real.log 2 := by
          rw [mul_sub, mul_one_div, mul_one_div]
          have := div_nonneg (abs_nonneg C0) hlogn.le
          linarith
  have hT := ms_loglog_telescope n hn
  rw [abs_le] at hE1 hE2 hT ⊢
  constructor <;> linarith [hE1.1, hE1.2, hE2.1, hE2.2, hT.1, hT.2]

private theorem ms_loglog_floor (x : ℝ) (hx : 2 ≤ x) :
    |Real.log (Real.log x) - Real.log (Real.log (⌊x⌋₊ : ℝ))| ≤ Real.log 2 := by
  have hn2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn : (2:ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hn2
  have hnx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx2 : x < 2 * (⌊x⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have hln : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by linarith)
  have hle : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
  have hlx : Real.log x ≤ 2 * Real.log (⌊x⌋₊ : ℝ) := by
    have h := Real.log_le_log (by linarith) hx2.le
    rw [Real.log_mul (by norm_num) (by linarith)] at h
    have hl2 : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_le_log (by norm_num) hn
    linarith
  have h1 : Real.log (Real.log (⌊x⌋₊ : ℝ)) ≤ Real.log (Real.log x) := Real.log_le_log hln hle
  have h2 : Real.log (Real.log x) ≤ Real.log 2 + Real.log (Real.log (⌊x⌋₊ : ℝ)) := by
    have h := Real.log_le_log (by linarith) hlx
    rw [Real.log_mul (by norm_num) hln.ne'] at h
    exact h
  rw [abs_le]
  constructor <;> linarith

/-- The prime reciprocal partial sums differ from `log (log x)` by a bounded amount. -/
theorem mertens_second : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 / (p : ℝ))) - Real.log (Real.log x)| ≤ C := by
  obtain ⟨C, hC⟩ := ms_reciprocal_nat
  refine ⟨C + Real.log 2, fun x hx => ?_⟩
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h1 := hC ⌊x⌋₊ hn
  have h2 := ms_loglog_floor x hx
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ErdosKac.Mertens
