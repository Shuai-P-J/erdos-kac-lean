import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ErdosKac

/-- Number of distinct prime factors, the arithmetic function ω. -/
abbrev omega (n : ℕ) : ℕ := ArithmeticFunction.cardDistinctFactors n

def sample (N : ℕ) : Finset ℕ := Finset.Icc 1 N

/-- B01. The positive sample has exactly N elements. -/
@[simp] theorem card_sample (N : ℕ) : (sample N).card = N := by
  simp [sample, Nat.card_Icc]

noncomputable def logLog (x : ℝ) : ℝ := Real.log (Real.log x)

noncomputable def normalizedAt (x : ℝ) (n : ℕ) : ℝ :=
  (omega n - logLog x) / Real.sqrt (logLog x)

noncomputable abbrev normalized (N : ℕ) := normalizedAt (N : ℝ)

noncomputable def average (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ sample N, f n) / N

noncomputable def empiricalMoment (N k : ℕ) : ℝ :=
  average N fun n ↦ normalized N n ^ k

theorem empiricalMoment_zero {N : ℕ} (hN : N ≠ 0) : empiricalMoment N 0 = 1 := by
  simp [empiricalMoment, average, hN]

/-- B01. Note §2 uses the uniform probability average for positive sample size. -/
theorem average_one {N : ℕ} (hN : 0 < N) : average N (fun _ ↦ 1) = 1 := by
  simp [average, hN.ne']

theorem omega_eq_card_primeFactors (n : ℕ) : omega n = n.primeFactors.card := by
  rw [omega, ArithmeticFunction.cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- B03. Note §1, with the positive interval made explicit. -/
theorem count_multiples (N d : ℕ) : ((sample N).filter (d ∣ ·)).card = N / d := by
  convert Nat.card_multiples' N d using 2
  ext i
  simp [sample]
  omega

structure PrimeSet where
  primes : Finset ℕ
  isPrime : ∀ p ∈ primes, Nat.Prime p

noncomputable def primesUpTo (z : ℝ) : PrimeSet :=
  ⟨Nat.primesLE ⌊z⌋₊, fun _ hp ↦ Nat.prime_of_mem_primesLE hp⟩

noncomputable def gaussianMomentCoeff (k : ℕ) : ℝ :=
  if Even k then (k.factorial : ℝ) / (2 ^ (k / 2) * ((k / 2).factorial : ℝ)) else 0

end ErdosKac
