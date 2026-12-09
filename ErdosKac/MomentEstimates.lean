import ErdosKac.ArithmeticAverage
import ErdosKac.Pairing

namespace ErdosKac

/-- M01. The fixed-order contribution from pairing with a lower-order remainder. -/
def ModelEvenMoment : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    |modelMoment P (2 * m) - gaussianMomentCoeff (2 * m) * varianceSum P ^ m| ≤
      C * (1 + primeHarmonic P) ^ (m - 1)

/-- M02. An odd-order nonzero tuple has at most m distinct primes. -/
def ModelOddMoment : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    |modelMoment P (2 * m + 1)| ≤ C * (1 + primeHarmonic P) ^ m

/-- M03. Fixed even order in GS Proposition 2, with the A04 counting error. -/
def TruncatedEvenMoment : Prop :=
  ∀ m : ℕ, 0 < m → ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeSet) (N : ℕ), 0 < N →
    |average N (fun n ↦ truncated P n ^ (2 * m)) - gaussianMomentCoeff (2 * m) * varianceSum P ^ m|
      ≤ C * ((1 + primeHarmonic P) ^ (m - 1) + (P.primes.card : ℝ) ^ (2 * m) / N)

/-- M04. For odd order, there is no perfect-pairing term. -/
def TruncatedOddMoment : Prop :=
  ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (P : PrimeSet) (N : ℕ), 0 < N →
    |average N (fun n ↦ truncated P n ^ (2 * m + 1))|
      ≤ C * ((1 + primeHarmonic P) ^ m + (P.primes.card : ℝ) ^ (2 * m + 1) / N)

end ErdosKac
