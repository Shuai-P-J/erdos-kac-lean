import ErdosKac.Indicators
import Mathlib.Analysis.Asymptotics.Defs

namespace ErdosKac
open Filter

/-- P01. Uniform control of the higher Euler factors, Note §3. -/
def PrimeSquareSumBounded : Prop :=
  ∃ C : ℝ, ∀ z : ℝ, ∑ p ∈ (primesUpTo z).primes, b p ^ 2 ≤ C

/-- P02. Weak Mertens estimate at a real cutoff, Note §3 with the tail restored. -/
def MertensEstimate : Prop :=
  Asymptotics.IsBigO atTop (fun z ↦ primeHarmonic (primesUpTo z) - logLog z) (fun _ ↦ (1 : ℝ))

/-- P03. Replacement of the reciprocal sum by the sum of local variances. -/
def PrimeVarianceEstimate : Prop :=
  Asymptotics.IsBigO atTop (fun z ↦ varianceSum (primesUpTo z) - logLog z) (fun _ ↦ (1 : ℝ)) ∧
    Tendsto (fun z ↦ varianceSum (primesUpTo z)) atTop atTop

end ErdosKac
