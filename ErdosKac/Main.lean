import ErdosKac.MethodOfMoments
import ErdosKac.Truncation

namespace ErdosKac
open Filter Topology MeasureTheory ProbabilityTheory

noncomputable def normalCDF (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Iic t)

noncomputable def countBelow (N : ℕ) (x t : ℝ) : ℕ := by
  classical
  exact ((sample N).filter fun n ↦ normalizedAt x n ≤ t).card

/-- E01. Weak convergence of the positive-integer empirical laws. Open goal. -/
def ErdosKacWeak : Prop := Tendsto empiricalLaw atTop (𝓝 standardNormal)

/-- E02. Integer endpoint, positive integers up to N, normalized by N. Open goal. -/
def ErdosKacNatCDF : Prop :=
  ∀ t : ℝ, Tendsto (fun N : ℕ ↦ (countBelow N N t : ℝ) / N) atTop (𝓝 (normalCDF t))

/-- E03. Note §1 with the proportion restored. Only the sample endpoint is floored. Open goal. -/
def ErdosKacRealCDF : Prop :=
  ∀ t : ℝ, Tendsto (fun x : ℝ ↦ (countBelow ⌊x⌋₊ x t : ℝ) / x) atTop (𝓝 (normalCDF t))

end ErdosKac
