import ErdosKac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real

namespace ErdosKac
open MeasureTheory ProbabilityTheory

noncomputable def standardNormal : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

/-- G01. Absolute moments exist and the signed moments have the pairing coefficients. -/
def GaussianMomentFormula : Prop :=
  ∀ k : ℕ, Integrable (fun x : ℝ ↦ |x| ^ k) (gaussianReal 0 1) ∧
    (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)) = gaussianMomentCoeff k

end ErdosKac
