import ErdosKac.GaussianMoments
import Mathlib.Probability.Distributions.Uniform

namespace ErdosKac
open Filter Topology MeasureTheory ProbabilityTheory

/-- G02. The empty index is given an arbitrary probability law, irrelevant at infinity. -/
noncomputable def empiricalLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  if h : 0 < N then
    let hs : (sample N).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, h⟩⟩
    let p := (PMF.uniformOfFinset (sample N) hs).map (normalized N)
    ⟨p.toMeasure, inferInstance⟩
  else ⟨Measure.dirac 0, inferInstance⟩

def EmpiricalMomentIdentity : Prop :=
  ∀ N k : ℕ, 0 < N → (∫ x : ℝ, x ^ k ∂(empiricalLaw N : Measure ℝ)) = empiricalMoment N k

/-- G03. The method of moments with the standard Gaussian as its unique target. -/
def GaussianMomentCriterion : Prop :=
  ∀ μ : ℕ → ProbabilityMeasure ℝ,
    (∀ N k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ N : Measure ℝ)) →
    (∀ k : ℕ, Tendsto (fun N ↦ ∫ x : ℝ, x ^ k ∂(μ N : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(gaussianReal 0 1)))) →
    Tendsto μ atTop (𝓝 standardNormal)

end ErdosKac
