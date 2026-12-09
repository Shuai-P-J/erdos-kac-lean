import ErdosKac.LocalMoments
import Mathlib.Order.Partition.Finpartition

namespace ErdosKac

/-- C01. Fibers of the prime labels partition the positions. -/
noncomputable def fiberPartition {P k} (u : PrimeTuple P k) :
    Finpartition (Finset.univ : Finset (Fin k)) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker u)

/-- C03. Unordered pair partitions on the labelled set of 2m positions, GS (10). -/
def PairPartitions (m : ℕ) := {π : Finpartition (Finset.univ : Finset (Fin (2 * m))) //
  ∀ s ∈ π.parts, s.card = 2}

def PairingCount : Prop :=
  ∀ m : ℕ, Nat.card (PairPartitions m) * 2 ^ m * m.factorial = (2 * m).factorial

noncomputable def injectiveWeight (P : PrimeSet) (m : ℕ) : ℝ :=
  ∑ q : Fin m ↪ ↥P.primes, ∏ i, varianceWeight (q i)

/-- C01. Each block corresponds to one distinct label. -/
def FiberPartitionCount : Prop :=
  ∀ (P : PrimeSet) (k : ℕ) (u : PrimeTuple P k), (fiberPartition u).parts.card = (support u).card

/-- C02. Non-singleton blocks fit at most k/2 distinct labels. -/
def NoSingletonSupport : Prop :=
  ∀ (P : PrimeSet) (k : ℕ) (u : PrimeTuple P k),
    (∀ s ∈ (fiberPartition u).parts, 2 ≤ s.card) →
    2 * (fiberPartition u).parts.card ≤ k ∧
      (2 * (fiberPartition u).parts.card = k ↔ ∀ s ∈ (fiberPartition u).parts, s.card = 2)

/-- C04. The tuples with only pairs contribute the labelled pairing sum, GS (10). -/
def PairedWeightedSum : Prop := by
  classical
  exact ∀ (P : PrimeSet) (m : ℕ),
    (∑ u : PrimeTuple P (2 * m), if ∀ p ∈ support u, multiplicity u p = 2 then tupleMean u else 0) =
      gaussianMomentCoeff (2 * m) * injectiveWeight P m

/-- C05. A union bound over pairs of colliding positions. -/
def CollisionBound : Prop :=
  ∀ (P : PrimeSet) (m : ℕ), 2 ≤ m →
    let D := varianceSum P ^ m - injectiveWeight P m
    0 ≤ D ∧ D ≤ (m.choose 2 : ℝ) * (∑ p ∈ P.primes, varianceWeight p ^ 2) * varianceSum P ^ (m - 2)

/-- C06. The non-pairing part with no singleton labels, GS (11) at fixed order. -/
def NonpairContribution : Prop := by
  classical
  exact ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ P : PrimeSet,
    (∑ u : PrimeTuple P k,
      if (∀ p ∈ support u, 2 ≤ multiplicity u p) ∧ (∃ p ∈ support u, 2 < multiplicity u p)
      then |tupleMean u| else 0) ≤ C * (1 + primeHarmonic P) ^ ((k - 1) / 2)

end ErdosKac
