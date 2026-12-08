import SquareIce.TorusLimit.EvenTorusEdgeColoring

set_option autoImplicit false
set_option warningAsError true

/-!
# Literal client for the raw east-edge cylinder

The client uses an actual finite unrestricted even-square law, checks one
charged off-diagonal atom with nonzero mass, and checks the complementary
properness obstruction on a diagonal atom.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence.EdgeColoring.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.RawConvergence.EdgeColoring

noncomputable section

/-- At every actual finite stage, the ordered colours `(0,1)` on the east edge
have exactly the predicted positive mass. -/
theorem evenTorus_pair_01 (k : ℕ) :
    measureMass (boxEastPairLaw (evenTorusProbability k)) (0, 1) = 1 / 6 := by
  apply measureMass_boxEastPairLaw_evenTorus
  decide +kernel

/-- That charged finite-cylinder atom is genuinely nonzero. -/
theorem evenTorus_pair_01_pos (k : ℕ) :
    0 < measureMass (boxEastPairLaw (evenTorusProbability k)) (0, 1) := by
  rw [evenTorus_pair_01]
  norm_num

/-- The diagonal pair cannot occur on the same actual model cylinder. -/
theorem evenTorus_pair_00 (k : ℕ) :
    measureMass (boxEastPairLaw (evenTorusProbability k)) (0, 0) = 0 :=
  measureMass_boxEastPairLaw_diagonal (evenTorusProbability k) 0

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence.EdgeColoring.Client
