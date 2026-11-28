import SquareIce.Analysis.ReversibleStoppedTransport
import SquareIce.Analysis.ReversibleGeometricTime

/-!
# Independent exact clients for geometric time and stopped-walk transport

These checks pin the common clock normalization, nonzero walk moments, the
actual drift identity's two corrections, and the scope of the canonical height
bound.  No full-plane logarithmic height law is introduced.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProduct ComplexConjugate
open ComplexConjugate InnerProductSpace RCLike

open SquareIce SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ReversibleHeight
open SquareIce.Analysis.ReversibleHeightResolvent
open SquareIce.Analysis.ReversibleGeometricTime
open SquareIce.Analysis.ReversibleGeometricLog

namespace SquareIce.Analysis.ReversibleStoppedTransportClient

noncomputable section

/-- The two accepted packages use literally the same geometric probabilities,
not merely two clocks with the same first moment. -/
theorem geometricTimeWeight_eq_geometricWeight (lambda : ℝ) (n : ℕ) :
    geometricTimeWeight lambda n =
      geometricWeight (reversibleGeometricRatio lambda) n := rfl

/-- Both formulations of the clock have exact total mass one. -/
theorem geometric_clock_normalization_client {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑' n, geometricTimeWeight lambda n) = 1 ∧
      (∑' n, geometricWeight (reversibleGeometricRatio lambda) n) = 1 := by
  constructor
  · exact tsum_geometricTimeWeight hlambda
  · exact tsum_geometricWeight (norm_reversibleGeometricRatio_lt_one hlambda)

/-- At mass one the weights at times zero, one, and two are exactly `1/3`,
`2/9`, and `4/27`. -/
theorem geometricTimeWeight_mass_one_client :
    geometricTimeWeight 1 0 = 1 / 3 ∧
      geometricTimeWeight 1 1 = 2 / 9 ∧
      geometricTimeWeight 1 2 = 4 / 27 := by
  norm_num [geometricTimeWeight, geometricRatio]

/-- The two-step simple walk has second moment two and fourth moment six. -/
theorem simpleWalk_two_step_moments_client :
    (∫ z, sqNorm z ∂(simpleWalkLaw 2).toMeasure) = 2 ∧
      (∫ z, sqNorm z ^ 2 ∂(simpleWalkLaw 2).toMeasure) = 6 := by
  have hsecond := simpleWalk_second_moment 2
  have hfourth := simpleWalk_fourth_moment 2
  norm_num at hsecond hfourth ⊢
  exact ⟨hsecond, hfourth⟩

/-- At mass two the stopped walk has second moment one and fourth moment five. -/
theorem stoppedWalk_mass_two_moments_client :
    (∫ z, sqNorm z ∂geometricStoppedWalkMeasure 2) = 1 ∧
      (∫ z, sqNorm z ^ 2 ∂geometricStoppedWalkMeasure 2) = 5 := by
  have hsecond := geometricStoppedWalkMeasure_second_moment
    (lambda := 2) (by norm_num)
  have hfourth := geometricStoppedWalkMeasure_fourth_moment
    (lambda := 2) (by norm_num)
  norm_num at hsecond hfourth ⊢
  exact ⟨hsecond, hfourth⟩

/-- The exact original-drift identity written with the log package's geometric
weights.  Only the weight notation changes: `V`, the physical source, both
translated corrections and their factor `1/4` are unchanged. -/
theorem sum_phi_hMinusEnergy_eq_logWeight_walkExpected_sub_corrections
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) :
    (∑ i : Axis, D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi i)) =
      (∑' n, geometricWeight (reversibleGeometricRatio lambda) n *
        ReversibleSimpleWalk.walkExpected (V D) n) -
      (1 / 4 : ℝ) *
        (D.dissipativeSkewPair.hMinusEnergy hlambda
            (b D 1 - D.translateL (-step 0) (b D 1)) +
         D.dissipativeSkewPair.hMinusEnergy hlambda
            (b D 0 - D.translateL (-step 1) (b D 0))) := by
  simpa only [geometricTimeWeight_eq_geometricWeight] using
    sum_phi_hMinusEnergy_eq_geometricTimeWeight_sub_corrections D hlambda

/-- The `V` appearing in the original drift identity is literally the canonical
full-plane height second moment used by the log transport theorem. -/
theorem actualHeight_eq_canonical_heightSecondMoment (D : StationaryModel) (z : Lattice) :
    V D z = heightSecondMoment D.π z 0 := rfl

/-- A precise interface obstruction: the general comparison
`l1Distance² ≤ sqNorm` is false already at `(1,1)`.  This does not refute any
height theorem; it shows why the support-bounded interchange is needed instead
of invoking a global `|V| ≤ sqNorm` premise from the Manhattan estimate alone. -/
theorem manhattan_euclidean_domination_gap_client :
    ¬ ((l1Distance (1, 1) 0 : ℝ) ^ 2 ≤ sqNorm (1, 1)) := by
  norm_num [l1Distance, sqNorm]

end

end SquareIce.Analysis.ReversibleStoppedTransportClient
