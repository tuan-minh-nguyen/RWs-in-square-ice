import SquareIce.Analysis.ResponseDefectSkewDecomposition
import SquareIce.Analysis.ActualDualSkewEnergy

/-!
# Physical-source control of the full/reversible minimizer gap

The exact decomposition `s = g + t` is combined with the centred ice-rule
estimate at the minimizer gap.  The resulting inequality retains both the
symmetric-part cancellation and the mass term; it is a fixed-mass statement,
not a small-mass asymptotic or a three-halves estimate.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

/-- For the genuine physical source `driftXi`, the mass-weighted skew energy
of the full-minus-reversible minimizer gap is controlled by four times the
response-minimizer defect.  The stronger left side also retains the literal
symmetric part and four times the mass norm of that same gap.  The proof uses
the centred local ice rule, not generic spectral positivity. -/
theorem physical_source_skew_gap_control
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) :
    lambda * D.dissipativeSkewPair.hMinusEnergy hlambda
        (D.dissipativeSkewPair.A
          ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
            (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi))) +
      ‖D.symmetricPart
        ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
          (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi))‖ ^ 2 +
      4 * lambda * ‖(D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
        (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi)‖ ^ 2 ≤
    4 * D.dissipativeSkewPair.responseMinimizerDefect hlambda (D.driftXi xi) := by
  let P := D.dissipativeSkewPair
  let d : D.H := (P.minusEquiv hlambda).symm (D.driftXi xi) -
    (P.hEquiv hlambda).symm (D.driftXi xi)
  have hcoarse := P.hMinusEnergy_le_inv_mass_norm_sq hlambda (P.A d)
  have hice := norm_sq_skewPart_le_four_dirichletEnergy_sub_symmetricPart D d
  change ‖P.A d‖ ^ 2 ≤ 4 * D.dirichletEnergy d - ‖D.symmetricPart d‖ ^ 2 at hice
  have hmass : lambda * P.hMinusEnergy hlambda (P.A d) ≤ ‖P.A d‖ ^ 2 := by
    calc
      lambda * P.hMinusEnergy hlambda (P.A d) ≤
          lambda * (lambda⁻¹ * ‖P.A d‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcoarse hlambda.le
      _ = ‖P.A d‖ ^ 2 := by field_simp [hlambda.ne']
  have henergy : P.responseMinimizerDefect hlambda (D.driftXi xi) =
      lambda * ‖d‖ ^ 2 + D.dirichletEnergy d := by
    change P.hEnergy lambda d = lambda * ‖d‖ ^ 2 + D.dirichletEnergy d
    exact D.dissipativeSkewPair_hEnergy lambda d
  change lambda * P.hMinusEnergy hlambda (P.A d) + ‖D.symmetricPart d‖ ^ 2 +
    4 * lambda * ‖d‖ ^ 2 ≤ 4 * P.responseMinimizerDefect hlambda (D.driftXi xi)
  rw [henergy]
  nlinarith

/-- The exact physical response lies between two source/skew expressions.
The upper side includes the mass-weighted dual-skew energy and the same
nonnegative symmetric/mass gap correction as
`physical_source_skew_gap_control`.  This is the manuscript response at
augmented mass `2 * lambda`, through its established `driftXi` dictionary. -/
theorem physical_source_response_gap_sandwich
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) :
    2 * (D.dissipativeSkewPair.hMinusEnergy hlambda (D.driftXi xi) -
        D.dissipativeSkewPair.dualSkewEnergy hlambda (D.driftXi xi)) ≤
      D.fullMassiveResponse hlambda xi ∧
    D.fullMassiveResponse hlambda xi +
        (2 * lambda / (lambda + 4)) *
          D.dissipativeSkewPair.dualSkewEnergy hlambda (D.driftXi xi) +
        (2 / (lambda + 4)) *
          (‖D.symmetricPart
            ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
              (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi))‖ ^ 2 +
            4 * lambda *
              ‖(D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
                (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi)‖ ^ 2) ≤
      2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.driftXi xi) := by
  let P := D.dissipativeSkewPair
  let d : D.H := (P.minusEquiv hlambda).symm (D.driftXi xi) -
    (P.hEquiv hlambda).symm (D.driftXi xi)
  let a : ℝ := P.hMinusEnergy hlambda (D.driftXi xi)
  let s : ℝ := P.dualSkewEnergy hlambda (D.driftXi xi)
  let g : ℝ := P.responseMinimizerDefect hlambda (D.driftXi xi)
  let t : ℝ := P.hMinusEnergy hlambda (P.A d)
  let q : ℝ := ‖D.symmetricPart d‖ ^ 2 + 4 * lambda * ‖d‖ ^ 2
  have hgap := physical_source_skew_gap_control D hlambda xi
  have hgap' : lambda * t + q ≤ 4 * g := by
    dsimp only [t, q, g]
    nlinarith [hgap]
  have hsplit : s = g + t := P.dualSkewEnergy_eq_responseMinimizerDefect_add_gapSkewEnergy
    hlambda (D.driftXi xi)
  have hgs : g ≤ s := P.responseMinimizerDefect_le_dualSkewEnergy hlambda (D.driftXi xi)
  have hcompare : lambda * s + q ≤ (lambda + 4) * g := by
    rw [hsplit]
    nlinarith [hgap']
  have hden : 0 < lambda + 4 := by linarith
  have hweighted : (2 * lambda / (lambda + 4)) * s + (2 / (lambda + 4)) * q ≤
      2 * g := by
    have hleft : 0 ≤ 2 / (lambda + 4) := by positivity
    have hraw := mul_le_mul_of_nonneg_left hcompare hleft
    have hid : (2 / (lambda + 4)) * (lambda * s + q) =
        (2 * lambda / (lambda + 4)) * s + (2 / (lambda + 4)) * q := by
      field_simp [hden.ne']
    have hright : (2 / (lambda + 4)) * ((lambda + 4) * g) = 2 * g := by
      field_simp [hden.ne']
    rw [hid, hright] at hraw
    exact hraw
  rw [D.fullMassiveResponse_eq_massiveResponse_driftXi hlambda]
  have hresponse := D.two_hMinusEnergy_sub_massiveResponse_eq_two_responseMinimizerDefect
    hlambda (D.driftXi xi)
  change 2 * a - D.massiveResponse hlambda (D.driftXi xi) = 2 * g at hresponse
  change 2 * (a - s) ≤ D.massiveResponse hlambda (D.driftXi xi) ∧
    D.massiveResponse hlambda (D.driftXi xi) +
      (2 * lambda / (lambda + 4)) * s + (2 / (lambda + 4)) * q ≤ 2 * a
  constructor <;> linarith

end SquareIce.InfiniteVolume.StationaryModel
