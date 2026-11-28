import SquareIce.Analysis.ReversibleResponseDefect
import SquareIce.Analysis.CellEnergyResidual
import SquareIce.InfiniteVolume.PhaseStreamDictionary

/-!
# Exact skew decomposition of the full/reversible minimizer defect

Let `x` be the full resolvent minimizer and `y` the reversible one for the
same source and positive mass.  If `d = x - y`, then `H d = A x`.  Expanding
the dual skew energy at `y = x - d` gives the exact identity

`dualSkewEnergy V = responseMinimizerDefect V + hMinusEnergy (A d)`.

The mixed term vanishes: it is `re ⟪H d, H⁻¹(A d)⟫ = re ⟪d, A d⟫ = 0`.
Thus the defect is dominated by the dual skew energy.  This is an exact
operator identity, not a norm-transport estimate or a small-mass assertion.
-/

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct BigOperators

noncomputable section

namespace SquareIce.Analysis.DissipativeSkewPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- The dual skew energy at the reversible minimizer splits into the exact
full-minus-reversible minimizer defect and the dual energy of the skew field
at the minimizer gap.  All three terms use the same source and mass. -/
theorem dualSkewEnergy_eq_responseMinimizerDefect_add_gapSkewEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.dualSkewEnergy hlambda V = P.responseMinimizerDefect hlambda V +
      P.hMinusEnergy hlambda
        (P.A ((P.minusEquiv hlambda).symm V - (P.hEquiv hlambda).symm V)) := by
  let x : E := (P.minusEquiv hlambda).symm V
  let y : E := (P.hEquiv hlambda).symm V
  let d : E := x - y
  have hd : P.H lambda d = P.A x := P.H_full_sub_reversibleMinimizer hlambda V
  have hcross : re ⟪P.A x, (P.hEquiv hlambda).symm (P.A d)⟫_ℂ = 0 := by
    rw [← hd, P.re_inner_H_symm, P.H_apply_inverse, inner_re_symm]
    exact P.re_inner_A_self d
  have hgap : P.responseMinimizerDefect hlambda V =
      P.hMinusEnergy hlambda (P.A x) := by
    exact P.responseMinimizerDefect_eq_hMinusEnergy_skew hlambda V
  have hy : y = x - d := by
    dsimp [d]
    abel
  change P.hMinusEnergy hlambda (P.A y) =
    P.responseMinimizerDefect hlambda V + P.hMinusEnergy hlambda (P.A d)
  rw [hgap, hy, map_sub, P.hMinusEnergy_sub hlambda, hcross]
  ring

/-- The exact decomposition makes the nonreversible minimizer defect a
nonnegative lower slice of the dual skew energy at the reversible minimizer. -/
theorem responseMinimizerDefect_le_dualSkewEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.responseMinimizerDefect hlambda V ≤ P.dualSkewEnergy hlambda V := by
  rw [P.dualSkewEnergy_eq_responseMinimizerDefect_add_gapSkewEnergy hlambda]
  exact le_add_of_nonneg_right (P.hMinusEnergy_nonneg hlambda _)

/-- Exact full-resolvent quadratic form in terms of the reversible energy,
the reversible-minimizer dual skew energy, and the nonnegative gap-skew term.
No term is discarded and no sign or normalization is changed. -/
theorem resolventQuadratic_eq_hMinusEnergy_sub_dualSkewEnergy_add_gapSkewEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : E) :
    P.resolventQuadratic hlambda V =
      P.hMinusEnergy hlambda V - P.dualSkewEnergy hlambda V +
        P.hMinusEnergy hlambda
          (P.A ((P.minusEquiv hlambda).symm V - (P.hEquiv hlambda).symm V)) := by
  have hdefect := P.hMinusEnergy_sub_resolventQuadratic_eq_responseMinimizerDefect
    hlambda V
  have hskew := P.dualSkewEnergy_eq_responseMinimizerDefect_add_gapSkewEnergy
    hlambda V
  linarith

end SquareIce.Analysis.DissipativeSkewPair

namespace SquareIce.InfiniteVolume.StationaryModel

open SquareIce SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair

variable (D : StationaryModel)

/-- Literal physical-response form of the exact defect/skew decomposition. -/
theorem massiveResponse_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.massiveResponse hlambda V =
      2 * (D.dissipativeSkewPair.hMinusEnergy hlambda V -
        D.dissipativeSkewPair.dualSkewEnergy hlambda V +
        D.dissipativeSkewPair.hMinusEnergy hlambda
          (D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.minusEquiv hlambda).symm V -
              (D.dissipativeSkewPair.hEquiv hlambda).symm V))) := by
  let P := D.dissipativeSkewPair
  rw [D.massiveResponse_eq_two_schurResponse,
    ← P.resolventQuadratic_eq_schurResponse,
    P.resolventQuadratic_eq_hMinusEnergy_sub_dualSkewEnergy_add_gapSkewEnergy]

/-- The stationary massive stream energy at augmented mass `2 * lambda` is
literally the existing nonreversible response of the same real drift source. -/
theorem fullMassiveResponse_eq_massiveResponse_driftXi
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) :
    D.fullMassiveResponse hlambda xi = D.massiveResponse hlambda (D.driftXi xi) := by
  rw [D.fullMassiveResponse_eq_two_re_inner, D.massiveResponse_eq_two_re_inner]
  rfl

/-- Exact defect/skew decomposition of the manuscript response
`Delta_{2lambda}(h; xi)`.  The source is the actual `driftXi xi`; the identity
`F_{h,xi} = -2 Phi_xi` is retained by the stream-corrector construction. -/
theorem fullMassiveResponse_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) :
    D.fullMassiveResponse hlambda xi =
      2 * (D.dissipativeSkewPair.hMinusEnergy hlambda (D.driftXi xi) -
        D.dissipativeSkewPair.dualSkewEnergy hlambda (D.driftXi xi) +
        D.dissipativeSkewPair.hMinusEnergy hlambda
          (D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
              (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi)))) := by
  rw [D.fullMassiveResponse_eq_massiveResponse_driftXi hlambda]
  exact D.massiveResponse_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy
    hlambda (D.driftXi xi)

/-- Solution-independent stream-energy form.  Any vector solving the literal
full-height corrector equation has the same exact defect/skew decomposition;
uniqueness is proved by the existing physical resolvent, not assumed. -/
theorem massiveEnergy_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy_of_stream_equation
    {lambda : ℝ} (hlambda : 0 < lambda) (xi : Axis → ℝ) {u : D.H}
    (hu : D.massiveStreamOperator (2 * lambda) u = -D.fullForcing xi) :
    D.massiveEnergy (2 * lambda) u =
      2 * (D.dissipativeSkewPair.hMinusEnergy hlambda (D.driftXi xi) -
        D.dissipativeSkewPair.dualSkewEnergy hlambda (D.driftXi xi) +
        D.dissipativeSkewPair.hMinusEnergy hlambda
          (D.dissipativeSkewPair.A
            ((D.dissipativeSkewPair.minusEquiv hlambda).symm (D.driftXi xi) -
              (D.dissipativeSkewPair.hEquiv hlambda).symm (D.driftXi xi)))) := by
  rw [D.eq_fullCorrector_of_stream_equation hlambda xi hu]
  exact D.fullMassiveResponse_eq_two_hMinusEnergy_sub_two_dualSkewEnergy_add_two_gapSkewEnergy
    hlambda xi

end SquareIce.InfiniteVolume.StationaryModel
