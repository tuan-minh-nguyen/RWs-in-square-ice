import SquareIce.Probability.TiledCorrectorQmomMixed
import SquareIce.Probability.TiledCorrectorQbrsumResidualOccupation

/-!
# A Cauchy--Schwarz envelope for the exact mixed full-field cell moments

The four-choice identity in `TiledCorrectorQmomMixed` contains both scalar
fourth cell energies and the literal mixed second cell energy. This file
keeps that identity and its nonnegative offset-marginalisation defect intact,
and bounds the mixed integral by Cauchy--Schwarz. If the two scalar moments
are `A` and `B`, the resulting process full-field bound is

`M₄(F) ≤ 2 * (A + B) + 4 * (sqrt A * sqrt B)`.

This sharpens the existing `4 * (A + B)` cell comparison while retaining the
exact mixed term in a separate identity. The estimate is then composed with
the actual rate-two-clock fourth-jump theorem and with `qpaperNormalization`.
It is not the still-missing scale-uniform `C * r² * s̄⁸` estimate, and it does
not identify the physical cutoff or prove `qip`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

set_option maxHeartbeats 800000

namespace SquareIce.CellGrid.Rect

open SquareIce CellGrid FiniteCell

/-- Weighted finite Cauchy--Schwarz for products of two squares. The weights
are the actual cell coordinate weights; no unit-weight or vertex-count
normalization is substituted. -/
lemma weighted_sum_sq_mul_sq_le_sqrt {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (F K : ι → ℝ) :
    (∑ i, w i * F i ^ 2 * K i ^ 2) ≤
      Real.sqrt (∑ i, w i * F i ^ 4) *
        Real.sqrt (∑ i, w i * K i ^ 4) := by
  let f : ι → ℝ := fun i => Real.sqrt (w i) * F i ^ 2
  let k : ι → ℝ := fun i => Real.sqrt (w i) * K i ^ 2
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f k
  have hleft : (∑ i, w i * F i ^ 2 * K i ^ 2) = ∑ i, f i * k i := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f, k]
    calc
      w i * F i ^ 2 * K i ^ 2 =
          (Real.sqrt (w i) * Real.sqrt (w i)) * (F i ^ 2 * K i ^ 2) := by
        rw [Real.mul_self_sqrt (hw i)]
        ring
      _ = _ := by ring
  have hfirst : (∑ i, f i ^ 2) = ∑ i, w i * F i ^ 4 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  have hsecond : (∑ i, k i ^ 2) = ∑ i, w i * K i ^ 4 := by
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [k]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  rw [hleft, ← hfirst, ← hsecond]
  exact hcs

/-- Horizontal mixed energy is bounded by the geometric mean of the two
horizontal fourth energies. -/
lemma horizontalMixedSecondEnergy_le_sqrt (U : Rect) (F K : EdgeField U) :
    horizontalMixedSecondEnergy U F K ≤
      Real.sqrt (horizontalFourthEnergy U F) *
        Real.sqrt (horizontalFourthEnergy U K) := by
  exact weighted_sum_sq_mul_sq_le_sqrt
    (fun e : HEdge U => coordWeight U.n e.2) (fun e => (coordWeight_pos e.2).le)
    (fun e => F (Sum.inl e)) (fun e => K (Sum.inl e))

/-- Vertical mixed energy is bounded by the geometric mean of the two vertical
fourth energies. -/
lemma verticalMixedSecondEnergy_le_sqrt (U : Rect) (F K : EdgeField U) :
    verticalMixedSecondEnergy U F K ≤
      Real.sqrt (verticalFourthEnergy U F) *
        Real.sqrt (verticalFourthEnergy U K) := by
  exact weighted_sum_sq_mul_sq_le_sqrt
    (fun e : VEdge U => coordWeight U.m e.1) (fun e => (coordWeight_pos e.1).le)
    (fun e => F (Sum.inr e)) (fun e => K (Sum.inr e))

/-- Two-term Cauchy--Schwarz written with four nonnegative summands. -/
lemma sqrt_pair_add_le (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤
      Real.sqrt (a + b) * Real.sqrt (c + d) := by
  let f : Fin 2 → ℝ := fun i => if i = 0 then a else b
  let g : Fin 2 → ℝ := fun i => if i = 0 then c else d
  have hf : ∀ i, 0 ≤ f i := by
    intro i
    fin_cases i <;> simp [f, ha, hb]
  have hg : ∀ i, 0 ≤ g i := by
    intro i
    fin_cases i <;> simp [g, hc, hd]
  simpa [f, g, Fin.sum_univ_two] using
    (Real.sum_sqrt_mul_sqrt_le (f := f) (g := g) Finset.univ hf hg)

/-- **Deterministic weighted-cell Cauchy--Schwarz.** Both the area inverse
and the original horizontal/vertical boundary weights are retained. -/
theorem mixedSecondEnergy_le_sqrt_fourthEnergy (U : Rect) (F K : EdgeField U) :
    mixedSecondEnergy U F K ≤
      Real.sqrt (fourthEnergy U F) * Real.sqrt (fourthEnergy U K) := by
  have hh := horizontalMixedSecondEnergy_le_sqrt U F K
  have hv := verticalMixedSecondEnergy_le_sqrt U F K
  have hsum : horizontalMixedSecondEnergy U F K + verticalMixedSecondEnergy U F K ≤
      Real.sqrt (horizontalFourthEnergy U F + verticalFourthEnergy U F) *
        Real.sqrt (horizontalFourthEnergy U K + verticalFourthEnergy U K) := by
    calc
      _ ≤ Real.sqrt (horizontalFourthEnergy U F) *
            Real.sqrt (horizontalFourthEnergy U K) +
          Real.sqrt (verticalFourthEnergy U F) *
            Real.sqrt (verticalFourthEnergy U K) := add_le_add hh hv
      _ ≤ _ := sqrt_pair_add_le _ _ _ _
        (horizontalFourthEnergy_nonneg U F) (verticalFourthEnergy_nonneg U F)
        (horizontalFourthEnergy_nonneg U K) (verticalFourthEnergy_nonneg U K)
  have harea : 0 ≤ (area U)⁻¹ := inv_nonneg.mpr (area_pos U).le
  have hscaled := mul_le_mul_of_nonneg_left hsum harea
  have hroot :
      Real.sqrt ((area U)⁻¹ *
          (horizontalFourthEnergy U F + verticalFourthEnergy U F)) *
        Real.sqrt ((area U)⁻¹ *
          (horizontalFourthEnergy U K + verticalFourthEnergy U K)) =
      (area U)⁻¹ *
        (Real.sqrt (horizontalFourthEnergy U F + verticalFourthEnergy U F) *
          Real.sqrt (horizontalFourthEnergy U K + verticalFourthEnergy U K)) := by
    rw [Real.sqrt_mul harea, Real.sqrt_mul harea]
    have hs := Real.mul_self_sqrt harea
    calc
      _ = (Real.sqrt (area U)⁻¹ * Real.sqrt (area U)⁻¹) *
          (Real.sqrt (horizontalFourthEnergy U F + verticalFourthEnergy U F) *
            Real.sqrt (horizontalFourthEnergy U K + verticalFourthEnergy U K)) := by ring
      _ = _ := by rw [hs]
  unfold mixedSecondEnergy fourthEnergy
  exact hscaled.trans_eq hroot.symm

end SquareIce.CellGrid.Rect

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

local instance mixedEnvelopeOffsetProbability (U : CellGrid.Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Scalar fourth cell moment at the actual minimizing field, named to keep
the mixed estimate and its qjump clients readable. -/
noncomputable def localMinimizingFourthCellMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : ℝ :=
  ∫ a, Rect.fourthEnergy U
    (localGradient U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U

/-- The literal mixed second cell moment of two minimizing fields. -/
noncomputable def localMinimizingMixedSecondCellMoment (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) : ℝ :=
  ∫ a, Rect.mixedSecondEnergy U
    (localGradient U ν hν (fieldCellFaceData G U a 0) P)
    (localGradient U ν hν (fieldCellFaceData G U a 0) Q) ∂jointLaw D U

lemma localMinimizingFourthCellMoment_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) : 0 ≤ localMinimizingFourthCellMoment D G U ν hν P := by
  exact integral_nonneg fun _ => Rect.fourthEnergy_nonneg _ _

lemma localMinimizingMixedSecondCellMoment_nonneg (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) : 0 ≤ localMinimizingMixedSecondCellMoment D G U ν hν P Q := by
  exact integral_nonneg fun _ => Rect.mixedSecondEnergy_nonneg _ _ _

/-- Integrability is transferred from the two covariant finite-range edge
forms, not inferred merely from finiteness of an integral. -/
lemma integrable_localMinimizing_fourthCellEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P : Datum2) :
    Integrable (fun a => Rect.fourthEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)) (jointLaw D U) := by
  have h0 := (tiledMinimizingJointField G U ν hν P 0).sq.sq.integrable_cellHEdgeForm
    (μ := jointLaw D U)
  have h1 := (tiledMinimizingJointField G U ν hν P 1).sq.sq.integrable_cellVEdgeForm
    (μ := jointLaw D U)
  exact (h0.add h1).congr (ae_of_all _ fun a =>
    (localMinimizing_fourthEnergy_eq_edgeForms G U ν hν P a).symm)

/-- The mixed cell energy is likewise integrable through its two finite-range
product fields. -/
lemma integrable_localMinimizing_mixedSecondCellEnergy (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    Integrable (fun a => Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)
      (localGradient U ν hν (fieldCellFaceData G U a 0) Q)) (jointLaw D U) := by
  have h0 := ((tiledMinimizingJointField G U ν hν P 0).sqMul
    (tiledMinimizingJointField G U ν hν Q 0)).integrable_cellHEdgeForm
      (μ := jointLaw D U)
  have h1 := ((tiledMinimizingJointField G U ν hν P 1).sqMul
    (tiledMinimizingJointField G U ν hν Q 1)).integrable_cellVEdgeForm
      (μ := jointLaw D U)
  exact (h0.add h1).congr (ae_of_all _ fun a =>
    (localMinimizing_mixedSecondEnergy_eq_edgeForms G U ν hν P Q a).symm)

/-- **Integrated mixed-moment Cauchy--Schwarz estimate** on the original
stationary environment/grid-offset law. -/
theorem localMinimizingMixedSecondCellMoment_le_sqrt (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    localMinimizingMixedSecondCellMoment D G U ν hν P Q ≤
      Real.sqrt (localMinimizingFourthCellMoment D G U ν hν P) *
        Real.sqrt (localMinimizingFourthCellMoment D G U ν hν Q) := by
  have hP := integrable_localMinimizing_fourthCellEnergy D G U ν hν P
  have hQ := integrable_localMinimizing_fourthCellEnergy D G U ν hν Q
  have hP0 : 0 ≤ᵐ[jointLaw D U] (fun a => Rect.fourthEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)) :=
    ae_of_all _ fun _ => Rect.fourthEnergy_nonneg _ _
  have hQ0 : 0 ≤ᵐ[jointLaw D U] (fun a => Rect.fourthEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) Q)) :=
    ae_of_all _ fun _ => Rect.fourthEnergy_nonneg _ _
  have he : ∀ᵐ a ∂jointLaw D U,
      |Rect.mixedSecondEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P)
        (localGradient U ν hν (fieldCellFaceData G U a 0) Q)| ≤
      Real.sqrt (Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) P)) *
      Real.sqrt (Rect.fourthEnergy U
        (localGradient U ν hν (fieldCellFaceData G U a 0) Q)) := by
    filter_upwards with a
    rw [abs_of_nonneg (Rect.mixedSecondEnergy_nonneg _ _ _)]
    exact Rect.mixedSecondEnergy_le_sqrt_fourthEnergy _ _ _
  have hcs := abs_integral_le_sqrt_integral_mul_sqrt_integral hP hQ hP0 hQ0 he
  have hX0 : 0 ≤ ∫ a, Rect.mixedSecondEnergy U
      (localGradient U ν hν (fieldCellFaceData G U a 0) P)
      (localGradient U ν hν (fieldCellFaceData G U a 0) Q) ∂jointLaw D U :=
    integral_nonneg fun _ => Rect.mixedSecondEnergy_nonneg _ _ _
  rw [abs_of_nonneg hX0] at hcs
  exact hcs

/-- Exact joint four-choice identity in the two named scalar moments and the
mixed moment. -/
theorem tiledJointFieldFourthMoment_eq_cellMomentAbbreviations
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    tiledJointFieldFourthMoment D G U ν hν P Q =
      2 * (localMinimizingFourthCellMoment D G U ν hν P +
        localMinimizingFourthCellMoment D G U ν hν Q) +
      4 * localMinimizingMixedSecondCellMoment D G U ν hν P Q := by
  exact tiledJointFieldFourthMoment_eq_cellEnergies D G U ν hν P Q

/-- The exact process-plus-defect identity; no part of the offset defect or
mixed term is discarded. -/
theorem fullFieldFourthMoment_add_defect_eq_cellMomentAbbreviations
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ =
    2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
      localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
    4 * localMinimizingMixedSecondCellMoment D G U ν hν
      (coordinateDatum 0 qP) (coordinateDatum 1 qQ) := by
  exact fullFieldFourthMoment_add_defect_eq_cellEnergies D G U ν hν qP qQ

/-- In particular, the two scalar cell energies give a lower bound for the
process moment plus its exact offset defect. -/
theorem two_cellMoments_le_fullFieldFourthMoment_add_defect
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
      localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) ≤
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ := by
  rw [fullFieldFourthMoment_add_defect_eq_cellMomentAbbreviations]
  have hX := localMinimizingMixedSecondCellMoment_nonneg D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  linarith

/-- **Sharper physical full-field cell envelope.** The proof subtracts the
existing nonnegative offset defect only after applying Cauchy--Schwarz to the
mixed term. -/
theorem fullFieldFourthMoment_le_sqrt_cellMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) ≤
    2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
      localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
    4 * (Real.sqrt
        (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
      Real.sqrt
        (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ))) := by
  have hid := fullFieldFourthMoment_add_defect_eq_cellMomentAbbreviations
    D G U ν hν qP qQ
  have hcs := localMinimizingMixedSecondCellMoment_le_sqrt D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  have hdef := tiledOffsetMarginalFourthDefect_nonneg D G U ν hν qP qQ
  linarith

end
end SquareIce.FullPlaneWalk

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel
open InfiniteVolume.StationaryCellTrial
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The same Cauchy--Schwarz upper bound before removing the exact nonnegative
offset-marginalisation defect. -/
theorem fullFieldFourthMoment_add_defect_le_sqrt_cellMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2)) :
    fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) +
      tiledOffsetMarginalFourthDefect D G U ν hν qP qQ ≤
    2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
      localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
    4 * (Real.sqrt
        (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
      Real.sqrt
        (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ))) := by
  have hid := fullFieldFourthMoment_add_defect_eq_cellMomentAbbreviations
    D G U ν hν qP qQ
  have hcs := localMinimizingMixedSecondCellMoment_le_sqrt D G U ν hν
    (coordinateDatum 0 qP) (coordinateDatum 1 qQ)
  linarith

/-- The new geometric-mean envelope is no worse than the previous arithmetic
`4 * (A + B)` comparison. This uses only nonnegativity of the scalar moments. -/
theorem sqrt_cellMoment_bound_le_four_mul (D : StationaryModel)
    (G : FiniteRangeFaceField) (U : CellGrid.Rect) (ν : ℝ) (hν : 0 < ν)
    (P Q : Datum2) :
    2 * (localMinimizingFourthCellMoment D G U ν hν P +
      localMinimizingFourthCellMoment D G U ν hν Q) +
    4 * (Real.sqrt (localMinimizingFourthCellMoment D G U ν hν P) *
      Real.sqrt (localMinimizingFourthCellMoment D G U ν hν Q)) ≤
    4 * (localMinimizingFourthCellMoment D G U ν hν P +
      localMinimizingFourthCellMoment D G U ν hν Q) := by
  have hA := localMinimizingFourthCellMoment_nonneg D G U ν hν P
  have hB := localMinimizingFourthCellMoment_nonneg D G U ν hν Q
  have hsA := Real.sq_sqrt hA
  have hsB := Real.sq_sqrt hB
  nlinarith [sq_nonneg (Real.sqrt
    (localMinimizingFourthCellMoment D G U ν hν P) - Real.sqrt
    (localMinimizingFourthCellMoment D G U ν hν Q))]

/-- Corrected fourth jumps of the actual process, controlled by the sharper
mixed-cell envelope. The physical jump's datum correction is still the
coordinate `tiledTrialVector`, not a corrector-value proxy. -/
theorem fullPlaneAnnealedCoordinateTiledTrialCorrectedFourthJumpMoment_le_sqrt_cellMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (start : Lattice) (t : ℝ) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
      (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) start t ≤
    2 * TorusWalk.timeCut t *
      (2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
        localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
      4 * (Real.sqrt
          (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
        Real.sqrt
          (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)))) := by
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) start t ≤
      2 * TorusWalk.timeCut t * fullFieldFourthMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ)) :=
      fullPlaneAnnealedTiledTrialCorrectedFourthJumpMoment_le_fullField
        D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ) start t
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (fullFieldFourthMoment_le_sqrt_cellMoments D G U ν hν qP qQ)
      (mul_nonneg (by norm_num) (TorusWalk.timeCut_nonneg t))

/-- Paper-normalized form at `a_T = √(T*s)`. The time normalization `T,s,m`
stays distinct from the cell scale `U`, mass `ν` and flux data `qP,qQ`; no
`r² * s̄⁸` asymptotic or cutoff identification is inserted. -/
theorem normalized_fullPlaneAnnealedCoordinateTiledTrialCorrectedFourthJumpMoment_qpaper_le_sqrt_cellMoments
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : CellGrid.Rect)
    (ν : ℝ) (hν : 0 < ν) (qP qQ : EuclideanSpace ℝ (Fin 2))
    (start : Lattice) {T s m : ℝ} (hT : 0 < T) (hs : 0 < s) (hm : 0 ≤ m) :
    fullPlaneAnnealedCorrectedFourthJumpMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ))
        start (T * m) / qpaperNormalization T s ^ 4 ≤
    2 * m *
      (2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
        localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
      4 * (Real.sqrt
          (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
        Real.sqrt
          (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)))) /
      (T * s ^ 2) := by
  calc
    fullPlaneAnnealedCorrectedFourthJumpMoment D
        (tiledTrialVector D G U ν hν (coordinateDatum 0 qP) (coordinateDatum 1 qQ))
        start (T * m) / qpaperNormalization T s ^ 4 ≤
      (2 * TorusWalk.timeCut (T * m) *
        (2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
          localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
        4 * (Real.sqrt
            (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
          Real.sqrt
            (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ))))) /
        qpaperNormalization T s ^ 4 := by
      exact div_le_div_of_nonneg_right
        (fullPlaneAnnealedCoordinateTiledTrialCorrectedFourthJumpMoment_le_sqrt_cellMoments
          D G U ν hν qP qQ start (T * m)) (by positivity)
    _ = (2 * (T * m) *
        (2 * (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP) +
          localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ)) +
        4 * (Real.sqrt
            (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 0 qP)) *
          Real.sqrt
            (localMinimizingFourthCellMoment D G U ν hν (coordinateDatum 1 qQ))))) /
        (T * s) ^ 2 := by
      rw [TorusWalk.timeCut_of_nonneg (mul_nonneg hT.le hm),
        qpaperNormalization_pow_four hT.le hs.le]
    _ = _ := by
      field_simp [ne_of_gt hT, ne_of_gt hs]

end
end SquareIce.FullPlaneWalk
