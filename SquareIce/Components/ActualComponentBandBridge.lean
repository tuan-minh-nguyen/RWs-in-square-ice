import SquareIce.Components.DualFill
import SquareIce.Components.SignLaw
import SquareIce.InfiniteVolume.StationaryCellFlux
import SquareIce.InfiniteVolume.StationaryStreamEstimates
import SquareIce.InfiniteVolume.StreamResolventMultiplier

/-!
# Actual component-radius bands and their analytic consumer interfaces

`DualFill` constructs actual component potentials and radii, but does not turn
its signed same-scale sum into either of the analytic consumer structures.
This file makes the finite-sum identification and the transport explicit.  A
`SameScaleFiniteRangeRealization` is the remaining global input: its pointwise
value must be the literal actual component band.  It is not a generic
stationary model or an unanchored height.
-/

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory

namespace SquareIce
namespace ComponentBandBridge

open Components
open InfiniteVolume
open InfiniteVolume.StationaryCellTrial
open InfiniteVolume.StationaryModel.StreamEstimates

noncomputable section

/-- The actual bounded marked components used by `DualFill.sameScaleSet`.
No probability law or sign-independence assumption is included. -/
structure ActualBandData (ι : Type*) where
  seed : ι → Lattice
  oddSeed : ∀ i, OddFace (seed i)
  seed_injective : Function.Injective seed
  finiteComponent : ∀ (ω : Environment) (i),
    (complementComponent (normalizedHeight ω) (seed i)).Finite
  scale : ℝ

namespace ActualBandData

variable {ι : Type*} (B : ActualBandData ι)

/-- The finite set of actual components active at `x` in `(t,2t]`. -/
noncomputable def components (x : Lattice) (ω : Environment) : Finset ι :=
  (sameScaleSet_finite B.oddSeed B.seed_injective
    (B.finiteComponent ω) x B.scale).toFinset

@[simp] lemma mem_components {x : Lattice} {ω : Environment} {i : ι} :
    i ∈ B.components x ω ↔
      componentPotential (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) x ≠ 0 ∧
        B.scale < dualRadius (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) ∧
        dualRadius (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) ≤ 2 * B.scale := by
  simp [components, sameScaleSet]

/-- The Boolean representative of the actual opposite spin. -/
def signs (ω : Environment) : ι → Bool := fun i =>
  HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) (B.seed i))

/-- The signed same-scale band, summed over the actual finite component fibre.
The signs are read from the normalized height; no independent signs are used. -/
noncomputable def value (x : Lattice) (ω : Environment) : ℝ :=
  ComponentSigns.band (B.components x ω)
    (fun i => (componentPotential (normalizedHeight ω) (B.seed i)
      (B.finiteComponent ω i) x : ℝ)) (B.signs ω)

lemma spin_spinBool {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ComponentSigns.spin (HeightEnsemble.spinBool s) = (s : ℝ) := by
  rcases hs with rfl | rfl <;> simp [ComponentSigns.spin,
    HeightEnsemble.spinBool]

/-- Expanded scalar formula for the actual signed band. -/
lemma value_eq_sum (x : Lattice) (ω : Environment) :
    B.value x ω = ∑ i ∈ B.components x ω,
      (oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
        (componentPotential (normalizedHeight ω) (B.seed i)
          (B.finiteComponent ω i) x : ℝ) := by
  unfold value ComponentSigns.band
  apply Finset.sum_congr rfl
  intro i hi
  simp only [signs]
  rw [spin_spinBool (oddSpin_eq_or (normalizedHeight ω) (B.seed i))]
  ring

/-- The actual component geometry on integer faces.  `interior` and
`boundarySign` are irrelevant to the band sum; fills and potentials are the
actual `DualFill` objects. -/
noncomputable def geometry (h : Lattice → ℤ)
    (hC : ∀ i, (complementComponent h (B.seed i)).Finite) :
    Geometry ι (ℝ × ℝ) Lattice where
  toAmbient := integerToPlane
  potential i := componentPotential h (B.seed i) (hC i)
  fill i := planeFill h (B.seed i) (hC i)
  interior i := planeFill h (B.seed i) (hC i)
  boundarySign _ := 1
  boundarySign_values _ := Or.inl rfl
  fill_bounded i := planeFill_bounded h (B.seed i) (hC i)

@[simp] lemma geometry_radius (h : Lattice → ℤ)
    (hC : ∀ i, (complementComponent h (B.seed i)).Finite) (i : ι) :
    (B.geometry h hC).radius i = dualRadius h (B.seed i) (hC i) := rfl

/-- The actual dual fill discharges the support input required by the
nesting/radius lemmas in `Cutoff`; no abstract support field remains. -/
theorem geometry_planarSupport (h : Lattice → ℤ)
    (hC : ∀ i, (complementComponent h (B.seed i)).Finite) :
    PlanarSupportInput (B.geometry h hC) where
  mem_fill {_ x} hx := by
    exact ⟨x, mem_dualFill_of_componentPotential_ne_zero (hC _) hx, rfl⟩
  mem_interior {_ x} hx := by
    exact ⟨x, mem_dualFill_of_componentPotential_ne_zero (hC _) hx, rfl⟩

/-- On a finite marked family, the actual locally finite same-scale sum is
exactly `Cutoff.Geometry.signedField` for the interval `(t,2t]`. -/
theorem value_eq_signedField [Fintype ι] [DecidableEq ι]
    (x : Lattice) (ω : Environment) :
    let h := normalizedHeight ω
    let hC := B.finiteComponent ω
    B.value x ω = (B.geometry h hC).signedField
      (Set.Ioc B.scale (2 * B.scale)) x (B.signs ω) := by
  classical
  dsimp only
  unfold value Geometry.signedField ComponentSigns.band
  apply Finset.sum_subset
  · intro i hi
    rw [Geometry.mem_bandComponents, geometry_radius]
    exact (mem_components B).mp hi |>.2
  · intro i hiBand hiActive
    rw [Geometry.mem_bandComponents, geometry_radius] at hiBand
    have hz : componentPotential (normalizedHeight ω) (B.seed i)
        (B.finiteComponent ω i) x = 0 := by
      by_contra hn
      exact hiActive ((mem_components B).mpr ⟨hn, hiBand⟩)
    simp [hz]

/-- If the existing one-edge reconstruction input is supplied for the actual
component geometry, the literal same-scale band increment is bounded by one.
This is the exact bounded face relation; no bound on the unanchored height is
asserted. -/
theorem abs_increment_le_one [Fintype ι] [DecidableEq ι]
    (ω : Environment) (e : Geometry.DirectedEdge Lattice)
    (R : (B.geometry (normalizedHeight ω) (B.finiteComponent ω)).EdgeReconstructionInput) :
    |B.value e.target ω - B.value e.source ω| ≤ 1 := by
  rw [B.value_eq_signedField, B.value_eq_signedField]
  simpa only [Geometry.signedFieldIncrement] using
    (B.geometry (normalizedHeight ω) (B.finiteComponent ω)).abs_signedFieldIncrement_le_one
      R (Set.Ioc B.scale (2 * B.scale)) e (B.signs ω)

/-- The finite set used in the sum inherits the explicit `DualFill` box
bound, including when the ambient marked-component family is infinite. -/
theorem card_components_le (x : Lattice) (ω : Environment) :
    (B.components x ω).card ≤
      (2 * ⌈2 * B.scale - 1⌉₊ + 1) ^ 2 := by
  let S := sameScaleSet (normalizedHeight ω) B.seed
    (B.finiteComponent ω) x B.scale
  have hS : S.Finite := sameScaleSet_finite B.oddSeed B.seed_injective
    (B.finiteComponent ω) x B.scale
  change hS.toFinset.card ≤ _
  rw [← Set.ncard_eq_toFinset_card S hS]
  exact ncard_sameScaleSet_le B.oddSeed B.seed_injective
    (B.finiteComponent ω) x B.scale

end ActualBandData

namespace FiniteRangeFaceField

/-- Evaluation of a finite-range face field as a bounded real stationary
observable.  Finite global range supplies a simultaneous bound at each face. -/
noncomputable def streamFace {D : StationaryModel}
    (G : FiniteRangeFaceField) (x : Lattice) : StreamBoundedFace D := by
  let C := Classical.choose (G.data.bound_comp (fun H : Lattice → ℝ => H x))
  exact {
    toFun := fun ω => G.data.toFun ω x
    measurable_toFun := (measurable_pi_apply x).comp G.data.measurable_toFun
    bound := C
    norm_le := Classical.choose_spec
      (G.data.bound_comp (fun H : Lattice → ℝ => H x)) }

lemma streamFace_toFun {D : StationaryModel}
    (G : FiniteRangeFaceField) (x : Lattice) (ω : Environment) :
    (streamFace (D := D) G x).toFun ω = G.data.toFun ω x := rfl

lemma coeFn_streamFace_toLp {D : StationaryModel}
    (G : FiniteRangeFaceField) (x : Lattice) (p : ℝ≥0∞) :
    (streamFace (D := D) G x).toLp p =ᵐ[D.π]
      fun ω => (G.data.toFun ω x : ℂ) :=
  (streamFace (D := D) G x).coeFn_toLp p

end FiniteRangeFaceField

open InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent

namespace FiniteRangeFaceField

/-- Extend a literal finite-range face to the checkerboard-phase space.  The
phase coordinate is ignored; measurability and the uniform bound are retained. -/
noncomputable def phaseFaceLp (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) (p : ℝ≥0∞) :
    Lp ℂ p (law D) := by
  let ψ := streamFace (D := D) G x
  have hm : Measurable (fun a : Ω => (ψ.toFun a.1 : ℂ)) :=
    Complex.measurable_ofReal.comp (ψ.measurable_toFun.comp measurable_fst)
  exact (MemLp.of_bound hm.aestronglyMeasurable ψ.bound
    (ae_of_all _ (fun a => ψ.norm_complex_le a.1))).toLp _

lemma coeFn_phaseFaceLp (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) (p : ℝ≥0∞) :
    phaseFaceLp D G x p =ᵐ[law D]
      fun a : Ω => (G.data.toFun a.1 x : ℂ) := by
  unfold phaseFaceLp
  apply MemLp.coeFn_toLp

/-- The first genuine phase-field corrector applied to a literal finite-range
face, with the exact uniform second-family bound. -/
theorem norm_streamCorrectorOne_face (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D p μ (phaseFaceLp D G x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖phaseFaceLp D G x p‖ := by
  exact norm_streamCorrectorOne_le D p hμ (phaseFaceLp D G x p)

/-- The second genuine phase-field corrector on the same literal input. -/
theorem norm_streamCorrectorTwo_face (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D p μ (phaseFaceLp D G x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ * ‖phaseFaceLp D G x p‖ := by
  exact norm_streamCorrectorTwo_le D p hμ (phaseFaceLp D G x p)

local instance fact_one_le_four : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- `flx1`, specialized to a finite-range face at any lattice face. -/
theorem flx1_face (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (streamFace G x) (fourToTwo D u)) ≤
      16 * ‖(streamFace (D := D) G x).toLp 4‖ * streamGradientNorm D 4 u := by
  exact flx1 D (streamFace G x) hm u

/-- `flx2`, including the exact translated-increment constants. -/
theorem flx2_face (D : StationaryModel)
    (G : FiniteRangeFaceField) (x : Lattice) {m : ℝ} (hm : 0 < m)
    (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (streamFace G x) (fourToTwo D u)) ≤
      16 * Real.sqrt 2 * streamDFaceNorm D (streamFace G x) * ‖u‖ := by
  exact flx2 D (streamFace G x) hm u

end FiniteRangeFaceField

/-- The precise missing global realization.  The field is the actual signed
same-scale component band at every environment and face, and simultaneously
has the finite-global-range and translation-covariance properties required by
the cell development.  No such global realization is constructed here. -/
structure SameScaleFiniteRangeRealization {ι : Type*}
    (B : ActualBandData ι) where
  field : FiniteRangeFaceField
  value_eq : ∀ (ω : Environment) (x : Lattice),
    field.data.toFun ω x = B.value x ω

namespace SameScaleFiniteRangeRealization

variable {ι : Type*} {B : ActualBandData ι}
  (R : SameScaleFiniteRangeRealization B)

lemma coeFn_band_Lp {D : StationaryModel} (x : Lattice) (p : ℝ≥0∞) :
    (FiniteRangeFaceField.streamFace (D := D) R.field x).toLp p =ᵐ[D.π]
      fun ω => (B.value x ω : ℂ) := by
  filter_upwards [FiniteRangeFaceField.coeFn_streamFace_toLp R.field x p] with ω hω
  rw [hω]
  exact congrArg (fun r : ℝ => (r : ℂ)) (R.value_eq ω x)

lemma coeFn_band_phaseLp (D : StationaryModel) (x : Lattice) (p : ℝ≥0∞) :
    FiniteRangeFaceField.phaseFaceLp D R.field x p =ᵐ[law D]
      fun a : Ω => (B.value x a.1 : ℂ) := by
  filter_upwards [FiniteRangeFaceField.coeFn_phaseFaceLp D R.field x p] with a ha
  rw [ha]
  exact congrArg (fun r : ℝ => (r : ℂ)) (R.value_eq a.1 x)

/-- Literal-band version of the first corrector estimate. -/
theorem norm_streamCorrectorOne_band (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorOne D p μ (FiniteRangeFaceField.phaseFaceLp D R.field x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ *
        ‖FiniteRangeFaceField.phaseFaceLp D R.field x p‖ :=
  FiniteRangeFaceField.norm_streamCorrectorOne_face D R.field x p hμ

/-- Literal-band version of the second corrector estimate. -/
theorem norm_streamCorrectorTwo_band (D : StationaryModel)
    (x : Lattice) (p : ℝ≥0∞) [Fact (1 ≤ p)] {μ : ℝ} (hμ : 0 < μ) :
    ‖streamCorrectorTwo D p μ (FiniteRangeFaceField.phaseFaceLp D R.field x p)‖ ≤
      (8 * Real.sqrt Real.pi) * (Real.sqrt μ)⁻¹ *
        ‖FiniteRangeFaceField.phaseFaceLp D R.field x p‖ :=
  FiniteRangeFaceField.norm_streamCorrectorTwo_face D R.field x p hμ

/-- A realization forces exactly the translation covariance missing from the
raw `DualFill` band. -/
theorem value_translate (R : SameScaleFiniteRangeRealization B)
    (z x : Lattice) (ω : Environment) :
    B.value x (translate z ω) = B.value (x + z) ω := by
  rw [← R.value_eq, ← R.value_eq]
  exact R.field.covariant z ω x

/-- It also forces finite range of the entire global band field, not merely
finiteness of each same-scale fibre. -/
theorem finite_global_range (R : SameScaleFiniteRangeRealization B) :
    (Set.range (fun ω => fun x => B.value x ω)).Finite := by
  apply R.field.data.finite_range.subset
  rintro _ ⟨ω, rfl⟩
  exact ⟨ω, funext (fun x => R.value_eq ω x)⟩

local instance fact_one_le_four_band : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Literal-band `flx1`. -/
theorem flx1_band (D : StationaryModel)
    (x : Lattice) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (FiniteRangeFaceField.streamFace R.field x)
          (fourToTwo D u)) ≤
      16 * ‖(FiniteRangeFaceField.streamFace (D := D) R.field x).toLp 4‖ *
        streamGradientNorm D 4 u :=
  FiniteRangeFaceField.flx1_face D R.field x hm u

/-- Literal-band `flx2`. -/
theorem flx2_band (D : StationaryModel)
    (x : Lattice) {m : ℝ} (hm : 0 < m) (u : Lp ℂ 4 D.π) :
    streamDualNorm D hm
        (streamOperator D (FiniteRangeFaceField.streamFace R.field x)
          (fourToTwo D u)) ≤
      16 * Real.sqrt 2 *
        streamDFaceNorm D (FiniteRangeFaceField.streamFace R.field x) * ‖u‖ :=
  FiniteRangeFaceField.flx2_face D R.field x hm u

/-- The actual cell boundary-zero property, transported unchanged to the
finite-range realization of the component band. -/
theorem tiledPotentialValue_eq_zero_of_boundary
    (U : CellGrid.Rect) [NeZero U.m] [NeZero U.n]
    (ν : ℝ) (hν : 0 < ν) (P : FiniteCell.Datum2)
    (a : Environment × GridOffset U) (x : Lattice)
    (hx : localCoordinate a.2.1 x.1 = 0 ∨
      localCoordinate a.2.2 x.2 = 0) :
    StationaryCellTrial.tiledPotentialValue R.field U ν hν P a x = 0 :=
  StationaryCellTrial.tiledPotentialValue_eq_zero_of_boundary
    R.field U ν hν P a x hx

end SameScaleFiniteRangeRealization

#print axioms ActualBandData.geometry_planarSupport
#print axioms ActualBandData.value_eq_sum
#print axioms ActualBandData.value_eq_signedField
#print axioms ActualBandData.card_components_le
#print axioms ActualBandData.abs_increment_le_one
#print axioms FiniteRangeFaceField.coeFn_streamFace_toLp
#print axioms FiniteRangeFaceField.coeFn_phaseFaceLp
#print axioms FiniteRangeFaceField.norm_streamCorrectorOne_face
#print axioms FiniteRangeFaceField.norm_streamCorrectorTwo_face
#print axioms FiniteRangeFaceField.flx1_face
#print axioms FiniteRangeFaceField.flx2_face
#print axioms SameScaleFiniteRangeRealization.coeFn_band_Lp
#print axioms SameScaleFiniteRangeRealization.coeFn_band_phaseLp
#print axioms SameScaleFiniteRangeRealization.value_translate
#print axioms SameScaleFiniteRangeRealization.finite_global_range
#print axioms SameScaleFiniteRangeRealization.norm_streamCorrectorOne_band
#print axioms SameScaleFiniteRangeRealization.norm_streamCorrectorTwo_band
#print axioms SameScaleFiniteRangeRealization.flx1_band
#print axioms SameScaleFiniteRangeRealization.flx2_band
#print axioms SameScaleFiniteRangeRealization.tiledPotentialValue_eq_zero_of_boundary

end
end ComponentBandBridge
end SquareIce
