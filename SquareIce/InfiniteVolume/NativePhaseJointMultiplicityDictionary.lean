/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.SaturatedBands.FairCelener
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionary

/-!
# Multiplicity fidelity between fair band cells and native normalized cutoffs

The fair finite-cell packages evaluate `AEActualBandData.value`.  The native
`CumulativeCutoffDictionary` instead uses the one-copy `normalizedValue`.
On a seed-saturated component the former contains one copy per odd mark,
whereas the latter divides each marked summand by the component cardinality.
This file records that conversion without identifying the two fields.

At cutoff zero, the cumulative phase field is a single dyadic band.  Under an
explicit unit-multiplicity hypothesis on precisely the active marked data in
the translated phase cell, the literal augmented fair cell data equals the
cell restriction of that native normalized cutoff.  The same hypothesis gives
an exact zero-boundary local-potential identity.  No `FiniteRangeFaceField`,
global unit multiplicity, or equality at a positive cutoff is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CelisoReversal.AEPhaseResponse
open SquareIce.CelisoDuality.AEChangingCellResidual
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing
open SquareIce.CelisoDuality.AESaturatedFairPhysical
open SquareIce.CelisoDuality.AESaturatedFairCelener
open SquareIce.CelisoReflection.AEObservableResponse
open SquareIce.CelisoReflection.GridTranspose
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- One active marked summand is its one-copy normalized summand multiplied by
exactly the marked multiplicity of the same physical component. -/
theorem saturatedSummand_eq_multiplicity_mul_normalizedSummand_of_mem_components
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {x : Lattice} {ω : Environment} {i : ι}
    (hi : i ∈ B.components x ω) :
    AEActualBandData.saturatedSummand ⟨B.seed i, B.oddSeed i⟩ x ω =
      (componentMultiplicity (normalizedHeight ω) (B.seed i) : ℝ) *
        normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω := by
  obtain ⟨hC, _hp, _hl, _hu⟩ := B.mem_components.mp hi
  have hmpos : 0 < componentMultiplicity (normalizedHeight ω) (B.seed i) :=
    componentMultiplicity_pos hC
  have hm : (componentMultiplicity (normalizedHeight ω) (B.seed i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmpos)
  unfold normalizedSummand
  rw [← mul_assoc, mul_inv_cancel₀ hm, one_mul]

/-- The raw marked-band value is the sum of the multiplicity-weighted
one-copy summands.  No seed saturation or finiteness outside the active
components is required. -/
theorem value_eq_sum_multiplicity_mul_normalizedSummand
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    B.value x ω = ∑ i ∈ B.components x ω,
      (componentMultiplicity (normalizedHeight ω) (B.seed i) : ℝ) *
        normalizedSummand ⟨B.seed i, B.oddSeed i⟩ x ω := by
  unfold AEActualBandData.value
  apply Finset.sum_congr rfl
  intro i hi
  exact saturatedSummand_eq_multiplicity_mul_normalizedSummand_of_mem_components B hi

/-- Conversely, the one-copy value is obtained by dividing every active raw
summand by its own multiplicity. -/
theorem normalizedValue_eq_sum_inv_multiplicity_mul_valueSummand
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (x : Lattice) (ω : Environment) :
    AEActualBandData.normalizedValue B x ω = ∑ i ∈ B.components x ω,
      (componentMultiplicity (normalizedHeight ω) (B.seed i) : ℝ)⁻¹ *
        ((oddSpin (normalizedHeight ω) (B.seed i) : ℝ) *
          (componentPotentialOrZero (normalizedHeight ω) (B.seed i) x : ℝ)) := by
  unfold AEActualBandData.normalizedValue normalizedSummand
    AEActualBandData.saturatedSummand
  rfl

/-- Radius at most one forces a finite marked component to be a singleton. -/
theorem componentMultiplicity_eq_one_of_dualRadius_le_one
    {ω : Environment} {seed : Lattice} (hseed : OddFace seed)
    (hC : FiniteComponentAt seed ω)
    (hr : dualRadius (normalizedHeight ω) seed hC ≤ 1) :
    componentMultiplicity (normalizedHeight ω) seed = 1 := by
  have hs : complementComponent (normalizedHeight ω) seed = {seed} := by
    apply Set.Subset.antisymm
    · intro v hv
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hgt := SingletonComponent.one_lt_dualRadius_of_mem_ne hseed hC hv hne
      linarith
    · intro v hv
      rw [Set.mem_singleton_iff] at hv
      subst v
      exact seed_mem_complementComponent _ _
  unfold componentMultiplicity
  rw [hs]
  simp

/-- Every active component in native dyadic level zero has unit marked
multiplicity.  Its upper radius bound, not an extra geometric assumption,
forces the singleton conclusion. -/
theorem componentMultiplicity_eq_one_of_isActiveAt_dyadic_zero
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (hactive : (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i x ω) :
    componentMultiplicity (normalizedHeight ω)
      ((AEActualBandData.dyadicBand D hfinite 0).seed i) = 1 := by
  obtain ⟨hC, _hp, _hl, hu⟩ := hactive
  apply componentMultiplicity_eq_one_of_dualRadius_le_one i.2 hC
  change dualRadius (normalizedHeight ω) i.1 hC ≤ 2 * dyadicScale 0 at hu
  rw [dyadicScale_zero] at hu
  norm_num at hu ⊢
  exact hu

/-- The exact local condition permitting a raw fair-band value to be replaced
by its native one-copy normalization. -/
theorem value_eq_normalizedValue_of_unitMultiplicity_on_active
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {x : Lattice} {ω : Environment}
    (hunit : ∀ i, B.IsActiveAt i x ω →
      componentMultiplicity (normalizedHeight ω) (B.seed i) = 1) :
    B.value x ω = AEActualBandData.normalizedValue B x ω := by
  rw [value_eq_sum_multiplicity_mul_normalizedSummand]
  unfold AEActualBandData.normalizedValue
  apply Finset.sum_congr rfl
  intro i hi
  rw [hunit i (B.mem_components.mp hi)]
  norm_num

/-- Phase anchoring changes both values in the same way.  The multiplicity
hypothesis is evaluated after the same environment translation and face
shift as the two fields; it is not a phase-zero global assumption. -/
theorem phaseValue_eq_normalizedPhaseValue_of_unitMultiplicity_on_active
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (σ : Phase) {x : Lattice} {ω : Environment}
    (hunit : ∀ i, B.IsActiveAt i (x - phaseAnchor σ) (translate (phaseAnchor σ) ω) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor σ) ω))
        (B.seed i) = 1) :
    B.phaseValue σ x ω = normalizedPhaseValue B σ x ω := by
  unfold AEActualBandData.phaseValue normalizedPhaseValue
  exact value_eq_normalizedValue_of_unitMultiplicity_on_active B hunit

/-- Under the pointwise translated active-data hypothesis, the literal fair
phase-cell data is the cell restriction of the one-copy normalized field. -/
theorem phaseCellFaceData_eq_normalized_of_unitMultiplicity_on_active
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (σ : Phase) (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment)
    (hunit : ∀ y : Lattice, ∀ i,
      B.IsActiveAt i (y - phaseAnchor σ) (translate (phaseAnchor σ) ω) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor σ) ω))
        (B.seed i) = 1) :
    phaseCellFaceData B σ U θ x ω =
      cellFaceData U θ x (fun y => normalizedPhaseValue B σ y ω) := by
  unfold phaseCellFaceData cellFaceData
  funext f
  apply phaseValue_eq_normalizedPhaseValue_of_unitMultiplicity_on_active
  intro i hi
  exact hunit _ i hi

/-- The same statement on the actual phase-augmented environment and uniform
offset, retaining the original environment and phase coordinates. -/
theorem augmentedPhaseCellFaceData_eq_normalized_of_unitMultiplicity_on_active
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (hunit : ∀ y : Lattice, ∀ i,
      B.IsActiveAt i (y - phaseAnchor a.1.2) (translate (phaseAnchor a.1.2) a.1.1) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor a.1.2) a.1.1))
        (B.seed i) = 1) :
    augmentedPhaseCellFaceData B U a x =
      cellFaceData U a.2 x (fun y => normalizedPhaseValue B a.1.2 y a.1.1) := by
  exact phaseCellFaceData_eq_normalized_of_unitMultiplicity_on_active
    B a.1.2 U a.2 x a.1.1 hunit

/-- Cutoff zero of the native cumulative phase field is exactly the zeroth
literal dyadic band, with no raw-band substitution. -/
theorem cumulativeNormalizedPhaseField_zero_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (ω : Environment) (x : Lattice) :
    (cumulativeNormalizedPhaseField D hfinite 0).toFun σ ω x =
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite 0) σ x ω := by
  change (∑ n ∈ Finset.range (0 + 1), normalizedPhaseValue
    (AEActualBandData.dyadicBand D hfinite n) σ x ω) = _
  simp

/-- **Minimal level-zero phase-joint dictionary.**  With unit multiplicity on
exactly the translated active data, the augmented fair cell observable is the
cell restriction of the literal native cumulative normalized cutoff zero. -/
theorem augmentedPhaseCellFaceData_eq_cumulative_zero_of_unitMultiplicity_on_active
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (hunit : ∀ y : Lattice, ∀ i,
      (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i
        (y - phaseAnchor a.1.2) (translate (phaseAnchor a.1.2) a.1.1) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor a.1.2) a.1.1))
        ((AEActualBandData.dyadicBand D hfinite 0).seed i) = 1) :
    augmentedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite 0) U a x =
      cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y) := by
  rw [augmentedPhaseCellFaceData_eq_normalized_of_unitMultiplicity_on_active
    (AEActualBandData.dyadicBand D hfinite 0) U a x hunit]
  unfold cellFaceData
  funext f
  exact (cumulativeNormalizedPhaseField_zero_apply D hfinite a.1.2 a.1.1 _).symm

/-- The same equality for the literal `FiniteRangeMap` used by fair `celener`. -/
theorem augmentedPhaseJointCellDataMap_zero_eq_cumulative_of_unitMultiplicity_on_active
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (hunit : ∀ y : Lattice, ∀ i,
      (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i
        (y - phaseAnchor a.1.2) (translate (phaseAnchor a.1.2) a.1.1) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor a.1.2) a.1.1))
        ((AEActualBandData.dyadicBand D hfinite 0).seed i) = 1) :
    (augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0) U x).toFun a =
      cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y) :=
  augmentedPhaseCellFaceData_eq_cumulative_zero_of_unitMultiplicity_on_active
    D hfinite U a x hunit

/-- Consequently the actual zero-boundary potential is preserved.  The
zero-boundary solver, datum and cell weight are unchanged; only the proved
input-data equality is rewritten. -/
theorem localPotential_augmented_zero_eq_cumulative_of_unitMultiplicity_on_active
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hunit : ∀ y : Lattice, ∀ i,
      (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i
        (y - phaseAnchor a.1.2) (translate (phaseAnchor a.1.2) a.1.1) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor a.1.2) a.1.1))
        ((AEActualBandData.dyadicBand D hfinite 0).seed i) = 1) :
    localPotential U ν hν
        ((augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0)
          U x).toFun a) P =
      localPotential U ν hν (cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y)) P := by
  rw [augmentedPhaseJointCellDataMap_zero_eq_cumulative_of_unitMultiplicity_on_active
    D hfinite U a x hunit]

/-- The Dirichlet-gradient statistic inherits exactly the same dictionary;
no radius or Poincaré factor is introduced by this algebraic transport. -/
theorem dirichletGradient_augmented_zero_eq_cumulative_of_unitMultiplicity_on_active
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2)
    (hunit : ∀ y : Lattice, ∀ i,
      (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i
        (y - phaseAnchor a.1.2) (translate (phaseAnchor a.1.2) a.1.1) →
      componentMultiplicity (normalizedHeight (translate (phaseAnchor a.1.2) a.1.1))
        ((AEActualBandData.dyadicBand D hfinite 0).seed i) = 1) :
    Rect.dirichletGradient U (localPotential U ν hν
        ((augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0)
          U x).toFun a) P) =
      Rect.dirichletGradient U (localPotential U ν hν
        (cellFaceData U a.2 x (fun y =>
          (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y)) P) := by
  rw [localPotential_augmented_zero_eq_cumulative_of_unitMultiplicity_on_active
    D hfinite U a x ν hν P hunit]

/-- No extra multiplicity hypothesis is needed at native dyadic level zero:
raw and one-copy values are identical on every environment and face. -/
theorem value_dyadic_zero_eq_normalizedValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (x : Lattice) (ω : Environment) :
    (AEActualBandData.dyadicBand D hfinite 0).value x ω =
      AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0) x ω :=
  value_eq_normalizedValue_of_unitMultiplicity_on_active _
    (fun _i hi => componentMultiplicity_eq_one_of_isActiveAt_dyadic_zero D hfinite hi)

/-- The same unconditional raw/normalized identity after either checkerboard
phase anchor. -/
theorem phaseValue_dyadic_zero_eq_normalizedPhaseValue
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (σ : Phase) (x : Lattice) (ω : Environment) :
    (AEActualBandData.dyadicBand D hfinite 0).phaseValue σ x ω =
      normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite 0) σ x ω := by
  unfold AEActualBandData.phaseValue normalizedPhaseValue
  exact value_dyadic_zero_eq_normalizedValue D hfinite _ _

/-- The complete augmented fair cell data at level zero needs no auxiliary
multiplicity input. -/
theorem augmentedPhaseCellFaceData_eq_cumulative_zero
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) :
    augmentedPhaseCellFaceData (AEActualBandData.dyadicBand D hfinite 0) U a x =
      cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y) :=
  augmentedPhaseCellFaceData_eq_cumulative_zero_of_unitMultiplicity_on_active
    D hfinite U a x (fun _y _i hi =>
      componentMultiplicity_eq_one_of_isActiveAt_dyadic_zero D hfinite hi)

/-- Unconditional map-level form of the level-zero dictionary on the exact
fair `celener` data map. -/
theorem augmentedPhaseJointCellDataMap_zero_eq_cumulative
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice) :
    (augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0)
      U x).toFun a =
      cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y) :=
  augmentedPhaseCellFaceData_eq_cumulative_zero D hfinite U a x

/-- The literal zero-boundary potential of the fair level-zero band is the
potential of the native cumulative normalized field. -/
theorem localPotential_augmented_zero_eq_cumulative
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (a : Ω × GridOffset U) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    localPotential U ν hν
        ((augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0)
          U x).toFun a) P =
      localPotential U ν hν (cellFaceData U a.2 x (fun y =>
        (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y)) P := by
  rw [augmentedPhaseJointCellDataMap_zero_eq_cumulative D hfinite U a x]

/-- Equality of second moments of the zero-boundary Dirichlet gradient on any
carrier measure, with no integrability or finite-range-field hypothesis. -/
theorem integral_dirichletGradient_augmented_zero_eq_cumulative
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (U : Rect) (μ : Measure (Ω × GridOffset U)) (x : Lattice)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        ((augmentedPhaseJointCellDataMap (AEActualBandData.dyadicBand D hfinite 0)
          U x).toFun a) P)‖ ^ 2 ∂μ) =
      ∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (cellFaceData U a.2 x (fun y =>
          (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y)) P)‖ ^ 2 ∂μ := by
  apply integral_congr_ae
  exact ae_of_all _ (fun a => by
    dsimp only
    rw [localPotential_augmented_zero_eq_cumulative D hfinite U a x ν hν P])

/-- **Fair `celener` on the literal native cumulative level-zero cell.**  The
left side is the actual zero-boundary potential of the cumulative normalized
field, on `(law D).prod(offsetLaw U)`.  The only numerical input is the fair
single-band defect upper bound; its value is not identified with spectral
variance and no later-cutoff statement is made. -/
theorem abs_nativeCumulativeZeroGradientMoment_sub_celiso_le
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving SquareIce.CelisoReflection.reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    {N : ℕ} (hN : 0 < N) (ν : ℝ) (hν : 0 < ν)
    (hd1 : fairDefect
      (AEActualBandData.dyadicBand D hfinite 0) hN ν hν ≤ 1) (i : Fin 2) :
    let B := AEActualBandData.dyadicBand D hfinite 0
    let s := fairSbar B hN ν hν
    let d := fairDefect B hN ν hν
    let p := ![e0, e1] i
    let P := FiniteCell.pair p (s • p)
    let U := squareRect N hN
    |ν * (∫ a, ‖Rect.dirichletGradient U (localPotential U ν hν
        (cellFaceData U a.2 0 (fun y =>
          (cumulativeNormalizedPhaseField D hfinite 0).toFun a.1.2 a.1.1 y)) P)‖ ^ 2
        ∂(law D).prod (offsetLaw U)) - (s - ν)| ≤ s * Real.sqrt d := by
  dsimp only
  let B := AEActualBandData.dyadicBand D hfinite 0
  let s := fairSbar B hN ν hν
  let d := fairDefect B hN ν hν
  let p := ![e0, e1] i
  let P : Datum2 := FiniteCell.pair p (s • p)
  let U := squareRect N hN
  have h := abs_fairCellGradientMoment_sub_celiso_le
    B (AEActualBandData.saturated_isSeedSaturated D (dyadicScale 0) hfinite)
    hreflect htrans hrev hN ν hν hd1 i
  dsimp only at h
  unfold cellGradientMoment at h
  rw [integral_dirichletGradient_augmented_zero_eq_cumulative
    D hfinite U ((law D).prod (offsetLaw U)) 0 ν hν P] at h
  exact h

/-- Increasing the native cutoff adds the new dyadic band; it does not replace
or rename the previous one.  A one-band fair-cell theorem can therefore be
used at a later cutoff only after accounting for this additional field. -/
theorem cumulativeNormalizedPhaseField_succ_apply
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (σ : Phase) (ω : Environment) (x : Lattice) :
    (cumulativeNormalizedPhaseField D hfinite (N + 1)).toFun σ ω x =
      (cumulativeNormalizedPhaseField D hfinite N).toFun σ ω x +
        normalizedPhaseValue (AEActualBandData.dyadicBand D hfinite (N + 1)) σ x ω := by
  change (∑ n ∈ Finset.range (N + 1 + 1), normalizedPhaseValue
      (AEActualBandData.dyadicBand D hfinite n) σ x ω) = _
  conv_lhs => rw [Finset.sum_range_succ]
  rfl

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseJointFidelity
