/-
Copyright 2026 Square Ice formalisation contributors

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import SquareIce.Analysis.FullPlaneBandCylinderSource
import SquareIce.TorusLimit.CylinderUniquenessTransfer

/-!
# A finite band cylinder for the original physical source

Wave 67 used positive measure of the singleton containing a globally periodic
band environment. This module supplies a genuinely local replacement. It lists
all arrows read by `directSkewDrift` and constructs the clopen finite arrow
cylinder agreeing with the band on exactly those coordinates. Every environment
in this cylinder has direct skew horizontal drift one.

The nonzero direct-drift event exactly characterizes nonvanishing of the `L²`
skew drift. Thus an explicit `IsOpenPosMeasure` hypothesis gives positivity of
the finite band cylinder and the existing original-source response at large
mass. The support hypothesis is not proved for an arbitrary stationary law; an
intended DKKLM/Gibbs instantiation remains separate. This module neither asserts
nor uses positive mass of the Wave 67 singleton, and proves no small-mass
logarithmic response window.
-/

open ComplexConjugate InnerProductSpace RCLike MeasureTheory
open scoped ComplexConjugate InnerProduct BigOperators ENNReal

noncomputable section

namespace SquareIce.Analysis.FullPlaneLocalBandSource

open SquareIce SquareIce.Environment SquareIce.Environment.Torus
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
open SquareIce.TorusLimit SquareIce.Analysis
open SquareIce.Analysis.DissipativeSkewPair
open SquareIce.Analysis.ReversibleSourceLargeMass
open SquareIce.EnvironmentCompact

private lemma continuous_arrowComplex_aux (i : Axis) (x : Lattice) :
    Continuous (fun ω : Environment => (arrow i ω x : ℂ)) :=
  Int.cast_continuous.comp (continuous_arrow i x)

private lemma continuous_arrowReal_aux (i : Axis) (x : Lattice) :
    Continuous (fun ω : Environment => (arrow i ω x : ℝ)) :=
  Int.cast_continuous.comp (continuous_arrow i x)

private lemma continuous_drift_aux (i : Axis) : Continuous (drift i) := by
  exact ((continuous_arrowComplex_aux i 0).add
    (continuous_arrowComplex_aux i (-InfiniteVolume.step i))).div_const 2

private lemma continuous_iceArrowCoefficient_aux (k : Fin 4) :
    Continuous (fun ω : Environment => iceArrowCoefficient ω k) := by
  fin_cases k
  · simpa [iceArrowCoefficient] using (continuous_arrowReal_aux 0 0).div_const 2
  · simpa [iceArrowCoefficient] using
      ((continuous_arrowReal_aux 0 (-InfiniteVolume.step 0)).neg).div_const 2
  · simpa [iceArrowCoefficient] using (continuous_arrowReal_aux 1 0).div_const 2
  · simpa [iceArrowCoefficient] using
      ((continuous_arrowReal_aux 1 (-InfiniteVolume.step 1)).neg).div_const 2

/-- The finite-range skew drift is continuous in the actual cylinder topology. -/
theorem continuous_directSkewDrift (i : Axis) : Continuous (directSkewDrift i) := by
  unfold directSkewDrift
  apply continuous_finsetSum
  intro k hk
  apply Continuous.mul
  · exact Complex.continuous_ofReal.comp (continuous_iceArrowCoefficient_aux k)
  · exact ((continuous_drift_aux i).comp
      (continuous_translate (iceNeighborStep k))).sub (continuous_drift_aux i)

/-- In particular the direct skew drift is cylinder-measurable. -/
theorem measurable_directSkewDrift (i : Axis) : Measurable (directSkewDrift i) :=
  (continuous_directSkewDrift i).measurable

/-- Environments with nonzero direct skew drift form an open event. -/
theorem isOpen_directSkewDrift_ne_zero (i : Axis) :
    IsOpen {ω : Environment | directSkewDrift i ω ≠ 0} := by
  exact isOpen_ne_fun (continuous_directSkewDrift i) continuous_const

/-- Positive measure of the nonzero direct-drift event forces the corresponding
physical `L²` skew vector to be nonzero. -/
theorem skewPart_phi_ne_zero_of_directSkewDrift_pos
    (D : StationaryModel) (i : Axis)
    (hpos : 0 < D.π {ω | directSkewDrift i ω ≠ 0}) :
    D.skewPart (D.phi i) ≠ 0 := by
  intro hzero
  have hs : D.skewPart (D.phi i) =ᵐ[D.π] (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 D.π
  have hae : directSkewDrift i =ᵐ[D.π] 0 :=
    (coeFn_skewPart_phi D i).symm.trans hs
  change ∀ᵐ ω ∂D.π, directSkewDrift i ω = 0 at hae
  rw [ae_iff] at hae
  exact (ne_of_gt hpos) hae

private lemma directSkewDrift_ae_zero_of_skewPart_phi_eq_zero_aux
    (D : StationaryModel) (i : Axis)
    (hzero : D.skewPart (D.phi i) = 0) :
    directSkewDrift i =ᵐ[D.π] 0 := by
  have hs : D.skewPart (D.phi i) =ᵐ[D.π] (fun _ => (0 : ℂ)) := by
    rw [hzero]
    exact Lp.coeFn_zero ℂ 2 D.π
  exact (coeFn_skewPart_phi D i).symm.trans hs

private lemma directSkewDrift_pos_of_skewPart_phi_ne_zero_aux
    (D : StationaryModel) (i : Axis)
    (hne : D.skewPart (D.phi i) ≠ 0) :
    0 < D.π {ω | directSkewDrift i ω ≠ 0} := by
  by_contra hnot
  have hnull : D.π {ω | directSkewDrift i ω ≠ 0} = 0 := by
    exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)
  apply hne
  rw [Lp.eq_zero_iff_ae_eq_zero]
  apply (coeFn_skewPart_phi D i).trans
  change ∀ᵐ ω ∂D.π, directSkewDrift i ω = 0
  rw [ae_iff]
  exact hnull

/-- Exact event-level characterization of nonvanishing physical skew drift. -/
theorem skewPart_phi_ne_zero_iff_directSkewDrift_pos
    (D : StationaryModel) (i : Axis) :
    D.skewPart (D.phi i) ≠ 0 ↔ 0 < D.π {ω | directSkewDrift i ω ≠ 0} :=
  ⟨directSkewDrift_pos_of_skewPart_phi_ne_zero_aux D i,
    skewPart_phi_ne_zero_of_directSkewDrift_pos D i⟩

/-- Every arrow coordinate read by `directSkewDrift`. The second arrow of a
translated drift is stored as `-eᵢ + z`, exactly as in root translation. -/
def directSkewCoordinates (i : Axis) : Finset (Axis × Lattice) :=
  {((0 : Axis), (0 : Lattice)), (0, -InfiniteVolume.step 0),
      (1, 0), (1, -InfiniteVolume.step 1),
      (i, 0), (i, -InfiniteVolume.step i)} ∪
    Finset.univ.biUnion (fun k : Fin 4 =>
      {(i, iceNeighborStep k), (i, -InfiniteVolume.step i + iceNeighborStep k)})

/-- Agreement on all listed coordinates determines the whole direct drift. -/
theorem directSkewDrift_eq_of_agree (i : Axis) (ω η : Environment)
    (h : ∀ q ∈ directSkewCoordinates i,
      arrow q.1 ω q.2 = arrow q.1 η q.2) :
    directSkewDrift i ω = directSkewDrift i η := by
  have h00 : arrow 0 ω 0 = arrow 0 η 0 :=
    h (0, 0) (by simp [directSkewCoordinates])
  have h0m : arrow 0 ω (-InfiniteVolume.step 0) =
      arrow 0 η (-InfiniteVolume.step 0) :=
    h (0, -InfiniteVolume.step 0) (by simp [directSkewCoordinates])
  have h10 : arrow 1 ω 0 = arrow 1 η 0 :=
    h (1, 0) (by simp [directSkewCoordinates])
  have h1m : arrow 1 ω (-InfiniteVolume.step 1) =
      arrow 1 η (-InfiniteVolume.step 1) :=
    h (1, -InfiniteVolume.step 1) (by simp [directSkewCoordinates])
  have hbase : drift i ω = drift i η := by
    unfold drift
    rw [h (i, 0) (by simp [directSkewCoordinates]),
      h (i, -InfiniteVolume.step i) (by simp [directSkewCoordinates])]
  unfold directSkewDrift
  apply Finset.sum_congr rfl
  intro k hk
  have hk0 : (i, iceNeighborStep k) ∈ directSkewCoordinates i := by
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩
  have hk1 : (i, -InfiniteVolume.step i + iceNeighborStep k) ∈
      directSkewCoordinates i := by
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, by simp⟩
  have htrans :
      drift i (translate (iceNeighborStep k) ω) =
        drift i (translate (iceNeighborStep k) η) := by
    unfold drift
    simp only [arrow_translate, zero_add]
    rw [h (i, iceNeighborStep k) hk0,
      h (i, -InfiniteVolume.step i + iceNeighborStep k) hk1]
  have hcoeff : iceArrowCoefficient ω k = iceArrowCoefficient η k := by
    fin_cases k
    · change (arrow 0 ω 0 : ℝ) / 2 = (arrow 0 η 0 : ℝ) / 2
      rw [h00]
    · change (-(arrow 0 ω (-InfiniteVolume.step 0) : ℝ)) / 2 =
        (-(arrow 0 η (-InfiniteVolume.step 0) : ℝ)) / 2
      rw [h0m]
    · change (arrow 1 ω 0 : ℝ) / 2 = (arrow 1 η 0 : ℝ) / 2
      rw [h10]
    · change (-(arrow 1 ω (-InfiniteVolume.step 1) : ℝ)) / 2 =
        (-(arrow 1 η (-InfiniteVolume.step 1) : ℝ)) / 2
      rw [h1m]
  rw [hcoeff, hbase, htrans]

/-- Environments agreeing with `η` on every arrow read by the direct skew drift. -/
def directSkewCylinder (i : Axis) (η : Environment) : Set Environment :=
  {ω | ∀ q ∈ directSkewCoordinates i,
    arrow q.1 ω q.2 = arrow q.1 η q.2}

/-- This exact-coordinate cylinder belongs to the root finite-arrow pi-system. -/
theorem directSkewCylinder_mem_finiteArrowCylinders
    (i : Axis) (η : Environment) :
    directSkewCylinder i η ∈ finiteArrowCylinders := by
  let s := directSkewCoordinates i
  let a : (↥s → ℤ) := fun q => arrow q.1.1 η q.1.2
  have hmem : (cylinder s ({a} : Set (↥s → ℤ)) :
      Set ((Axis × Lattice) → ℤ)) ∈
      measurableCylinders (fun _ : Axis × Lattice => ℤ) := by
    apply cylinder_mem_measurableCylinders
    exact MeasurableSet.of_discrete
  refine ⟨cylinder s ({a} : Set (↥s → ℤ)), hmem, ?_⟩
  ext ω
  simp only [Set.mem_preimage, mem_cylinder, directSkewCylinder,
    directSkewCoordinates, s, a, Set.mem_ofPred_eq]
  constructor
  · intro h x hx
    exact congrFun h ⟨x, hx⟩
  · intro h
    funext x
    exact h x.1 x.2

/-- Every direct-skew finite cylinder is clopen in the cylinder topology. -/
theorem isClopen_directSkewCylinder (i : Axis) (η : Environment) :
    IsClopen (directSkewCylinder i η) :=
  isClopen_of_mem_finiteArrowCylinders
    (directSkewCylinder_mem_finiteArrowCylinders i η)

private lemma directSkewDrift_eq_on_directSkewCylinder_aux
    {i : Axis} {η ω : Environment} (hω : ω ∈ directSkewCylinder i η) :
    directSkewDrift i ω = directSkewDrift i η :=
  directSkewDrift_eq_of_agree i ω η hω

/-- The finite band cylinder, with no constraint outside the finite arrow patch. -/
def bandSkewCylinder : Set Environment :=
  directSkewCylinder 0 (periodicLift bandEnvironment)

/-- The finite band cylinder is clopen. -/
theorem isClopen_bandSkewCylinder : IsClopen bandSkewCylinder :=
  isClopen_directSkewCylinder 0 (periodicLift bandEnvironment)

private lemma bandEnvironment_mem_bandSkewCylinder_aux :
    periodicLift bandEnvironment ∈ bandSkewCylinder := by
  intro q hq
  rfl

/-- Agreement with the band on the finite patch forces direct skew drift one. -/
theorem directSkewDrift_eq_one_of_mem_bandSkewCylinder {ω : Environment}
    (hω : ω ∈ bandSkewCylinder) :
    directSkewDrift 0 ω = 1 := by
  exact (directSkewDrift_eq_on_directSkewCylinder_aux hω).trans
    directSkewDrift_bandEnvironment

/-- Every environment in the band cylinder has nonzero direct skew drift. -/
theorem bandSkewCylinder_subset_directSkewEvent :
    bandSkewCylinder ⊆ {ω : Environment | directSkewDrift 0 ω ≠ 0} := by
  intro ω hω
  change directSkewDrift 0 ω ≠ 0
  rw [directSkewDrift_eq_one_of_mem_bandSkewCylinder hω]
  exact one_ne_zero

/-- The periodic band witnesses nonemptiness of the finite cylinder. -/
theorem bandSkewCylinder_nonempty : bandSkewCylinder.Nonempty :=
  ⟨periodicLift bandEnvironment, bandEnvironment_mem_bandSkewCylinder_aux⟩

/-- Open-support positivity gives positive mass to the finite band cylinder,
not to a singleton. -/
theorem bandSkewCylinder_pos_of_openPos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] : 0 < D.π bandSkewCylinder :=
  isClopen_bandSkewCylinder.2.measure_pos D.π bandSkewCylinder_nonempty

/-- The finite band-cylinder event has positive mass inside the nonzero-drift event. -/
theorem band_skewEvent_pos_of_openPos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] :
    0 < D.π {ω | directSkewDrift 0 ω ≠ 0} :=
  (bandSkewCylinder_pos_of_openPos D).trans_le
    (measure_mono bandSkewCylinder_subset_directSkewEvent)

/-- The original horizontal physical drift has nonzero skew part under open support. -/
theorem skewPart_phi_zero_ne_zero_of_openPos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] :
    D.skewPart (D.phi 0) ≠ 0 :=
  skewPart_phi_ne_zero_of_directSkewDrift_pos D 0
    (band_skewEvent_pos_of_openPos D)

/-- The original horizontal physical forcing itself is nonzero. -/
theorem phi_zero_ne_zero_of_openPos (D : StationaryModel)
    [D.π.IsOpenPosMeasure] :
    D.phi 0 ≠ 0 := by
  intro hzero
  apply skewPart_phi_zero_ne_zero_of_openPos D
  rw [hzero, map_zero]

/-- The original reversible-minimizer source is nonzero past the native threshold. -/
theorem original_reversibleSource_ne_zero_of_large_mass_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    D.skewPart
      ((D.dissipativeSkewPair.hEquiv hlambda).symm (D.phi 0)) ≠ 0 := by
  exact skew_reversibleMinimizer_ne_zero_of_large_mass
    D.dissipativeSkewPair (D.phi 0)
    (skewPart_phi_zero_ne_zero_of_openPos D) hlambda hlarge

/-- The original physical forcing has positive dual-skew energy past that threshold. -/
theorem original_dualSkewEnergy_pos_of_large_mass_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    0 < D.dissipativeSkewPair.dualSkewEnergy hlambda (D.phi 0) := by
  exact (D.dissipativeSkewPair.dualSkewEnergy_pos_iff_skew_reversibleMinimizer_ne_zero
    hlambda (D.phi 0)).2
    (original_reversibleSource_ne_zero_of_large_mass_of_openPos D hlambda hlarge)

/-- The normalized original physical response amplitude is positive at large mass. -/
theorem original_responseAmplitude_pos_of_large_mass_of_openPos
    (D : StationaryModel) [D.π.IsOpenPosMeasure]
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hlarge : skewSourceLargeMassThreshold
      D.dissipativeSkewPair (D.phi 0) ≤ lambda) :
    0 < 2 * D.dissipativeSkewPair.hMinusEnergy hlambda (D.phi 0) /
      D.massiveResponse hlambda (D.phi 0) - 1 := by
  exact D.dualEnergy_responseAmplitude_pos_of_dualSkewEnergy_pos hlambda
    (phi_zero_ne_zero_of_openPos D)
    (original_dualSkewEnergy_pos_of_large_mass_of_openPos D hlambda hlarge)

end SquareIce.Analysis.FullPlaneLocalBandSource
