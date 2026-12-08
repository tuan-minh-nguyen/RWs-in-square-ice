import SquareIce.Components.O1ExactCrossingSourceTransfer
import SquareIce.Components.ActualStrictAnnulusInterface
import SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
import SquareIce.TorusLimit.PlanarComponentRadius

set_option autoImplicit false
set_option warningAsError true

/-!
# Unpinned continuous circuits at the normalized discrete interface

The common `UnpinnedDKKLM.SourceInput` keeps DKKLM's real-centre, real-radius
source statistics before height pinning.  This module supplies the missing
circuit dictionary between its continuous nested-circuit defect and the actual
integer-radius Jordan event.  The full polygon support implies the exact
strict-inner/closed-outer lattice support `(⌊r⌋₊ + 1, ⌊R⌋₊)`.  The same two
polygons carry the enclosure and nesting proofs; no replacement circuit is
chosen and no probability estimate is assumed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open SquareIce Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.Analysis.O1ActualUniformDKKLMCircuitRealization
open SquareIce.TorusLimit.DKKLMAuxiliary

noncomputable section

/-- Full real-annulus support of an actual signed polygon gives the exact
integer `CircuitInAnnulus` support.  The inner real square is open in DKKLM's
convention, hence the literal `⌊r⌋₊ + 1`; the outer square is closed. -/
theorem circuitInAnnulus_floor_add_one_floor_of_polygon_boundary_subset
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {sign : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h sign γ)
    (hbound : (agreementCircuitPolygon C).boundary ⊆
      realSquareAnnulus (Pick.toReal seed) r R) :
    CircuitInAnnulus seed (⌊r⌋₊ + 1) ⌊R⌋₊ γ := by
  rw [circuitInAnnulus_floor_add_one_floor_iff hr hR]
  intro z hz
  have hzreal : Pick.toReal z ∈ realSquareAnnulus (Pick.toReal seed) r R := by
    apply hbound
    exact toReal_mem_agreementCircuitPolygon_boundary_of_mem C hz
  rw [toReal_mem_realSquareAnnulus_iff] at hzreal
  exact ⟨hzreal.2, hzreal.1⟩

/-- A continuous source nested pair is literally a Jordan nested pair on the
normalized discrete interface.  The signs, lists, polygon interiors and
nesting relation are preserved. -/
theorem nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    {outerSign innerSign : ℤ}
    (H : continuousNestedCircuit h (Pick.toReal seed) r R outerSign innerSign) :
    Nonempty (JordanNestedSignedCircuits h seed (⌊r⌋₊ + 1) ⌊R⌋₊
      outerSign innerSign) := by
  obtain ⟨γ, δ, hγ, hδ, O, I, hOann, hIann, _hdisjoint, hseed, hnested⟩ := H
  exact ⟨{
    outer := γ
    inner := δ
    outer_ann := circuitInAnnulus_floor_add_one_floor_of_polygon_boundary_subset
      hr hR O hOann
    inner_ann := circuitInAnnulus_floor_add_one_floor_of_polygon_boundary_subset
      hr hR I hIann
    outer_signed := O
    inner_signed := I
    inner_inside := hseed
    nested := hnested }⟩

/-- Failure of the actual two-orientation integer event is a positive
continuous-counter defect at an integer centre. -/
theorem twoOrientation_compl_subset_continuousK
    (seed : Lattice) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hshift : r + 1 ≤ R - 1) :
    (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ⊆
      {ω : Environment | 1 ≤ actualContinuousK ω (Pick.toReal seed) r R hshift} := by
  intro ω hω
  change 1 ≤ actualContinuousK ω (Pick.toReal seed) r R hshift
  by_contra hn
  have hzero : actualContinuousK ω (Pick.toReal seed) r R hshift = 0 := by omega
  have hc := (actualContinuousK_eq_zero_iff ω (Pick.toReal seed) hshift).mp hzero
  have hJ := nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit
    hr hR hc.1
  exact hω (Or.inl hJ)

/-- The two-orientation first-defect estimate follows directly from the two
source-orientation fields of the existing common unpinned source record. -/
theorem measure_twoOrientationNestedCircuit_compl_le_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height)
    (seed : Lattice) {r R : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  have hr0 : 0 ≤ r := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hshift : r + 1 ≤ R - 1 := by linarith
  calc
    D.π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        D.π {ω | 1 ≤ actualContinuousK ω (Pick.toReal seed) r R hshift} :=
      measure_mono (twoOrientation_compl_subset_continuousK seed hr0 hR0 hshift)
    _ ≤ 2 * ENNReal.ofReal (Real.rpow (r / R) (S.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      measure_actualContinuousK_quadratic_tail
        S.arrows_aemeasurable S.map_arrows height S.heightRep_even
        (Pick.toReal seed) hshift 1 S.beta
        (S.arm_plus (Pick.toReal seed) R r 1 hr hrR hshift)
        (S.arm_minus (Pick.toReal seed) R r 1 hr hrR hshift)
    _ = ENNReal.ofReal (2 * (r / R) ^ S.beta) := by norm_num

/-- The planar-radius event in Lemma 3.5 is contained in the first-defect
event for the real annulus with radii `4` and `L / 8`. -/
theorem planarComponentRadiusGt_subset_firstDefect (seed : Lattice)
    {L : ℝ} (hL : 64 ≤ L) (hshift : (4 : ℝ) + 1 ≤ L / 8 - 1) :
    {ω : Environment | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ⊆
      {ω : Environment | 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift} := by
  intro ω hbad
  change 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift
  by_contra! hno
  have hzero : actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift = 0 := by omega
  have hc := (actualContinuousK_eq_zero_iff ω (Pick.toReal seed) hshift).mp hzero
  obtain ⟨A⟩ := nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit
    (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ L / 8) hc.1
  have hfill := filledPlanarComponent_subset_closedBall_of_surroundingAgreementCircuit
    A.inner_signed A.inner_ann A.inner_inside
  have hbounded := Metric.isBounded_closedBall.subset ((subset_filledPlanarRegion _).trans hfill)
  have hdiam := Metric.diam_le_of_subset_closedBall (Nat.cast_nonneg _) hfill
  have hfloor : (⌊L / 8⌋₊ : ℝ) ≤ L / 8 := Nat.floor_le (by linarith)
  exact hbad.elim (fun h => h hbounded) (fun h => by linarith)

/-- Lemma 3.5 from the first-defect bound of Proposition 3.4, with the radius
of the actual planar fill and the prefactor `2 * 32 ^ β`. -/
theorem measure_planarComponentRadiusGt_le_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    D.π {ω | PlanarComponentRadiusGt (normalizedHeight ω) seed L} ≤
      ENNReal.ofReal (2 * (32 / L) ^ S.beta) := by
  have hshift : (4 : ℝ) + 1 ≤ L / 8 - 1 := by linarith
  have htail := (toCrossingArmTails S).quadratic_arm_tail seed (L / 8) 4 1
    (by norm_num) (by linarith)
  simp only [toCrossingArmTails_K_valid S _ seed hshift, Nat.cast_one, one_pow, mul_one] at htail
  calc
    _ ≤ D.π {ω | 1 ≤ actualContinuousK ω (Pick.toReal seed) 4 (L / 8) hshift} :=
      measure_mono (planarComponentRadiusGt_subset_firstDefect seed hL hshift)
    _ ≤ ENNReal.ofReal (2 * (4 / (L / 8)) ^ S.beta) := htail
    _ = _ := by rw [div_div_eq_mul_div]; norm_num

/-- Zero of the packaged continuous counter traps the actual component at the
prescribed real scale. -/
theorem actualRadiusCircuitInterface_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) :
    ActualRadiusCircuitInterface D (toCrossingArmTails S) := by
  intro ω seed L hL hzero
  have hshift : (4 : ℝ) + 1 ≤ L / 8 - 1 := by linarith
  rw [toCrossingArmTails_K_valid S ω seed hshift] at hzero
  have hc := (actualContinuousK_eq_zero_iff ω (Pick.toReal seed) hshift).mp hzero
  obtain ⟨A⟩ := nonempty_jordanNestedSignedCircuits_of_continuousNestedCircuit
    (by norm_num : (0 : ℝ) ≤ 4) (by linarith : (0 : ℝ) ≤ L / 8) hc.1
  have hsep : CircuitSeparates (normalizedHeight ω) seed A.inner ⌊L / 8⌋₊ :=
    circuitSeparates_of_mem_boundedComplementInterior
      A.inner_signed A.inner_ann A.inner_inside
  exact componentRadiusTop_le_of_circuitSeparates hL hsep

/-- The common unpinned source therefore supplies the existing explicit
component-radius tail for its own continuous `K` field. -/
theorem componentRadiusTop_tail_of_source
    {Ω : Type*} [MeasurableSpace Ω] {D : StationaryModel} {μ : Measure Ω}
    {arrows : Ω → Environment} {height : Ω → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (seed : Lattice) {L : ℝ} (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ S.beta) * L ^ (-S.beta)) := by
  exact componentRadiusTop_tail_of_crossingArmTails D (toCrossingArmTails S)
    (actualRadiusCircuitInterface_of_source S) seed L hL

end

end SquareIce.UnpinnedDKKLM
