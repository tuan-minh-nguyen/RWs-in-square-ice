import SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
import SquareIce.Components.ActualStrictAnnulusInterface

set_option warningAsError true

/-! Unelaborated candidate. Transfer the source first-defect tail from
the unpinned spin ensemble. Only the invariant union is used on the
normalized arrow law; no cyclic-arm equality or pinned sign symmetry. -/

open scoped ENNReal
open MeasureTheory Set Classical
namespace SquareIce

open Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.Analysis.O2NativeCelwideFixedRatioProbability
open ComponentBandBridge.O1O3ProtectiveBatch
open ComponentBandBridge.ComponentNormalized.ProtectiveTail

noncomputable section

/-- Reanchoring preserves the two circuit lists and their Jordan geometry.
The signs change together. -/
def JordanNestedSignedCircuits.reanchorBoth
    {h : Lattice → ℤ} {seed : Lattice} {r R : ℕ}
    {κ τ a : ℤ} (C : JordanNestedSignedCircuits h seed r R κ τ) (he : Even a) :
    JordanNestedSignedCircuits (fun z => h z - a) seed r R
      (signPow (a/2)*κ) (signPow (a/2)*τ) where
  outer := C.outer
  inner := C.inner
  outer_ann := C.outer_ann
  inner_ann := C.inner_ann
  outer_signed := signedAgreementCircuit_sub_even_scaled he C.outer_signed
  inner_signed := signedAgreementCircuit_sub_even_scaled he C.inner_signed
  inner_inside := by
    simpa only [agreementCircuitPolygon, signedCircuitPolygon] using C.inner_inside
  nested := by
    simpa only [agreementCircuitPolygon, signedCircuitPolygon] using C.nested

theorem mem_actualTwoOrientation_of_unpinned_nested
    {ω : Environment} {h : Lattice → ℤ}
    (hh : HeightRep ω h) (he : Even (h 0))
    {seed : Lattice} {r R : ℕ}
    (C : JordanNestedAlternatingCircuits h seed r R) :
    ω ∈ actualTwoOrientationNestedCircuitEvent seed r R := by
  unfold actualTwoOrientationNestedCircuitEvent actualNestedSignedCircuitEvent
  change Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed r R 1 (-1)) ∨
    Nonempty (JordanNestedSignedCircuits (normalizedHeight ω) seed r R (-1) 1)
  rw [normalizedHeight_eq_sub_origin hh]
  rcases signPow_eq_or (h 0/2) with hs | hs
  · exact Or.inl ⟨by simpa [hs] using C.toSigned.reanchorBoth he⟩
  · exact Or.inr ⟨by simpa [hs] using C.toSigned.reanchorBoth he⟩

/-- Actual two-orientation failure is bounded by the single source
first-defect event. The source can use one prescribed orientation. -/
theorem measure_twoOrientation_compl_le_unpinned_firstDefect
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) (r R : ℕ) :
    π (actualTwoOrientationNestedCircuitEvent seed r R)ᶜ ≤
      μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits (height s) seed r R)} := by
  rw [← hπ, Measure.map_apply_of_aemeasurable harrows
    (measurableSet_actualTwoOrientationNestedCircuitEvent seed r R).compl]
  apply measure_mono_ae
  filter_upwards [hheight] with s hs hbad
  intro hC
  obtain ⟨C⟩ := hC
  exact hbad (mem_actualTwoOrientation_of_unpinned_nested hs.1 hs.2 C)

/-- The strict-annulus probability needed in prop:arrow.local.realization
is the first-defect specialization of the cited source tail, transported
before any phase conditioning. -/
theorem measure_strictTwoOrientation_compl_le_unpinned_armTail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {π : Measure Environment} {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (seed : Lattice) (r R β : ℝ)
    (hsource : μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits
      (height s) seed (⌊r⌋₊+1) ⌊R⌋₊)} ≤
        ENNReal.ofReal (2*(r/R)^β)) :
    π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊+1) ⌊R⌋₊)ᶜ ≤
      ENNReal.ofReal (2*(r/R)^β) :=
  (measure_twoOrientation_compl_le_unpinned_firstDefect
    harrows hπ height hheight seed _ _).trans hsource

/-- The same source estimate controls the actual band protection
using the already verified carrier-path geometry. -/
theorem measure_protective_compl_le_unpinned_firstDefect
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    {a x y : Lattice} {R r : ℝ} (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1+4*(⌊R⌋₊ : ℝ) ≤ B.scale)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {arrows : Ω → Environment}
    (harrows : AEMeasurable arrows μ) (hπ : Measure.map arrows μ = D.π)
    (height : Ω → Lattice → ℤ)
    (hheight : ∀ᵐ s ∂μ, HeightRep (arrows s) (height s) ∧ Even (height s 0))
    (β : ℝ) (hsource : μ {s | ¬ Nonempty (JordanNestedAlternatingCircuits
      (height s) a (⌊r⌋₊+1) ⌊R⌋₊)} ≤ ENNReal.ofReal (2*(r/R)^β)) :
    D.π {ω | ShellConstantBetween B x y ω}ᶜ ≤ ENNReal.ofReal (2*(r/R)^β) := by
  apply measure_protective_compl_le_of_twoOrientation_failure
    B S hinner (Nat.lt_succ_self _) houter hroot hp hscale
  exact measure_strictTwoOrientation_compl_le_unpinned_armTail
    harrows hπ height hheight a r R β hsource

end
end SquareIce
