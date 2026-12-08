import SquareIce.InfiniteVolume.PhaseConditioning
import SquareIce.Components.O1UnpinnedFirstDefectClient
import SquareIce.Components.PhaseSwitchedActualBand

set_option autoImplicit false
set_option warningAsError true

/-!
# Fixed-phase conditional normalized first defect

The phase-augmented law is the explicit product `D.π.prod phaseLaw`.  Since
both phase atoms have mass `1/2`, a bound on an arrow fibre is literally its
conditional probability bound.  Stationarity supplies the required bound for
an arbitrarily translated two-orientation normalized circuit.  No conditional
DKKLM input, sign-reversing symmetry, or source construction is introduced.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory Set Classical

namespace SquareIce.UnpinnedDKKLM

open SquareIce Components InfiniteVolume TorusLimit ComponentBandBridge
open SquareIce.InfiniteVolume.PhaseAugmented

noncomputable section

/-- Stationarity transports the normalized two-orientation first-defect tail
 to every lattice translate, with no parity or sign restriction. -/
theorem measure_translated_twoOrientation_compl_le_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (z seed : Lattice)
    {r R : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π {ω | SquareIce.translate z ω ∈
      actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊}ᶜ ≤
        ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  have hmeasure : D.π {ω | SquareIce.translate z ω ∈
      actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊}ᶜ =
      D.π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ := by
    rw [show {ω | SquareIce.translate z ω ∈
      actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊}ᶜ =
        SquareIce.translate z ⁻¹'
          (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ by rfl]
    exact (D.stationary z).measure_preimage
      (measurableSet_actualTwoOrientationNestedCircuitEvent seed _ _).compl.nullMeasurableSet
  rw [hmeasure]
  exact measure_twoOrientationNestedCircuit_compl_le_of_source S seed hr hrR

/-- The literal phase-translated two-orientation circuit.  On phase `σ`, the
 circuit is centred at `seed - phaseAnchor σ`; translating the environment by
 `phaseAnchor σ` moves its centre back to `seed`. -/
def phaseTranslatedTwoOrientationCircuitEvent (seed : Lattice) (r R : ℕ) :
    Set PhaseAugmented.Ω :=
  {x | SquareIce.translate (phaseAnchor x.2) x.1 ∈
    actualTwoOrientationNestedCircuitEvent (seed - phaseAnchor x.2) r R}

/-- Joint measurability follows by decomposing the finite phase space into its
 two measurable arrow fibres. -/
theorem measurableSet_phaseTranslatedTwoOrientationCircuitEvent
    (seed : Lattice) (r R : ℕ) :
    MeasurableSet (phaseTranslatedTwoOrientationCircuitEvent seed r R) := by
  let G (σ : Phase) := actualTwoOrientationNestedCircuitEvent
    (seed - phaseAnchor σ) r R
  have hdecomp : phaseTranslatedTwoOrientationCircuitEvent seed r R =
      ⋃ σ : Phase, (SquareIce.translate (phaseAnchor σ) ⁻¹' G σ) ×ˢ {σ} := by
    ext x
    simp only [phaseTranslatedTwoOrientationCircuitEvent, Set.mem_ofPred_eq,
      Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    change SquareIce.translate (phaseAnchor x.2) x.1 ∈ G x.2 ↔ _
    constructor
    · intro hx
      exact ⟨x.2, hx, rfl⟩
    · rintro ⟨σ, hx, rfl⟩
      exact hx
  rw [hdecomp]
  apply MeasurableSet.iUnion
  intro σ
  exact ((measurableSet_actualTwoOrientationNestedCircuitEvent
    (seed - phaseAnchor σ) r R).preimage
      (InfiniteVolume.measurable_translate (phaseAnchor σ))).prod
        (MeasurableSet.singleton σ)

/-- The arrow fibre of the joint event is exactly the corresponding translated
 normalized circuit, with its two signs and annulus parameters unchanged. -/
theorem preimage_phaseTranslatedTwoOrientationCircuitEvent_compl
    (seed : Lattice) (r R : ℕ) (σ : Phase) :
    (fun ω : Environment => (ω, σ)) ⁻¹'
      (phaseTranslatedTwoOrientationCircuitEvent seed r R)ᶜ =
    {ω | SquareIce.translate (phaseAnchor σ) ω ∈
      actualTwoOrientationNestedCircuitEvent (seed - phaseAnchor σ) r R}ᶜ := by
  rfl

/-- **Conditional normalized first-defect estimate on every fair-phase fibre.**
 The event has inside support `⌊r⌋₊+1`, outer support `⌊R⌋₊`, and the union of
 both sign orientations. -/
theorem measure_phaseConditional_twoOrientation_compl_le_of_source
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : SourceInput D μ arrows height) (σ : Phase) (seed : Lattice)
    {r R : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    let A := phaseTranslatedTwoOrientationCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊
    (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) / (law D) (Set.univ ×ˢ {σ}) ≤
      ENNReal.ofReal (2 * (r / R) ^ S.beta) := by
  dsimp only
  apply measure_prod_phase_compl_div_le_of_fiber D _
    (measurableSet_phaseTranslatedTwoOrientationCircuitEvent seed _ _)
  rw [preimage_phaseTranslatedTwoOrientationCircuitEvent_compl]
  exact measure_translated_twoOrientation_compl_le_of_source
    S (phaseAnchor σ) (seed - phaseAnchor σ) hr hrR

end

end SquareIce.UnpinnedDKKLM
