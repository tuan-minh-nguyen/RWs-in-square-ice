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

/-- Every fair-phase atom has exactly mass one half. -/
theorem phaseLaw_singleton (σ : Phase) :
    phaseLaw {σ} = (2 : ℝ≥0∞)⁻¹ := by
  rw [phaseLaw, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton σ)]
  simp

/-- A fibrewise estimate is a conditional estimate for the explicit product
 law.  The numerator intersects the failure with the requested phase sector;
 the denominator is exactly that sector's mass. -/
theorem measure_prod_phase_compl_div_le_of_fiber
    (D : StationaryModel) (A : Set PhaseAugmented.Ω) (hA : MeasurableSet A)
    (c : ℝ≥0∞) (σ : Phase)
    (hfiber : D.π ((fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ) ≤ c) :
    (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) / (law D) (Set.univ ×ˢ {σ}) ≤ c := by
  classical
  have hsector : MeasurableSet (Set.univ ×ˢ {σ} : Set PhaseAugmented.Ω) :=
    MeasurableSet.univ.prod (MeasurableSet.singleton σ)
  have hnum : (law D) (Aᶜ ∩ (Set.univ ×ˢ {σ})) =
      D.π ((fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ) * phaseLaw {σ} := by
    rw [Measure.prod_apply_symm (hA.compl.inter hsector), lintegral_fintype]
    have hs (τ : Phase) :
        (fun ω : Environment => (ω, τ)) ⁻¹' (Aᶜ ∩ (Set.univ ×ˢ {σ})) =
          if τ = σ then (fun ω : Environment => (ω, σ)) ⁻¹' Aᶜ else ∅ := by
      ext ω
      by_cases h : τ = σ
      · subst τ
        simp
      · simp [h]
    simp_rw [hs]
    simp only [apply_ite, measure_empty]
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hτ
      simp [hτ]
    · simp
  have hden : (law D) (Set.univ ×ˢ {σ}) = phaseLaw {σ} := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [hnum, hden, phaseLaw_singleton, ENNReal.mul_div_cancel_right] <;> simp
  exact hfiber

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
