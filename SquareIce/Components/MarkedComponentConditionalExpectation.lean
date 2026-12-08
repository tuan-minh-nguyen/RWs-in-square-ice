import SquareIce.Components.FullPlaneCoherentSignLaw
import SquareIce.Components.SelectedSpinMeasurability

/-!
# Conditional expectations of marked component signs

We pass from the set-integral sign law to conditional expectations for
measurable observables of finitely many marked signs and the selected spins.
-/

open scoped BigOperators ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw

open Components InfiniteVolume ComponentNormalized CoherentE3 CoherentConsumer E3Integrity
open ComponentConditionalOrthogonality

noncomputable section

/-- The finiteness of a marked component is measurable from the selected
even spins. -/
theorem measurableSet_selectedFiniteComponent (i : OddFaceIndex) :
    MeasurableSet[selectedGeometrySigma] {ω | FiniteComponentAt i.1 ω} := by
  let f (ω : Environment) : ℝ := if FiniteComponentAt i.1 ω then 1 else 0
  have hf : Measurable f := Measurable.ite (measurableSet_finiteComponentAt i.1)
    measurable_const measurable_const
  have hfm := measurable_of_const_on_selectedField hf (fun ω η h => by
    simp only [f, finiteComponentAt_iff_of_selectedField_eq h i.1])
  have he : f ⁻¹' {1} = {ω | FiniteComponentAt i.1 ω} := by
    ext ω
    by_cases h : FiniteComponentAt i.1 ω <;> simp [f, h]
  rw [← he]
  exact hfm (measurableSet_singleton 1)

/-- The fair probability of a marked sign assignment depends measurably on
the selected spins. -/
theorem measurable_markSignFairAverage_selectedGeometry {s : Finset OddFaceIndex}
    (σ : s → Bool) : Measurable[selectedGeometrySigma] (markSignFairAverage σ) := by
  apply measurable_of_const_on_selectedField (measurable_markSignFairAverage σ)
  intro ω η hgeom
  have hgood := goodSeeds_iff_of_selectedField_eq hgeom s
  by_cases hω : GoodSeeds s ω
  · have hη := hgood.mp hω
    have hc (i : s) := (complementComponent_eq_of_selectedField_eq hgeom i.1.1).symm
    have hn : Fintype.card (physicalComponents s hω) =
        Fintype.card (physicalComponents s hη) := by
      simpa only [Fintype.card_coe] using
        congrArg Finset.card (physicalComponents_eq_of_complement_eq hω hη hc)
    simp only [markSignFairAverage, dif_pos hω, dif_pos hη, hn,
      markSignCompatible_iff_of_complement_eq hω hη σ hc]
  · simp only [markSignFairAverage, dif_neg hω, dif_neg (mt hgood.mpr hω)]

private theorem expect_markedObservable {s : Finset OddFaceIndex} {ω : Environment}
    (hgood : GoodSeeds s ω) (F : (s → Bool) → ℝ) :
    (𝔼 ε : physicalComponents s hgood → Bool, F (ε ∘ componentIndex hgood)) =
      ∑ σ : s → Bool, F σ * markSignFairAverage σ ω := by
  calc
    _ = 𝔼 ε : physicalComponents s hgood → Bool,
        ∑ σ : s → Bool, F σ * (markSignObservable σ).apply hgood ε := by
      apply Finset.expect_congr rfl
      intro ε _
      have hm (σ : s → Bool) :
          MarkSignMatch hgood σ ε ↔ ε ∘ componentIndex hgood = σ :=
        ⟨fun h => funext h, fun h i => congrFun h i⟩
      simp [markSignObservable, hm, mul_ite]
    _ = _ := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_expect, expect_markSignObservable, markSignFairAverage, dif_pos hgood]

/-- Given the selected spins, the expectation of a bounded marked
observable is its average over independent fair signs on the physical
components. -/
theorem ae_condExp_markedObservable {D : StationaryModel}
    (S : CoherentE3Input D) {s : Finset OddFaceIndex}
    (F : Environment → (s → Bool) → ℝ) (K : ℝ)
    (hF : ∀ σ, Measurable[selectedGeometrySigma] (fun ω => F ω σ))
    (hgeom : ∀ ⦃ω η⦄, selectedField ω = selectedField η → ∀ σ, F ω σ = F η σ)
    (hbound : ∀ ω σ, |F ω σ| ≤ K)
    (hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F ω (actualComponentSigns h ∘ componentIndex h) else 0) D.π) :
    D.π[(fun ω => if h : GoodSeeds s ω then
      F ω (actualComponentSigns h ∘ componentIndex h) else 0) | selectedGeometrySigma]
      =ᵐ[D.π] fun ω => if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F ω (ε ∘ componentIndex h)) else 0 := by
  let G : SelectedSignObservable s K :=
    { apply := fun {ω} h ε => F ω (ε ∘ componentIndex h)
      bounded := fun h ε => hbound _ _
      coherent := by
        intro ω η hω hη heq ε
        change F ω (ε ∘ componentIndex hω) =
          F η (transportSigns (physicalComponents_eq_of_selectedField_eq heq hω hη) ε ∘
            componentIndex hη)
        rw [hgeom heq]
        congr 1
        funext i
        exact (transportSigns_componentIndex heq hω hη ε i).symm }
  let mean : Environment → ℝ := fun ω => if h : GoodSeeds s ω then
    (𝔼 ε : physicalComponents s h → Bool, F ω (ε ∘ componentIndex h)) else 0
  have hsum (ω : Environment) : mean ω =
      ∑ σ : s → Bool, F ω σ * markSignFairAverage σ ω := by
    by_cases hg : GoodSeeds s ω
    · exact (dif_pos hg).trans (expect_markedObservable hg (F ω))
    · simp [mean, hg, markSignFairAverage]
  have hm : Measurable[selectedGeometrySigma] mean := by
    simp_rw [show mean = (fun ω => ∑ σ : s → Bool,
      F ω σ * markSignFairAverage σ ω) from funext hsum]
    exact Finset.measurable_sum _ fun σ _ =>
      (hF σ).mul (measurable_markSignFairAverage_selectedGeometry σ)
  have hmi : Integrable mean D.π := by
    have hmf := hm.mono selectedGeometrySigma_le le_rfl
    apply Integrable.of_bound hmf.aestronglyMeasurable (∑ _σ : s → Bool, K)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_markSignFairAverage_le_one σ ω) (abs_nonneg _)).trans
      (by simpa using hbound ω σ)
  apply Filter.EventuallyEq.symm
  refine ae_eq_condExp_of_forall_setIntegral_eq selectedGeometrySigma_le hint
    (fun _ _ _ => hmi.integrableOn) ?_ hm.aestronglyMeasurable
  intro A hA _
  exact (S.fair_sign_observable s K G A hA hint.integrableOn).symm

end

end SquareIce.ComponentBandBridge.CompatibleO1.FullPlaneSignLaw
