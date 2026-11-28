import SquareIce.Components.NativeJointComponentDLR

/-!
# Coherent signs from flips restricted to finite marked components

The global native flip constructor asks every bounded-component flip to
preserve the whole environment measure. The coherent observable tested at a
finite set `s` of marks is supported on `GoodSeeds s`. This module proves that
invariance of each native flip on just that restriction is enough for the same
fair-sign identity. The finite words therefore act on a subprobability measure;
no normalization of the restriction and no global flip invariance is needed.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR

open CoherentE3 CoherentConsumer E3Integrity NativeBoundedComponentDLR
open NativeJointComponentDLR

noncomputable section

/-- The marked finite-component event is Borel measurable. -/
theorem measurableSet_goodSeeds (s : Finset OddFaceIndex) :
    MeasurableSet {ω : Environment | GoodSeeds s ω} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [GoodSeeds]
  | @insert i s hi ih =>
    rw [show {ω : Environment | GoodSeeds (insert i s) ω} =
        {ω | FiniteComponentAt i.1 ω} ∩ {ω | GoodSeeds s ω} by
      ext ω
      simp [GoodSeeds]]
    exact (measurableSet_finiteComponentAt i.1).inter ih

/-- Fair conditional signs from native flips preserving only the restriction
to the finite marked-component event being tested. -/
theorem fair_sign_observable_of_goodSeeds_native_flips {D : StationaryModel}
    (s : Finset OddFaceIndex)
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        (D.π.restrict {ω : Environment | GoodSeeds s ω})
        (D.π.restrict {ω : Environment | GoodSeeds s ω}))
    (K : ℝ) (F : SelectedSignObservable s K)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hactual : Integrable (actualSelectedSignObservable F) (D.π.restrict A)) :
    Integrable (fairSelectedSignObservable F) (D.π.restrict A) ∧
      (∫ ω in A, actualSelectedSignObservable F ω ∂D.π) =
        ∫ ω in A, fairSelectedSignObservable F ω ∂D.π := by
  classical
  let ν : Measure Environment := D.π.restrict {ω : Environment | GoodSeeds s ω}
  have hflipν : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) ν ν := by
    simpa only [ν] using hflip
  have hAamb : MeasurableSet A := selectedGeometrySigma_le A hA
  have hνA : ν.restrict A = D.π.restrict (A ∩ {ω : Environment | GoodSeeds s ω}) := by
    dsimp only [ν]
    exact Measure.restrict_restrict hAamb
  have hactual' : Integrable (actualSelectedSignObservable F) (ν.restrict A) := by
    rw [hνA]
    exact (show IntegrableOn (actualSelectedSignObservable F) A D.π from hactual).mono_set
      Set.inter_subset_left
  let f : (s → Bool) → Environment → ℝ := fun b ω =>
    A.indicator (actualSelectedSignObservable F)
      (nativeWordEquiv hflipν b (Finset.univ : Finset s).toList ω)
  have hbase : Integrable (A.indicator (actualSelectedSignObservable F)) ν :=
    (integrable_indicator_iff hAamb).mpr hactual'
  have hf (b : s → Bool) : Integrable (f b) ν := by
    exact (measurePreserving_nativeWordEquiv hflipν b
      (Finset.univ : Finset s).toList).integrable_comp_emb
        (nativeWordEquiv hflipν b (Finset.univ : Finset s).toList).measurableEmbedding |>.mpr hbase
  have havg : (fun ω => 𝔼 b : s → Bool, f b ω) =
      A.indicator (fairSelectedSignObservable F) := by
    funext ω
    exact expect_indicator_actualSelectedSignObservable_nativeWord hflipν F hA
  have hfair : Integrable (A.indicator (fairSelectedSignObservable F)) ν := by
    rw [← havg]
    exact integrable_expect f hf
  have hfair' : Integrable (fairSelectedSignObservable F) (ν.restrict A) :=
    (integrable_indicator_iff hAamb).mp hfair
  have heq : (∫ ω in A, actualSelectedSignObservable F ω ∂ν) =
      ∫ ω in A, fairSelectedSignObservable F ω ∂ν := by
    rw [← integral_indicator hAamb, ← integral_indicator hAamb]
    calc
      (∫ ω, A.indicator (actualSelectedSignObservable F) ω ∂ν) =
          𝔼 _b : s → Bool,
            ∫ ω, A.indicator (actualSelectedSignObservable F) ω ∂ν := by simp
      _ = 𝔼 b : s → Bool, ∫ ω, f b ω ∂ν := by
        apply Finset.expect_congr rfl
        intro b _hb
        exact ((measurePreserving_nativeWordEquiv hflipν b
          (Finset.univ : Finset s).toList).integral_comp'
            (f := nativeWordEquiv hflipν b (Finset.univ : Finset s).toList)
            (A.indicator (actualSelectedSignObservable F))).symm
      _ = ∫ ω, (𝔼 b : s → Bool, f b ω) ∂ν := (integral_expect ν f hf).symm
      _ = ∫ ω, A.indicator (fairSelectedSignObservable F) ω ∂ν := by rw [havg]
  have hzero_actual {ω : Environment} (hω : ¬ GoodSeeds s ω) :
      actualSelectedSignObservable F ω = 0 := dif_neg hω
  have hzero_fair {ω : Environment} (hω : ¬ GoodSeeds s ω) :
      fairSelectedSignObservable F ω = 0 := dif_neg hω
  have hfairCut : Integrable (fairSelectedSignObservable F)
      (D.π.restrict (A ∩ {ω : Environment | GoodSeeds s ω})) := by
    rwa [← hνA]
  refine ⟨(show IntegrableOn (fairSelectedSignObservable F)
      (A ∩ {ω : Environment | GoodSeeds s ω}) D.π from hfairCut).of_forall_sdiff_eq_zero
    hAamb (fun ω hω => hzero_fair (fun hg => hω.2 ⟨hω.1, hg⟩)), ?_⟩
  have hcutActual :
      (∫ ω in A, actualSelectedSignObservable F ω ∂D.π) =
        ∫ ω in A ∩ {ω : Environment | GoodSeeds s ω},
          actualSelectedSignObservable F ω ∂D.π := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAamb Set.inter_subset_left
    intro ω hω
    exact hzero_actual (fun hg => hω.2 ⟨hω.1, hg⟩)
  have hcutFair :
      (∫ ω in A, fairSelectedSignObservable F ω ∂D.π) =
        ∫ ω in A ∩ {ω : Environment | GoodSeeds s ω},
          fairSelectedSignObservable F ω ∂D.π := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hAamb Set.inter_subset_left
    intro ω hω
    exact hzero_fair (fun hg => hω.2 ⟨hω.1, hg⟩)
  rw [hνA] at heq
  exact hcutActual.trans (heq.trans hcutFair.symm)

/-- The repaired coherent E3 interface needs only the finite-cylinder restricted
native flip laws, not their unavailable all-environment strengthening. -/
theorem coherentE3Input_of_goodSeeds_native_flips (D : StationaryModel)
    (hflip : ∀ (s : Finset OddFaceIndex) (i : OddFaceIndex),
      MeasurePreserving (boundedComponentFlip i.1 i.2)
        (D.π.restrict {ω : Environment | GoodSeeds s ω})
        (D.π.restrict {ω : Environment | GoodSeeds s ω})) :
    CoherentE3Input D where
  fair_sign_observable s K F _A hA hactual := by
    change Integrable (actualSelectedSignObservable F) (D.π.restrict _A) at hactual
    have h := fair_sign_observable_of_goodSeeds_native_flips s (hflip s) K F hA hactual
    exact h.2

/-- A global native flip law restricts to each marked finite-component event. -/
theorem measurePreserving_restrict_goodSeeds_of_global {D : StationaryModel}
    (hflip : ∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π)
    (s : Finset OddFaceIndex) (i : OddFaceIndex) :
    MeasurePreserving (boundedComponentFlip i.1 i.2)
      (D.π.restrict {ω : Environment | GoodSeeds s ω})
      (D.π.restrict {ω : Environment | GoodSeeds s ω}) := by
  have h := (hflip i).restrict_preimage (measurableSet_goodSeeds s)
  have hpre : boundedComponentFlip i.1 i.2 ⁻¹' {ω : Environment | GoodSeeds s ω} =
      {ω : Environment | GoodSeeds s ω} := by
    ext ω
    change GoodSeeds s (boundedComponentFlip i.1 i.2 ω) ↔ GoodSeeds s ω
    exact goodSeeds_iff_of_selectedField_eq
      (selectedField_boundedComponentFlip i.1 i.2 ω) s
  rwa [hpre] at h

end

end SquareIce.ComponentBandBridge.CompatibleO1.RestrictedGoodSeedsDLR
