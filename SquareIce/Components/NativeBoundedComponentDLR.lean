import SquareIce.Components.CoherentE3Consumer
import SquareIce.Components.SignLaw

/-!
# Native bounded-component flips and their DLR transport

The actual normalized full-plane component reversal is extended by the identity
on infinite components. This file proves its native selected-field and sign
identities, and derives a one-component conditional symmetry from measure
invariance. Measure invariance of the flip is retained as a premise: no Gibbs
or full-plane limit theorem is supplied here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR

open CoherentE3 CoherentConsumer E3Integrity

noncomputable section

/-- Reverse the actual bounded component at `seed`; do nothing if it is
unbounded. This is a full-plane operation, not a periodized torus reversal. -/
noncomputable def boundedComponentFlip (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) : Environment :=
  if hC : FiniteComponentAt seed ω then
    environmentComponentFlip ω hseed hC
  else ω

/-- The native bounded-component flip fixes the complete selected field. -/
theorem selectedField_boundedComponentFlip (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) :
    selectedField (boundedComponentFlip seed hseed ω) = selectedField ω := by
  unfold boundedComponentFlip
  split_ifs with hC
  · exact selectedField_environmentComponentFlip ω hseed hC
  · rfl

/-- Every complementary component, finite or not, is unchanged by the native
flip. -/
theorem complementComponent_boundedComponentFlip (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) (other : Lattice) :
    complementComponent (normalizedHeight (boundedComponentFlip seed hseed ω)) other =
      complementComponent (normalizedHeight ω) other := by
  apply complementComponent_eq_of_selectedField_eq
  exact selectedField_boundedComponentFlip seed hseed ω

/-- Finiteness at any seed is invariant under the flip. -/
theorem finiteComponentAt_boundedComponentFlip_iff (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) (other : Lattice) :
    FiniteComponentAt other (boundedComponentFlip seed hseed ω) ↔
      FiniteComponentAt other ω := by
  change (complementComponent
    (normalizedHeight (boundedComponentFlip seed hseed ω)) other).Finite ↔
    (complementComponent (normalizedHeight ω) other).Finite
  rw [complementComponent_boundedComponentFlip]

/-- Every selected-geometry event is literally invariant under the flip. -/
theorem mem_boundedComponentFlip_iff {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) :
    boundedComponentFlip seed hseed ω ∈ A ↔ ω ∈ A :=
  mem_of_selectedField_eq hA (selectedField_boundedComponentFlip seed hseed ω)

/-- The flipped configuration has the same normalized component at the flipped
seed, with its finiteness proof recomputed. -/
theorem normalizedHeight_boundedComponentFlip_of_finite (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) (hC : FiniteComponentAt seed ω) :
    normalizedHeight (boundedComponentFlip seed hseed ω) =
      componentFlip (normalizedHeight ω) seed hC := by
  rw [boundedComponentFlip, dif_pos hC]
  exact normalizedHeight_environmentComponentFlip ω hseed hC

/-- The flip is an involution on the whole environment space, including the
identity branch on infinite components. -/
theorem boundedComponentFlip_boundedComponentFlip (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) :
    boundedComponentFlip seed hseed (boundedComponentFlip seed hseed ω) = ω := by
  by_cases hC : FiniteComponentAt seed ω
  · have hC' : FiniteComponentAt seed (boundedComponentFlip seed hseed ω) :=
      (finiteComponentAt_boundedComponentFlip_iff seed hseed ω seed).mpr hC
    have heq : boundedComponentFlip seed hseed ω =
        environmentComponentFlip ω hseed hC := by
      rw [boundedComponentFlip, dif_pos hC]
    have hC'' : FiniteComponentAt seed (environmentComponentFlip ω hseed hC) := by
      rwa [← heq]
    rw [heq, boundedComponentFlip, dif_pos hC'']
    exact environmentComponentFlip_environmentComponentFlip ω hseed hC
      (finite_complementComponentFlip (normalizedHeight_zero ω)
        (normalizedHeight_oneLipschitz ω) hseed hC)
  · have heq : boundedComponentFlip seed hseed ω = ω := by
      rw [boundedComponentFlip, dif_neg hC]
    rw [heq, boundedComponentFlip, dif_neg hC]

/-- Opposite spin at the flipped seed is reversed exactly on the bounded
branch. -/
theorem oddSpin_boundedComponentFlip_seed (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) :
    oddSpin (normalizedHeight (boundedComponentFlip seed hseed ω)) seed =
      if FiniteComponentAt seed ω then -oddSpin (normalizedHeight ω) seed
      else oddSpin (normalizedHeight ω) seed := by
  by_cases hC : FiniteComponentAt seed ω
  · rw [if_pos hC, normalizedHeight_boundedComponentFlip_of_finite seed hseed ω hC]
    exact oddSpin_componentFlip_seed (normalizedHeight_zero ω)
      (normalizedHeight_oneLipschitz ω) hseed hC
  · rw [if_neg hC, boundedComponentFlip, dif_neg hC]


/-- The Boolean representative of the actual opposite spin at one seed. -/
def nativeOddSign (seed : Lattice) (ω : Environment) : Bool :=
  HeightEnsemble.spinBool (oddSpin (normalizedHeight ω) seed)

/-- On the bounded branch, the native flip negates this Boolean sign. -/
theorem nativeOddSign_boundedComponentFlip (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) :
    nativeOddSign seed (boundedComponentFlip seed hseed ω) =
      if FiniteComponentAt seed ω then !(nativeOddSign seed ω)
      else nativeOddSign seed ω := by
  unfold nativeOddSign
  rw [oddSpin_boundedComponentFlip_seed]
  split_ifs with hC
  · exact HeightEnsemble.spinBool_neg (oddSpin_eq_or (normalizedHeight ω) seed)
  · rfl

/-- A one-component observable evaluated at the actual sign, with its honest
zero extension on the infinite-component branch. -/
def oneSignActual (F : Environment → Bool → ℝ) (seed : Lattice)
    (ω : Environment) : ℝ :=
  if FiniteComponentAt seed ω then F ω (nativeOddSign seed ω) else 0

/-- The same coefficient evaluated at the flipped sign. -/
def oneSignFlipped (F : Environment → Bool → ℝ) (seed : Lattice)
    (ω : Environment) : ℝ :=
  if FiniteComponentAt seed ω then F ω (!(nativeOddSign seed ω)) else 0

/-- The exact fair two-point average of a one-component coefficient. -/
def oneSignFair (F : Environment → Bool → ℝ) (seed : Lattice)
    (ω : Environment) : ℝ :=
  if FiniteComponentAt seed ω then (F ω false + F ω true) / 2 else 0

/-- Selected-geometry invariance of a one-sign coefficient. -/
def OneSignCoherent (F : Environment → Bool → ℝ) : Prop :=
  ∀ {ω η : Environment}, selectedField ω = selectedField η → ∀ ε, F ω ε = F η ε

/-- A selected-field-coherent coefficient is fixed by the native flip. -/
theorem oneSignCoherent_boundedComponentFlip {F : Environment → Bool → ℝ}
    (hF : OneSignCoherent F) (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) (ε : Bool) :
    F (boundedComponentFlip seed hseed ω) ε = F ω ε :=
  hF (selectedField_boundedComponentFlip seed hseed ω) ε

/-- After the native flip, the actual one-sign observable is exactly the
flipped-sign observable on every selected event. -/
theorem indicator_oneSignActual_boundedComponentFlip {F : Environment → Bool → ℝ}
    (hF : OneSignCoherent F) {A : Set Environment}
    (hA : MeasurableSet[selectedGeometrySigma] A) (seed : Lattice)
    (hseed : OddFace seed) (ω : Environment) :
    A.indicator (oneSignActual F seed) (boundedComponentFlip seed hseed ω) =
      A.indicator (oneSignFlipped F seed) ω := by
  by_cases hωA : ω ∈ A
  · have hflipA : boundedComponentFlip seed hseed ω ∈ A :=
      (mem_boundedComponentFlip_iff hA seed hseed ω).mpr hωA
    simp only [Set.indicator_of_mem hωA, Set.indicator_of_mem hflipA]
    by_cases hC : FiniteComponentAt seed ω
    · have hC' : FiniteComponentAt seed (boundedComponentFlip seed hseed ω) :=
        (finiteComponentAt_boundedComponentFlip_iff seed hseed ω seed).mpr hC
      simp only [oneSignActual, oneSignFlipped, if_pos hC',
        oneSignCoherent_boundedComponentFlip hF,
        nativeOddSign_boundedComponentFlip, if_pos hC]
    · have hC' : ¬ FiniteComponentAt seed (boundedComponentFlip seed hseed ω) := by
        rw [finiteComponentAt_boundedComponentFlip_iff]
        exact hC
      simp only [oneSignActual, oneSignFlipped, if_neg hC, if_neg hC']
  · have hflipA : boundedComponentFlip seed hseed ω ∉ A := by
      rw [mem_boundedComponentFlip_iff hA]
      exact hωA
    simp [Set.indicator, hωA, hflipA]

/-- The actual and flipped one-sign values average to the exact fair value. -/
theorem indicator_oneSign_average {F : Environment → Bool → ℝ}
    {A : Set Environment} (seed : Lattice) (ω : Environment) :
    A.indicator (oneSignFair F seed) ω =
      (A.indicator (oneSignActual F seed) ω +
        A.indicator (oneSignFlipped F seed) ω) / 2 := by
  by_cases hωA : ω ∈ A
  · simp only [Set.indicator_of_mem hωA]
    by_cases hC : FiniteComponentAt seed ω
    · simp only [oneSignActual, oneSignFlipped, oneSignFair, if_pos hC]
      cases nativeOddSign seed ω
      · simp
      · simp; ring
    · simp [oneSignActual, oneSignFlipped, oneSignFair, hC]
  · simp [Set.indicator, hωA]

/-- **One-component DLR transport.** If the native bounded-component flip
preserves `μ`, every selected-field-coherent one-sign coefficient has the
exact fair two-point conditional integral on every selected-geometry event.
The fair side is integrable from the supplied actual-side integrability;
neither integral is a default-zero artifact. -/
theorem integrable_oneSignFair_and_integral {μ : Measure Environment}
    {F : Environment → Bool → ℝ} (hF : OneSignCoherent F)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (seed : Lattice) (hseed : OddFace seed)
    (hflip : MeasurePreserving (boundedComponentFlip seed hseed) μ μ)
    (hactual : Integrable (oneSignActual F seed) (μ.restrict A)) :
    Integrable (oneSignFair F seed) (μ.restrict A) ∧
      (∫ ω in A, oneSignActual F seed ω ∂μ) =
        ∫ ω in A, oneSignFair F seed ω ∂μ := by
  have hAamb : MeasurableSet A := selectedGeometrySigma_le A hA
  let e : Environment ≃ᵐ Environment := MeasurableEquiv.ofInvolutive
    (boundedComponentFlip seed hseed)
    (boundedComponentFlip_boundedComponentFlip seed hseed) hflip.measurable
  have hf : Integrable (A.indicator (oneSignActual F seed)) μ :=
    (integrable_indicator_iff hAamb).mpr hactual
  have hfcomp : Integrable
      (fun ω => A.indicator (oneSignActual F seed)
        (boundedComponentFlip seed hseed ω)) μ := by
    exact (hflip.integrable_comp_emb e.measurableEmbedding).mpr hf
  have hf' : Integrable (A.indicator (oneSignFlipped F seed)) μ := by
    apply hfcomp.congr
    filter_upwards [] with ω
    exact indicator_oneSignActual_boundedComponentFlip hF hA seed hseed ω
  have hfair : Integrable (A.indicator (oneSignFair F seed)) μ := by
    apply ((hf.add hf').div_const 2).congr
    filter_upwards [] with ω
    exact (indicator_oneSign_average (F := F) (A := A) seed ω).symm
  refine ⟨(integrable_indicator_iff hAamb).mp hfair, ?_⟩
  rw [← integral_indicator hAamb, ← integral_indicator hAamb]
  have hcomp := hflip.integral_comp' (f := e) (A.indicator (oneSignActual F seed))
  have heq : (∫ ω, A.indicator (oneSignFlipped F seed) ω ∂μ) =
      ∫ ω, A.indicator (oneSignActual F seed) ω ∂μ := by
    calc
      _ = ∫ ω, A.indicator (oneSignActual F seed)
          (boundedComponentFlip seed hseed ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (indicator_oneSignActual_boundedComponentFlip hF hA seed hseed ω).symm
      _ = _ := hcomp
  calc
    (∫ ω, A.indicator (oneSignActual F seed) ω ∂μ) =
        ((∫ ω, A.indicator (oneSignActual F seed) ω ∂μ) +
          ∫ ω, A.indicator (oneSignFlipped F seed) ω ∂μ) / 2 := by rw [heq]; ring
    _ = ∫ ω, (A.indicator (oneSignActual F seed) ω +
          A.indicator (oneSignFlipped F seed) ω) / 2 ∂μ := by
      rw [integral_div, integral_add hf hf']
    _ = ∫ ω, A.indicator (oneSignFair F seed) ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      exact (indicator_oneSign_average (F := F) (A := A) seed ω).symm


/-! ### The exact coherent-E3 clause on a singleton marked cylinder -/

/-- A singleton mark is good exactly when its own physical component is
bounded. -/
theorem goodSeeds_singleton_iff (i : OddFaceIndex) (ω : Environment) :
    GoodSeeds {i} ω ↔ FiniteComponentAt i.1 ω := by
  simp [GoodSeeds]

/-- The varying physical-component partition of one mark has exactly one
 element, namely that mark's component. -/
theorem physicalComponents_singleton (i : OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds {i} ω) :
    physicalComponents {i} hgood = {physicalComponent hgood ⟨i, by simp⟩} := by
  unfold physicalComponents
  rw [show ({i} : Finset OddFaceIndex).attach = {⟨i, by simp⟩} by
    ext j
    simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    exact Finset.mem_singleton.mp j.2]
  simp

/-- In particular its sign coordinates form a subsingleton type. -/
theorem subsingleton_physicalComponents_singleton (i : OddFaceIndex)
    {ω : Environment} (hgood : GoodSeeds {i} ω) :
    Subsingleton (physicalComponents {i} hgood) := by
  rw [physicalComponents_singleton i hgood]
  infer_instance

/-- Boolean sign vectors on a singleton index have the ordinary fair two-point
 average, with no independent-seed assumption. -/
theorem expect_constant_signs {P : Type*} [DecidableEq P] [Fintype P]
    [Subsingleton P] [Nonempty P]
    (G : (P → Bool) → ℝ) :
    (𝔼 ε : P → Bool, G ε) =
      (G (fun _ => false) + G (fun _ => true)) / 2 := by
  let e : Bool ≃ (P → Bool) := {
    toFun := fun b _ => b
    invFun := fun σ => σ (Classical.arbitrary P)
    left_inv := fun b => rfl
    right_inv := fun σ => by
      funext p
      rw [Subsingleton.elim p (Classical.arbitrary P)] }
  rw [← Fintype.expect_equiv e (fun b : Bool => G (fun _ => b)) G (fun b => rfl)]
  rw [Fintype.expect_eq_sum_div_card]
  norm_num [add_comm]

/-- Evaluate a singleton selected-sign observable at a constant Boolean sign;
 outside the good event use its prescribed zero extension. -/
def singletonSignCoefficient {i : OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable {i} K) : Environment → Bool → ℝ :=
  fun ω ε => if h : GoodSeeds {i} ω then F.apply h (fun _ => ε) else 0

/-- Selected-field coherence of the original varying-component observable
 becomes literal one-sign coherence after this reduction. -/
theorem oneSignCoherent_singletonSignCoefficient {i : OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable {i} K) : OneSignCoherent (singletonSignCoefficient F) := by
  intro ω η hgeom ε
  by_cases hω : GoodSeeds {i} ω
  · have hη : GoodSeeds {i} η :=
      (goodSeeds_iff_of_selectedField_eq hgeom {i}).mp hω
    simp only [singletonSignCoefficient, dif_pos hω, dif_pos hη]
    exact F.coherent hω hη hgeom (fun _ => ε)
  · have hη : ¬ GoodSeeds {i} η := by
      rw [← goodSeeds_iff_of_selectedField_eq hgeom {i}]
      exact hω
    simp [singletonSignCoefficient, hω, hη]

/-- The actual native sign at the sole marked seed is the actual selected
 physical-component sign. -/
theorem oneSignActual_singletonSignCoefficient {i : OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable {i} K) (ω : Environment) :
    oneSignActual (singletonSignCoefficient F) i.1 ω =
      if h : GoodSeeds {i} ω then F.apply h (actualComponentSigns h) else 0 := by
  by_cases hgood : GoodSeeds {i} ω
  · have hC : FiniteComponentAt i.1 ω := (goodSeeds_singleton_iff i ω).mp hgood
    let _ := subsingleton_physicalComponents_singleton i hgood
    rw [oneSignActual, if_pos hC, singletonSignCoefficient, dif_pos hgood, dif_pos hgood]
    apply congrArg (F.apply hgood)
    funext c
    rw [Subsingleton.elim c (componentIndex hgood ⟨i, by simp⟩)]
    exact (PinnedE3.actualComponentSigns_componentIndex_bool hgood ⟨i, by simp⟩).symm
  · have hC : ¬ FiniteComponentAt i.1 ω := by
      rw [← goodSeeds_singleton_iff i ω]
      exact hgood
    simp [oneSignActual, hC, hgood]

/-- Fair averaging over the one physical component is exactly the two-point
 fair average used in the native DLR transport. -/
theorem oneSignFair_singletonSignCoefficient {i : OddFaceIndex} {K : ℝ}
    (F : SelectedSignObservable {i} K) (ω : Environment) :
    oneSignFair (singletonSignCoefficient F) i.1 ω =
      if h : GoodSeeds {i} ω then
        (𝔼 ε : physicalComponents {i} h → Bool, F.apply h ε) else 0 := by
  by_cases hgood : GoodSeeds {i} ω
  · have hC : FiniteComponentAt i.1 ω := (goodSeeds_singleton_iff i ω).mp hgood
    let _ := subsingleton_physicalComponents_singleton i hgood
    let _ : Nonempty (physicalComponents {i} hgood) :=
      ⟨componentIndex hgood ⟨i, by simp⟩⟩
    rw [oneSignFair, if_pos hC, dif_pos hgood]
    simp only [singletonSignCoefficient, dif_pos hgood]
    exact (expect_constant_signs (F.apply hgood)).symm
  · have hC : ¬ FiniteComponentAt i.1 ω := by
      rw [← goodSeeds_singleton_iff i ω]
      exact hgood
    simp [oneSignFair, hC, hgood]

/-- **Singleton coherent-E3 transport from a genuine native flip.** The
measure-preserving premise is exactly the remaining DLR invariance at this
seed. The conclusion is the repaired consumer's literal fair-sign clause for
an arbitrary bounded selected-field-coherent observable on one marked
physical component, including fair-side integrability. -/
theorem fair_sign_observable_singleton_of_flip {D : StationaryModel}
    (i : OddFaceIndex) {K : ℝ} (F : SelectedSignObservable {i} K)
    (hflip : MeasurePreserving (boundedComponentFlip i.1 i.2) D.π D.π)
    {A : Set Environment} (hA : MeasurableSet[selectedGeometrySigma] A)
    (hactual : Integrable
      (fun ω => if h : GoodSeeds {i} ω then F.apply h (actualComponentSigns h) else 0)
      (D.π.restrict A)) :
    Integrable
      (fun ω => if h : GoodSeeds {i} ω then
        (𝔼 ε : physicalComponents {i} h → Bool, F.apply h ε) else 0)
      (D.π.restrict A) ∧
    (∫ ω in A, if h : GoodSeeds {i} ω then
        F.apply h (actualComponentSigns h) else 0 ∂D.π) =
      ∫ ω in A, if h : GoodSeeds {i} ω then
        (𝔼 ε : physicalComponents {i} h → Bool, F.apply h ε) else 0 ∂D.π := by
  have hGactual : Integrable (oneSignActual (singletonSignCoefficient F) i.1)
      (D.π.restrict A) := by
    apply hactual.congr
    filter_upwards [] with ω
    exact (oneSignActual_singletonSignCoefficient F ω).symm
  obtain ⟨hfair, heq⟩ := integrable_oneSignFair_and_integral
    (oneSignCoherent_singletonSignCoefficient F) hA i.1 i.2 hflip hGactual
  constructor
  · apply hfair.congr
    filter_upwards [] with ω
    exact oneSignFair_singletonSignCoefficient F ω
  · calc
      (∫ ω in A, if h : GoodSeeds {i} ω then
          F.apply h (actualComponentSigns h) else 0 ∂D.π) =
          ∫ ω in A, oneSignActual (singletonSignCoefficient F) i.1 ω ∂D.π := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact (oneSignActual_singletonSignCoefficient F ω).symm
      _ = ∫ ω in A, oneSignFair (singletonSignCoefficient F) i.1 ω ∂D.π := heq
      _ = ∫ ω in A, if h : GoodSeeds {i} ω then
          (𝔼 ε : physicalComponents {i} h → Bool, F.apply h ε) else 0 ∂D.π := by
        apply integral_congr_ae
        filter_upwards [] with ω
        exact oneSignFair_singletonSignCoefficient F ω

end

end SquareIce.ComponentBandBridge.CompatibleO1.NativeBoundedComponentDLR
