import SquareIce.Components.CoherentE3
import SquareIce.Components.CompatibleSquareIceUnsignedCovariance

/-!
# Coherent physical-sign consumers

This module restricts the legacy E3 quantifier to the transported
selected-field observable class. It also transports finite sign averages along
that class and proves an actual normalized-band covariance identity on every
nonempty finite `HeightEnsemble` selected-field fibre. The finite theorem is a
consequence of the native component-flip action; it is not a full-plane law.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

open CoherentE3 ComponentNormalized E3Integrity
open UnsignedCovariance

noncomputable section

/-- A conditional physical-sign law tested precisely by bounded
selected-field-coherent observables. Unlike the legacy record, an arbitrary
coefficient cannot inspect the actual signs being resampled. The field still
asserts a nontrivial probability law: it is not a theorem about an arbitrary
`StationaryModel`. -/
structure CoherentE3Input (D : StationaryModel) : Prop where
  fair_sign_observable :
    ∀ (s : Finset OddFaceIndex) (K : ℝ) (F : SelectedSignObservable s K)
      (A : Set Environment), MeasurableSet[selectedGeometrySigma] A →
      Integrable
          (fun ω => if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0)
          (D.π.restrict A) →
      (∫ ω in A, if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0
          ∂D.π) =
        ∫ ω in A, if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
          F.apply h ε) else 0 ∂D.π

/-- The erroneous legacy record is strictly stronger on its quantifier: when
it is available, it specializes to every coherent bounded observable. -/
theorem CoherentE3Input.of_legacy {D : StationaryModel}
    (S : E3PhysicalComponentSignInput D) : CoherentE3Input D where
  fair_sign_observable s K F A hA hint :=
    S.fair_sign_observable s F.apply K F.bounded A hA hint

/-- Corrected E3 transport of the complete unsigned covariance formula. The
consumer uses the actual band product, whose coherence is proved, rather than
an unrestricted sign-inspecting coefficient. -/
theorem integral_originalCrossMoment_eq_unsignedCrossKernel
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (m n : ℕ) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) =
      ∫ ω, originalUnsignedCrossKernel D hfinite m n x y ω ∂D.π := by
  classical
  let Bm := AEActualBandData.dyadicBand D hfinite m
  let Bn := AEActualBandData.dyadicBand D hfinite n
  let s := commonDyadicCylinder D hfinite m n x y
  let K := ((s.card : ℝ) * (2 * |dyadicScale m|)) *
    ((s.card : ℝ) * (2 * |dyadicScale n|))
  let F : SelectedSignObservable s K := {
    apply h ε := conditionalNormalizedBand (dyadicScale m) s h x ε *
      conditionalNormalizedBand (dyadicScale n) s h y ε
    bounded h ε := by
      dsimp only [K]
      rw [abs_mul]
      exact mul_le_mul
        (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
          (dyadicScale m) s h x ε)
        (E3PhysicalComponentSignInput.abs_conditionalNormalizedBand_le
          (dyadicScale n) s h y ε)
        (abs_nonneg _) (by positivity)
    coherent := selectedFieldCoherent_bandProduct
      (dyadicScale m) (dyadicScale n) s x y }
  have hleft (ω : Environment) (hgood : GoodSeeds s ω) :
      (if h : GoodSeeds s ω then F.apply h (actualComponentSigns h) else 0) =
        AEActualBandData.normalizedValue Bm x ω *
          AEActualBandData.normalizedValue Bn y ω := by
    rw [dif_pos hgood]
    dsimp only [F, Bm, Bn, s]
    rw [conditionalNormalizedBand_actual_eq_normalizedValue_left
      D hfinite m n x y hgood,
      conditionalNormalizedBand_actual_eq_normalizedValue_right
      D hfinite m n x y hgood]
  have hleft_ae : (fun ω => if h : GoodSeeds s ω then
      F.apply h (actualComponentSigns h) else 0) =ᵐ[D.π]
      fun ω => AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω := by
    filter_upwards [ae_goodSeeds D hfinite s] with ω hgood
    exact hleft ω hgood
  have hprod : Integrable (fun ω => AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω) D.π := by
    apply Integrable.of_bound
      ((AEActualBandData.measurable_normalizedValue Bm x).mul
        (AEActualBandData.measurable_normalizedValue Bn y)).aestronglyMeasurable
      (Bm.sameScaleValueBound * Bn.sameScaleValueBound)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs]
    change |AEActualBandData.normalizedValue Bm x ω *
      AEActualBandData.normalizedValue Bn y ω| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bm x ω)
      (AEActualBandData.abs_normalizedValue_le_sameScaleValueBound Bn y ω)
      (abs_nonneg _) Bm.sameScaleValueBound_nonneg
  have hint : Integrable (fun ω => if h : GoodSeeds s ω then
      F.apply h (actualComponentSigns h) else 0) D.π := hprod.congr hleft_ae.symm
  have hfair := S.fair_sign_observable s K F Set.univ
    MeasurableSet.univ (by simpa only [Measure.restrict_univ] using hint)
  rw [Measure.restrict_univ] at hfair
  have hright (ω : Environment) :
      (if h : GoodSeeds s ω then (𝔼 ε : physicalComponents s h → Bool,
        F.apply h ε) else 0) = originalUnsignedCrossKernel D hfinite m n x y ω := by
    by_cases hgood : GoodSeeds s ω
    · rw [dif_pos hgood]
      dsimp only [F]
      unfold originalUnsignedCrossKernel
      dsimp only
      rw [dif_pos hgood]
      exact expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
        (dyadicScale m) (dyadicScale n) s hgood x y
    · rw [dif_neg hgood]
      unfold originalUnsignedCrossKernel
      dsimp only
      rw [dif_neg hgood]
  calc
    (∫ ω, AEActualBandData.normalizedValue Bm x ω *
        AEActualBandData.normalizedValue Bn y ω ∂D.π) =
        ∫ ω, (if h : GoodSeeds s ω then
          F.apply h (actualComponentSigns h) else 0) ∂D.π :=
      (integral_congr_ae hleft_ae).symm
    _ = ∫ ω, (if h : GoodSeeds s ω then
        (𝔼 ε : physicalComponents s h → Bool, F.apply h ε) else 0) ∂D.π := hfair
    _ = ∫ ω, originalUnsignedCrossKernel D hfinite m n x y ω ∂D.π :=
      integral_congr_ae (ae_of_all _ hright)

/-- The same corrected interface identifies the native same-band second
moment, without replacing it by an independent-mark proxy. -/
theorem integral_originalSecondMoment_eq_unsignedCrossKernel
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) :
    (∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) x ω) ^ 2 ∂D.π) =
      ∫ ω, originalUnsignedCrossKernel D hfinite n n x x ω ∂D.π := by
  simpa only [pow_two] using
    integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite n n x x

/-- Off-diagonal orthogonality is now a consequence of the coherent full
kernel identity and the deterministic distinct-scale cancellation. -/
theorem integral_originalCrossMoment_of_ne_of_unsignedKernel
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {m n : ℕ} (hmn : m ≠ n) (x y : Lattice) :
    (∫ ω, AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite m) x ω *
        AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) y ω ∂D.π) = 0 := by
  rw [integral_originalCrossMoment_eq_unsignedCrossKernel S hfinite m n x y]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_goodSeeds D hfinite
    (commonDyadicCylinder D hfinite m n x y)] with ω hgood
  unfold originalUnsignedCrossKernel
  dsimp only
  rw [dif_pos hgood]
  exact unsignedCrossKernel_dyadic_eq_zero_of_ne hmn _ hgood x y

namespace HeightEnsembleBridge

open SquareIce.HeightEnsemble CoherentE3.HeightEnsembleBridge

variable {ι : Type*} [Fintype ι] {seeds : ι → Lattice}

/-- Separation makes two distinct ensemble indices name distinct native
physical components. -/
theorem marked_componentIndex_injective [DecidableEq ι]
    (E : HeightEnsemble seeds) (h : E.Config) :
    Function.Injective (fun i => componentIndex (goodSeeds_markedSeeds E h)
      (markedIndex E i)) := by
  intro i j hij
  by_contra hne
  have hcomp : physicalComponent (goodSeeds_markedSeeds E h) (markedIndex E i) =
      physicalComponent (goodSeeds_markedSeeds E h) (markedIndex E j) :=
    congrArg Subtype.val hij
  have hjown : (markedIndex E j).1 ∈
      physicalComponent (goodSeeds_markedSeeds E h) (markedIndex E j) :=
    (SaturatedActualPhase.mem_componentSeeds (markedIndex E j).1.2
      (goodSeeds_markedSeeds E h (markedIndex E j).1 (markedIndex E j).2)
      (markedIndex E j).1).mpr (seed_mem_complementComponent _ _)
  have hjmem' : (markedIndex E j).1 ∈
      physicalComponent (goodSeeds_markedSeeds E h) (markedIndex E i) := by
    rwa [hcomp]
  have hjmem := (SaturatedActualPhase.mem_componentSeeds (markedIndex E i).1.2
    (goodSeeds_markedSeeds E h (markedIndex E i).1 (markedIndex E i).2)
    (markedIndex E j).1).mp hjmem'
  change seeds j ∈ complementComponent (normalizedHeight (environment h.1)) (seeds i) at hjmem
  rw [normalizedHeight_environment] at hjmem
  exact E.separated h.1 h.2 i j hne hjmem

/-- Every native physical component on the ensemble's marked cylinder has an
ensemble coordinate. -/
theorem marked_componentIndex_surjective [DecidableEq ι]
    (E : HeightEnsemble seeds) (h : E.Config) :
    Function.Surjective (fun i => componentIndex (goodSeeds_markedSeeds E h)
      (markedIndex E i)) := by
  intro c
  obtain ⟨j, _hj, hjcomp⟩ := Finset.mem_image.mp c.2
  obtain ⟨i, _hi, hij⟩ := Finset.mem_image.mp j.2
  refine ⟨i, Subtype.ext ?_⟩
  change physicalComponent (goodSeeds_markedSeeds E h) (markedIndex E i) = c.1
  rw [← hjcomp]
  congr 1
  exact Subtype.ext hij

/-- The marked ensemble coordinates are canonically equivalent to the actual
varying physical-component sign coordinates. -/
noncomputable def physicalComponentEquiv [DecidableEq ι]
    (E : HeightEnsemble seeds) (h : E.Config) :
    ι ≃ physicalComponents (markedSeeds E) (goodSeeds_markedSeeds E h) :=
  Equiv.ofBijective _ ⟨marked_componentIndex_injective E h,
    marked_componentIndex_surjective E h⟩

@[simp] lemma physicalComponentEquiv_apply [DecidableEq ι]
    (E : HeightEnsemble seeds) (h : E.Config) (i : ι) :
    physicalComponentEquiv E h i = componentIndex (goodSeeds_markedSeeds E h)
      (markedIndex E i) := rfl

omit [Fintype ι] in
/-- Equal complete selected fields give equal native `selectedField` maps on a
conditioned ensemble fibre. -/
theorem selectedField_eq_of_mem_condition
    (E : HeightEnsemble seeds) (g : Lattice → ℤ)
    (h : (E.condition g).Config) :
    selectedField (environment h.1) = fun u => g u.1 := by
  funext u
  change evenSpin (normalizedHeight (environment h.1)) u.1 = g u.1
  rw [normalizedHeight_environment]
  exact (Finset.mem_filter.mp h.2).2 u.1 u.2

/-- Transporting signs back and forth along equal selected geometry is the
identity equivalence on Boolean sign vectors. -/
noncomputable def transportSignsEquiv {ω η : Environment}
    {s : Finset OddFaceIndex} (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hgeom : selectedField ω = selectedField η) :
    (physicalComponents s hω → Bool) ≃ (physicalComponents s hη → Bool) where
  toFun := transportSigns (physicalComponents_eq_of_selectedField_eq hgeom hω hη)
  invFun := transportSigns (physicalComponents_eq_of_selectedField_eq hgeom.symm hη hω)
  left_inv ε := by
    funext c
    rfl
  right_inv ε := by
    funext c
    rfl

/-- Finite fair-sign averages of a coherent coefficient are invariant under a
change of environment having exactly the same selected field. The varying
component types are reindexed by native transport, not identified by an
arbitrary permutation. -/
theorem expect_eq_of_selectedField_eq {s : Finset OddFaceIndex}
    {F : ∀ {ω : Environment} (h : GoodSeeds s ω),
      (physicalComponents s h → Bool) → ℝ}
    (hF : SelectedFieldCoherent F) {ω η : Environment}
    (hω : GoodSeeds s ω) (hη : GoodSeeds s η)
    (hgeom : selectedField ω = selectedField η) :
    (𝔼 ε : physicalComponents s hω → Bool, F hω ε) =
      𝔼 ε : physicalComponents s hη → Bool, F hη ε := by
  exact Fintype.expect_equiv (transportSignsEquiv hω hη hgeom)
    (fun ε => F hω ε) (fun ε => F hη ε) (fun ε => hF hω hη hgeom ε)

/-- On a nonempty complete-selected-field fibre, the normalized finite
probability integral of the actual native band product equals its fair
resampled physical-component product and the exact unsigned kernel. Both
actual and resampled integrands are integrable. -/
theorem integral_conditioned_native_bandProduct [DecidableEq ι]
    (E : HeightEnsemble seeds) (g : Lattice → ℤ)
    [Nonempty (E.condition g).Config]
    [MeasurableSpace (E.condition g).Config]
    [MeasurableSingletonClass (E.condition g).Config]
    (tm tn : ℝ) (x y : Lattice) :
    let μ := (PMF.uniformOfFintype (E.condition g).Config).toMeasure
    Integrable
        (fun h : (E.condition g).Config =>
          normalizedRadiusCylinder tm (markedSeeds (E.condition g)) x (environment h.1) *
            normalizedRadiusCylinder tn (markedSeeds (E.condition g)) y (environment h.1)) μ ∧
      Integrable
        (fun h : (E.condition g).Config =>
          (𝔼 ε : physicalComponents (markedSeeds (E.condition g))
              (goodSeeds_markedSeeds (E.condition g) h) → Bool,
            conditionalNormalizedBand tm (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) x ε *
              conditionalNormalizedBand tn (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) y ε)) μ ∧
      (∫ h : (E.condition g).Config,
          normalizedRadiusCylinder tm (markedSeeds (E.condition g)) x (environment h.1) *
            normalizedRadiusCylinder tn (markedSeeds (E.condition g)) y (environment h.1) ∂μ) =
        ∫ h : (E.condition g).Config,
          (𝔼 ε : physicalComponents (markedSeeds (E.condition g))
              (goodSeeds_markedSeeds (E.condition g) h) → Bool,
            conditionalNormalizedBand tm (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) x ε *
              conditionalNormalizedBand tn (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) y ε) ∂μ ∧
      (∫ h : (E.condition g).Config,
          (𝔼 ε : physicalComponents (markedSeeds (E.condition g))
              (goodSeeds_markedSeeds (E.condition g) h) → Bool,
            conditionalNormalizedBand tm (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) x ε *
              conditionalNormalizedBand tn (markedSeeds (E.condition g))
                (goodSeeds_markedSeeds (E.condition g) h) y ε) ∂μ) =
        ∫ h : (E.condition g).Config,
          unsignedCrossKernel tm tn (markedSeeds (E.condition g))
            (goodSeeds_markedSeeds (E.condition g) h) x y ∂μ := by
  let μ := (PMF.uniformOfFintype (E.condition g).Config).toMeasure
  let actual : (E.condition g).Config → ℝ := fun h =>
    normalizedRadiusCylinder tm (markedSeeds (E.condition g)) x (environment h.1) *
      normalizedRadiusCylinder tn (markedSeeds (E.condition g)) y (environment h.1)
  let resampled : (E.condition g).Config → ℝ := fun h =>
    (𝔼 ε : physicalComponents (markedSeeds (E.condition g))
        (goodSeeds_markedSeeds (E.condition g) h) → Bool,
      conditionalNormalizedBand tm (markedSeeds (E.condition g))
          (goodSeeds_markedSeeds (E.condition g) h) x ε *
        conditionalNormalizedBand tn (markedSeeds (E.condition g))
          (goodSeeds_markedSeeds (E.condition g) h) y ε)
  let unsigned : (E.condition g).Config → ℝ := fun h =>
    unsignedCrossKernel tm tn (markedSeeds (E.condition g))
      (goodSeeds_markedSeeds (E.condition g) h) x y
  change Integrable actual μ ∧ Integrable resampled μ ∧
    (∫ h, actual h ∂μ) = ∫ h, resampled h ∂μ ∧
    (∫ h, resampled h ∂μ) = ∫ h, unsigned h ∂μ
  let h0 : (E.condition g).Config := Classical.choice inferInstance
  let good0 := goodSeeds_markedSeeds (E.condition g) h0
  let e0 := physicalComponentEquiv (E.condition g) h0
  let native : (E.condition g).Config → (ι → Bool) := fun h i =>
    actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)
      (componentIndex (goodSeeds_markedSeeds (E.condition g) h)
        (markedIndex (E.condition g) i))
  let G : (ι → Bool) → ℝ := fun σ =>
    conditionalNormalizedBand tm (markedSeeds (E.condition g)) good0 x
        (fun c => σ (e0.symm c)) *
      conditionalNormalizedBand tn (markedSeeds (E.condition g)) good0 y
        (fun c => σ (e0.symm c))
  have hgeom (h : (E.condition g).Config) :
      selectedField (environment h.1) = selectedField (environment h0.1) := by
    rw [selectedField_eq_of_mem_condition E g h,
      selectedField_eq_of_mem_condition E g h0]
  have htransport (h : (E.condition g).Config) :
      transportSigns (physicalComponents_eq_of_selectedField_eq (hgeom h)
          (goodSeeds_markedSeeds (E.condition g) h) good0)
        (actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h)) =
        (fun c => native h (e0.symm c)) := by
    funext c
    let i := e0.symm c
    have hi : e0 i = c := e0.apply_symm_apply c
    rw [← hi]
    simp only [Equiv.symm_apply_apply]
    change transportSigns (physicalComponents_eq_of_selectedField_eq (hgeom h)
        (goodSeeds_markedSeeds (E.condition g) h) good0)
      (actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h))
      (componentIndex good0 (markedIndex (E.condition g) i)) = native h i
    exact transportSigns_componentIndex (hgeom h)
      (goodSeeds_markedSeeds (E.condition g) h) good0
      (actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h))
      (markedIndex (E.condition g) i)
  have hactual (h : (E.condition g).Config) : actual h = G (native h) := by
    change normalizedRadiusCylinder tm (markedSeeds (E.condition g)) x (environment h.1) *
      normalizedRadiusCylinder tn (markedSeeds (E.condition g)) y (environment h.1) = _
    rw [← conditionalNormalizedBand_actualComponentSigns tm (markedSeeds (E.condition g))
        (goodSeeds_markedSeeds (E.condition g) h) x,
      ← conditionalNormalizedBand_actualComponentSigns tn (markedSeeds (E.condition g))
        (goodSeeds_markedSeeds (E.condition g) h) y]
    change _ = conditionalNormalizedBand tm (markedSeeds (E.condition g)) good0 x
        (fun c => native h (e0.symm c)) *
      conditionalNormalizedBand tn (markedSeeds (E.condition g)) good0 y
        (fun c => native h (e0.symm c))
    rw [← htransport h]
    exact selectedFieldCoherent_bandProduct tm tn (markedSeeds (E.condition g)) x y
      (goodSeeds_markedSeeds (E.condition g) h) good0 (hgeom h)
      (actualComponentSigns (goodSeeds_markedSeeds (E.condition g) h))
  have hGavg : (𝔼 σ : ι → Bool, G σ) =
      unsignedCrossKernel tm tn (markedSeeds (E.condition g)) good0 x y := by
    calc
      (𝔼 σ : ι → Bool, G σ) =
          (𝔼 ε : physicalComponents (markedSeeds (E.condition g)) good0 → Bool,
            conditionalNormalizedBand tm (markedSeeds (E.condition g)) good0 x ε *
              conditionalNormalizedBand tn (markedSeeds (E.condition g)) good0 y ε) := by
        apply Fintype.expect_equiv (e0.arrowCongr (Equiv.refl Bool))
        intro σ
        rfl
      _ = _ := expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
        tm tn (markedSeeds (E.condition g)) good0 x y
  have hresbase (h : (E.condition g).Config) :
      resampled h = unsignedCrossKernel tm tn (markedSeeds (E.condition g)) good0 x y := by
    calc
      resampled h =
          (𝔼 ε : physicalComponents (markedSeeds (E.condition g)) good0 → Bool,
            conditionalNormalizedBand tm (markedSeeds (E.condition g)) good0 x ε *
              conditionalNormalizedBand tn (markedSeeds (E.condition g)) good0 y ε) :=
        expect_eq_of_selectedField_eq
          (selectedFieldCoherent_bandProduct tm tn (markedSeeds (E.condition g)) x y)
          (goodSeeds_markedSeeds (E.condition g) h) good0 (hgeom h)
      _ = _ := expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
        tm tn (markedSeeds (E.condition g)) good0 x y
  obtain ⟨ha, _hconst, heq⟩ :=
    CoherentE3.HeightEnsembleBridge.integral_conditioned_native_signPullback E g G
  have hfun : actual = fun h => G (native h) := funext hactual
  have hrfun : resampled = fun _ =>
      unsignedCrossKernel tm tn (markedSeeds (E.condition g)) good0 x y := funext hresbase
  refine ⟨?_, Integrable.of_finite, ?_, ?_⟩
  · rw [hfun]
    exact ha
  · rw [hfun]
    calc
      (∫ h, G (native h) ∂μ) = ∫ _h, (𝔼 σ : ι → Bool, G σ) ∂μ := heq
      _ = ∫ h, resampled h ∂μ := by rw [hrfun, hGavg]
  · apply integral_congr_ae
    filter_upwards [] with h
    exact expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel
      tm tn (markedSeeds (E.condition g)) (goodSeeds_markedSeeds (E.condition g) h) x y

end HeightEnsembleBridge

end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
