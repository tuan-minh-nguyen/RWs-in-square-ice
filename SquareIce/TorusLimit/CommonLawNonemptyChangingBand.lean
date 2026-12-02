import SquareIce.TorusLimit.CommonLawNativeRealization
import SquareIce.TorusLimit.NativeRectangularBalancedSameLaw
import SquareIce.TorusLimit.FlatFamilyRadiusStatistics

/-!
# A nonempty native changing band on the common full-plane limit

A flat star is a radius-one singleton physical component. At its centre,
every other active level-zero component would also have radius one, so it
cannot contribute to the band value. Thus the normalized one-copy dyadic
band has square one on the whole flat-star event. Consequently any positive
mass floor for that event is a lower bound for its second moment.

The final theorem puts this nonvacuity statement on the same common-limit
model and uses the same finiteness witness as the existing native DLR,
coherent-E3 and marked-sign realization. The eventual finite-volume floor
remains an explicit hypothesis; it is not inferred from a fixed torus.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open NativeBoundedComponentDLR NativeJointComponentDLR FullPlaneSignLaw
open UnsignedCovariance SquareIce.TorusLimit SquareIce.EnvironmentCompact
open SquareIce.TorusLimit.M7 SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.FlatStar
open SquareIce.TorusLimit.NativeRectangularBalancedSameLaw
open SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNativeRealization

noncomputable section

variable {D : StationaryModel}
variable (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)

/-- At a flat star, exactly its own mark is active at its centre in the
literal level-zero saturated dyadic band. -/
theorem components_flatStar_zero (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) (hω : FlatStarAt (normalizedHeight ω) seed) :
    (AEActualBandData.dyadicBand D hfinite 0).components seed ω = {⟨seed, hseed⟩} := by
  let B := AEActualBandData.dyadicBand D hfinite 0
  have hcomp : complementComponent (normalizedHeight ω) seed = {seed} :=
    complementComponent_eq_singleton_of_flatStar hω
  have hC : FiniteComponentAt seed ω := flatStar_finiteComponent hω
  apply Finset.eq_singleton_iff_unique_mem.mpr
  constructor
  · apply B.mem_components.mpr
    refine ⟨hC, ?_, ?_, ?_⟩
    · change componentPotential (normalizedHeight ω) seed hC seed ≠ 0
      rw [componentPotential_seed_eq_evenSpin_eastFace_of_singleton
        hseed hC hcomp]
      rw [show eastFace seed = seed + (1, 0) by rfl, evenSpin_of_eq_zero hω.add_x]
      norm_num
    · change dyadicScale 0 < dualRadius (normalizedHeight ω) seed hC
      rw [SingletonComponent.dualRadius_singleton hseed hcomp hC, dyadicScale_zero]
      norm_num
    · change dualRadius (normalizedHeight ω) seed hC ≤ 2 * dyadicScale 0
      rw [SingletonComponent.dualRadius_singleton hseed hcomp hC, dyadicScale_zero]
      norm_num
  · intro j hj
    obtain ⟨hCj, hpj, _hlj, huj⟩ := B.mem_components.mp hj
    have huj' : dualRadius (normalizedHeight ω) j.1 hCj ≤ 1 := by
      change dualRadius (normalizedHeight ω) j.1 hCj ≤ 2 * dyadicScale 0 at huj
      rw [dyadicScale_zero] at huj
      norm_num at huj ⊢
      exact huj
    have hcompj : complementComponent (normalizedHeight ω) j.1 = {j.1} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      refine ⟨seed_mem_complementComponent _ _, ?_⟩
      intro z hz
      by_contra hzj
      have hr := SingletonComponent.one_lt_dualRadius_of_mem_ne j.2 hCj hz hzj
      linarith
    apply Subtype.ext
    have hmem := mem_dualFill_of_componentPotential_ne_zero hCj hpj
    change seed ∈ dualFill (normalizedHeight ω) j.1 hCj at hmem
    rw [SingletonComponent.dualFill_singleton j.2 hcompj hCj] at hmem
    exact (Set.mem_singleton_iff.mp hmem).symm

/-- The normalized one-copy level-zero value at a flat star is its physical
spin. In particular, distant components cannot cancel this contribution. -/
theorem normalizedValue_flatStar_zero (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) (hω : FlatStarAt (normalizedHeight ω) seed) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0)
        seed ω = (oddSpin (normalizedHeight ω) seed : ℝ) := by
  let B := AEActualBandData.dyadicBand D hfinite 0
  have hcomp : complementComponent (normalizedHeight ω) seed = {seed} :=
    complementComponent_eq_singleton_of_flatStar hω
  have hC : FiniteComponentAt seed ω := flatStar_finiteComponent hω
  have hmult : componentMultiplicity (normalizedHeight ω) seed = 1 := by
    unfold componentMultiplicity
    rw [hcomp]
    simp
  rw [AEActualBandData.normalizedValue, components_flatStar_zero hfinite seed hseed ω hω]
  simp only [Finset.sum_singleton]
  unfold normalizedSummand AEActualBandData.saturatedSummand
  simp only [AEActualBandData.dyadicBand, AEActualBandData.saturated_seed]
  rw [← mul_assoc, hmult]
  norm_num
  rw [componentPotentialOrZero_of_finite hC,
    componentPotential_seed_eq_evenSpin_eastFace_of_singleton hseed hC hcomp]
  rw [show eastFace seed = seed + (1, 0) by rfl, evenSpin_of_eq_zero hω.add_x]
  norm_num

/-- Every flat-star configuration carries unit normalized source energy at
level zero. -/
theorem normalizedValue_flatStar_zero_sq (seed : Lattice) (hseed : OddFace seed)
    (ω : Environment) (hω : FlatStarAt (normalizedHeight ω) seed) :
    (AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0)
        seed ω) ^ 2 = 1 := by
  rw [normalizedValue_flatStar_zero hfinite seed hseed ω hω]
  rcases oddSpin_eq_or (normalizedHeight ω) seed with hs | hs <;> rw [hs] <;> norm_num

/-- Positive flat-star mass gives a quantitative lower bound for the actual
normalized changing-band second moment. -/
theorem measureReal_flatStar_le_integral_normalizedValue_zero_sq
    (seed : Lattice) (hseed : OddFace seed) :
    D.π.real (FlatFamilyEvent (fun _ : Unit => seed)) ≤
      ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite 0) seed ω) ^ 2 ∂D.π := by
  let B := AEActualBandData.dyadicBand D hfinite 0
  let S : Set Environment := FlatFamilyEvent (fun _ : Unit => seed)
  let f : Environment → ℝ := fun ω => (AEActualBandData.normalizedValue B seed ω) ^ 2
  have hfi : Integrable f D.π := by
    apply Integrable.of_bound
      ((ComponentNormalized.AEActualBandData.measurable_normalizedValue B seed).pow_const
        2).aestronglyMeasurable (B.sameScaleValueBound ^ 2)
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (ComponentNormalized.AEActualBandData.abs_normalizedValue_le_sameScaleValueBound
        B seed ω) 2
  have hS : MeasurableSet S := (isClopen_flatFamilyEvent _).1.measurableSet
  calc
    D.π.real S = ∫ _ω in S, (1 : ℝ) ∂D.π := by simp [Measure.real_def]
    _ = ∫ ω in S, f ω ∂D.π := by
      apply setIntegral_congr_fun hS
      intro ω hω
      exact (normalizedValue_flatStar_zero_sq hfinite seed hseed ω (hω ())).symm
    _ ≤ ∫ ω, f ω ∂D.π :=
      setIntegral_le_integral hfi (ae_of_all _ fun ω => sq_nonneg _)

/-- A positive one-seed flat sector makes the normalized level-zero source
strictly nonzero in mean square. -/
theorem integral_normalizedValue_zero_sq_pos_of_flatEvent_pos
    (seed : Lattice) (hseed : OddFace seed)
    (hpos : 0 < D.π.real (FlatFamilyEvent (fun _ : Unit => seed))) :
    0 < ∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite 0) seed ω) ^ 2 ∂D.π :=
  hpos.trans_le (measureReal_flatStar_le_integral_normalizedValue_zero_sq
    hfinite seed hseed)

/-- On the constructed common full-plane limit, one eventual flat-sector mass
floor supplies a nonempty native changing sector and a positive level-zero
source moment. The native flips, corrected coherent E3 input, common AE
finiteness/good-seed event and complete marked-sign law all remain on the same
model. Both physical signs of the flat singleton also have positive mass. -/
theorem commonLimit_nativeRealization_nonemptyChangingBand_of_eventual_floor
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (A : CrossingArmTails Environment Lattice Lattice
      (commonLimitCertificate H U).balancedPlaneLimit.model.π)
    (hK : ∀ ω seed R r, A.K ω seed R r = actualJordanCutArmK ω seed R r)
    (seed : Lattice) (hseed : OddFace seed)
    {δ : ℝ} (hδ : 0 < δ)
    (hfloor : ∀ᶠ k in atTop, δ ≤
      (zeroWindingProbability k : Measure Environment).real
        (FlatFamilyEvent (fun _ : Unit => seed))) :
    let E := (commonLimitCertificate H U).balancedPlaneLimit
    (Tendsto evenTorusProbability atTop (𝓝 E.law)) ∧
    (Tendsto balancedProbability atTop (𝓝 E.law)) ∧
    (Tendsto zeroWindingProbability atTop (𝓝 E.law)) ∧
    (∀ i : OddFaceIndex,
      MeasurePreserving (boundedComponentFlip i.1 i.2) E.model.π E.model.π) ∧
    CoherentE3Input E.model ∧
    (∃ hfinite : ∀ i : OddFaceIndex, ∀ᵐ ω ∂E.model.π, FiniteComponentAt i.1 ω,
      (∀ᵐ ω ∂E.model.π,
        (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
          ∀ s : Finset OddFaceIndex, GoodSeeds s ω) ∧
      0 < E.model.π.real (FlatFamilyEvent (fun _ : Unit => seed)) ∧
      (∀ s : Unit → Bool, 0 < E.model.π.real
        (FlatFamilySignedEvent (fun _ : Unit => seed) s)) ∧
      δ ≤ ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite 0) seed ω) ^ 2 ∂E.model.π ∧
      0 < ∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand E.model hfinite 0) seed ω) ^ 2 ∂E.model.π) ∧
    (∀ {s : Finset OddFaceIndex} (σ : s → Bool) (B : Set Environment),
      MeasurableSet[selectedGeometrySigma] B →
      (∫ ω in B, if ω ∈ MarkedSignEvent σ then (1 : ℝ) else 0 ∂E.model.π) =
        ∫ ω in B, markSignFairAverage σ ω ∂E.model.π) := by
  dsimp only
  let E := (commonLimitCertificate H U).balancedPlaneLimit
  obtain ⟨hraw, hbal, hzero, hflip, hE3, hfinite, hAE,
    _hcov, _hcross, hsign⟩ :=
    commonLimit_nativeRealization_of_actualJordanCutArmTails H U A hK
  have hlow : δ ≤ E.model.π.real (FlatFamilyEvent (fun _ : Unit => seed)) := by
    simpa only [E1.BalancedPlaneLimit.model_pi] using
      (measureReal_floor_of_tendsto_of_eventual_floor hzero
        (isClopen_flatFamilyEvent (fun _ : Unit => seed)) hfloor)
  have hflatpos : 0 < E.model.π.real (FlatFamilyEvent (fun _ : Unit => seed)) :=
    hδ.trans_le hlow
  have hmoment := measureReal_flatStar_le_integral_normalizedValue_zero_sq
    (D := E.model) hfinite seed hseed
  have hAEfinite : ∀ᵐ ω ∂E.model.π,
      (∀ i : OddFaceIndex, FiniteComponentAt i.1 ω) ∧
        ∀ s : Finset OddFaceIndex, GoodSeeds s ω := by
    filter_upwards [hAE] with ω hω
    exact ⟨hω.2.1, hω.2.2.1⟩
  have hinj : Function.Injective (fun _ : Unit => seed) :=
    fun a b _ => Subsingleton.elim a b
  have hsigned (s : Unit → Bool) : 0 < E.model.π.real
      (FlatFamilySignedEvent (fun _ : Unit => seed) s) := by
    have heq : E.model.π.real (FlatFamilySignedEvent (fun _ : Unit => seed) s) =
        (2 ^ Fintype.card Unit : ℝ)⁻¹ *
          E.model.π.real (FlatFamilyEvent (fun _ : Unit => seed)) := by
      simpa only [E1.BalancedPlaneLimit.model_pi] using
        (measureReal_flatFamilySigned_of_zeroWinding_limit hzero
          (fun _ : Unit => seed) hinj s)
    rw [heq]
    exact mul_pos (inv_pos.mpr (pow_pos (by norm_num) _)) hflatpos
  refine ⟨hraw, hbal, hzero, hflip, hE3, ?_, hsign⟩
  exact ⟨hfinite, hAEfinite, hflatpos, hsigned,
    hlow.trans hmoment, hδ.trans_le (hlow.trans hmoment)⟩

end

end SquareIce.ComponentBandBridge.CompatibleO1.CommonLawNonemptyChangingBand
