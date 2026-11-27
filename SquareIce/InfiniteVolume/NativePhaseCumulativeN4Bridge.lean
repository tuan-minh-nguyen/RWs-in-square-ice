/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseCumulativeN2Bridge
import SquareIce.InfiniteVolume.NativeCelmass2N4Bridge
import SquareIce.InfiniteVolume.StationaryStreamEstimates

/-!
# Phase-augmented native omitted increments in `L⁴`

This is the fourth-moment counterpart of `NativePhaseCumulativeN2Bridge`.
The two anchored residuals are built from the actual native complex `L⁴`
tail. A finite-path representative is proved under the same radius and
crossing-arm hypotheses, now with `18 < beta`. The fourth power of the
augmented norm is the fair average of the two sector fourth moments;
two origin tails per anchor give `2 * nativeShiftedTailBound4`.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryModel.StreamEstimates
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.ComponentTranslation
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4

noncomputable section

local instance phaseN4FactOneLeFour : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

private def pathTrans {u v w : Lattice} :
    ComponentFacePath u v → ComponentFacePath v w → ComponentFacePath u w
  | p, .refl _ => p
  | p, .tail q h => .tail (pathTrans p q) h

private theorem pathSum_pathTrans (N : ℕ) (ω : Environment) {u v w : Lattice}
    (p : ComponentFacePath u v) (q : ComponentFacePath v w) :
    cumulativeNormalizedPathSum N ω (pathTrans p q) =
      cumulativeNormalizedPathSum N ω p + cumulativeNormalizedPathSum N ω q := by
  induction q with
  | refl => simp [pathTrans]
  | tail q h ih =>
      simp only [pathTrans, cumulativeNormalizedPathSum] at ih ⊢
      rw [ih, add_assoc]

private noncomputable def originToNegPhaseAnchor (σ : Phase) :
    ComponentFacePath 0 (0 - phaseAnchor σ) := by
  by_cases hσ : σ = 0
  · subst σ
    simpa using (ComponentFacePath.refl (0 : Lattice))
  · have hσ1 : σ = 1 := (phase_anchor_eq_zero_or_one σ).resolve_left hσ
    subst σ
    simpa [phaseOneAnchor, step] using nativeNegXPath

private noncomputable def originToAnchoredPoint (σ : Phase) {x : Lattice}
    (p : ComponentFacePath 0 x) : ComponentFacePath 0 (x - phaseAnchor σ) := by
  have h := pathTrans (originToNegPhaseAnchor σ) (phaseAnchoredPath σ p)
  simpa only [sub_eq_add_neg] using h

/-- The two sector values on the exact fair checkerboard product. -/
noncomputable def twoPhaseLift4 (D : StationaryModel)
    (v₀ v₁ : Lp ℂ 4 D.π) : Lp ℂ 4 (law D) :=
  (2 : ℂ)⁻¹ • (evenLift D 4 (v₀ + v₁) +
    phaseSignMultiplier D • evenLift D 4 (v₀ - v₁))

theorem coeFn_twoPhaseLift4 (D : StationaryModel)
    (v₀ v₁ : Lp ℂ 4 D.π) :
    twoPhaseLift4 D v₀ v₁ =ᵐ[law D] fun a =>
      if a.2 = 0 then v₀ a.1 else v₁ a.1 := by
  unfold twoPhaseLift4
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹
      (evenLift D 4 (v₀ + v₁) + phaseSignMultiplier D • evenLift D 4 (v₀ - v₁)),
    Lp.coeFn_add (evenLift D 4 (v₀ + v₁))
      (phaseSignMultiplier D • evenLift D 4 (v₀ - v₁)),
    coeFn_evenLift D 4 (v₀ + v₁), coeFn_evenLift D 4 (v₀ - v₁),
    Lp.coeFn_lpSMul (r := 4) (phaseSignMultiplier D) (evenLift D 4 (v₀ - v₁)),
    coeFn_phaseSignMultiplier D,
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (Lp.coeFn_add v₀ v₁),
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (Lp.coeFn_sub v₀ v₁)]
    with a hsmul hadd hplus hminus hodd hsign hsum hsub
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hplus]
  rw [hodd]
  simp only [Pi.smul_apply', smul_eq_mul]
  rw [hminus, hsign, hsum, hsub]
  rcases phase_eq_zero_or_one a.2 with h | h
  · simp [h]
    ring
  · simp [h, phaseSign_one]
    ring

/-- The arbitrary-endpoint origin-tail difference at one phase anchor, in `L⁴`. -/
noncomputable def anchoredNativeTail4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (N : ℕ) (σ : Phase) (x : Lattice) :
    Lp ℂ 4 D.π :=
  streamTranslateLp D 4 (phaseAnchor σ)
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - phaseAnchor σ)) -
    streamTranslateLp D 4 (phaseAnchor σ)
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - phaseAnchor σ))

/-- Every finite path represents the anchored `L⁴` residual. -/
theorem coeFn_anchoredNativeTail4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (σ : Phase) {x : Lattice} (p : ComponentFacePath 0 x) :
    anchoredNativeTail4 D E hradius N σ x =ᵐ[D.π] fun ω =>
      nativePhaseResidual D N σ p ω := by
  let a := phaseAnchor σ
  let q₀ := originToNegPhaseAnchor σ
  let qx := originToAnchoredPoint σ p
  have hx := coeFn_nativeComplexTail4_of_crossingArmTails
    D E hradius hβ (x - a) N qx
  have h₀ := coeFn_nativeComplexTail4_of_crossingArmTails
    D E hradius hβ (0 - a) N q₀
  have hxT := (D.stationary a).quasiMeasurePreserving.tendsto_ae.eventually hx
  have h₀T := (D.stationary a).quasiMeasurePreserving.tendsto_ae.eventually h₀
  filter_upwards [Lp.coeFn_sub
      (streamTranslateLp D 4 a
        (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a)))
      (streamTranslateLp D 4 a
        (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a))),
    coeFn_streamTranslateLp D 4 a
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a)),
    coeFn_streamTranslateLp D 4 a
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a)), hxT, h₀T]
    with ω hsub htransx htrans₀ hrawx hraw₀
  change (streamTranslateLp D 4 a
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a)) -
    streamTranslateLp D 4 a
      (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a))) ω = _
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [htransx, htrans₀]
  rw [hrawx, hraw₀]
  have hpath : cumulativeNormalizedPathSum N (translate a ω) qx =
      cumulativeNormalizedPathSum N (translate a ω) q₀ +
        cumulativeNormalizedPathSum N (translate (phaseAnchor σ) ω)
          (phaseAnchoredPath σ p) := by
    change cumulativeNormalizedPathSum N (translate a ω)
      (pathTrans (originToNegPhaseAnchor σ) (phaseAnchoredPath σ p)) = _
    rw [pathSum_pathTrans]
  simp only [nativePhaseResidual, cumulativePhasePathSum, normalizedHeight_translate]
  have hxa : x - a + a = x := sub_add_cancel x a
  have h₀a : 0 - a + a = (0 : Lattice) := by abel
  rw [hxa, h₀a, hpath]
  push_cast
  ring

/-- The actual native complex `L⁴` tail on `Environment × Phase`. -/
noncomputable def nativePhaseComplexTail4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (N : ℕ) (x : Lattice) :
    Lp ℂ 4 (law D) :=
  twoPhaseLift4 D (anchoredNativeTail4 D E hradius N 0 x)
    (anchoredNativeTail4 D E hradius N 1 x)

/-- Every finite path, at either phase, represents the augmented `L⁴` residue. -/
theorem coeFn_nativePhaseComplexTail4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) {x : Lattice} (p : ComponentFacePath 0 x) :
    nativePhaseComplexTail4 D E hradius N x =ᵐ[law D] fun a =>
      nativePhaseResidual D N a.2 p a.1 := by
  have h₀ : ∀ᵐ a ∂law D, anchoredNativeTail4 D E hradius N 0 x a.1 =
      nativePhaseResidual D N 0 p a.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (coeFn_anchoredNativeTail4 D E hradius hβ N 0 p)
  have h₁ : ∀ᵐ a ∂law D, anchoredNativeTail4 D E hradius N 1 x a.1 =
      nativePhaseResidual D N 1 p a.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (coeFn_anchoredNativeTail4 D E hradius hβ N 1 p)
  unfold nativePhaseComplexTail4
  filter_upwards [coeFn_twoPhaseLift4 D (anchoredNativeTail4 D E hradius N 0 x)
    (anchoredNativeTail4 D E hradius N 1 x), h₀, h₁] with a hlift ha₀ ha₁
  rw [hlift]
  rcases phase_eq_zero_or_one a.2 with h | h
  · simpa [h] using ha₀
  · simpa [h] using ha₁

/-- The fourth power of a complex `L⁴` norm is the representative's fourth moment. -/
theorem norm_Lp_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (v : Lp ℂ 4 μ) : ‖v‖ ^ 4 = ∫ ω, ‖v ω‖ ^ 4 ∂μ := by
  rw [Lp.norm_def, (Lp.memLp v).eLpNorm_eq_integral_rpow_norm
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  let I : ℝ := ∫ ω, ‖v ω‖ ^ 4 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun ω => by positivity
  have hr : 0 ≤ I ^ (4 : ℝ)⁻¹ := Real.rpow_nonneg hI _
  change (ENNReal.ofReal (I ^ (4 : ℝ)⁻¹)).toReal ^ 4 = ∫ ω, ‖v ω‖ ^ 4 ∂μ
  rw [ENNReal.toReal_ofReal hr, ← Real.rpow_natCast, ← Real.rpow_mul hI]
  norm_num
  rfl

/-- Exact fair-sector fourth-moment averaging for the two-phase lift. -/
theorem norm_twoPhaseLift4_pow_four (D : StationaryModel)
    (v₀ v₁ : Lp ℂ 4 D.π) :
    ‖twoPhaseLift4 D v₀ v₁‖ ^ 4 = (‖v₀‖ ^ 4 + ‖v₁‖ ^ 4) / 2 := by
  rw [norm_Lp_four, norm_Lp_four v₀, norm_Lp_four v₁]
  let f : Ω → ℝ := fun a => ‖if a.2 = 0 then v₀ a.1 else v₁ a.1‖ ^ 4
  have hrep : (fun a => ‖twoPhaseLift4 D v₀ v₁ a‖ ^ 4) =ᵐ[law D] f := by
    filter_upwards [coeFn_twoPhaseLift4 D v₀ v₁] with a ha
    dsimp [f]
    rw [ha]
  have hfint : Integrable f (law D) :=
    ((Lp.memLp (twoPhaseLift4 D v₀ v₁)).integrable_norm_pow
      (by norm_num : 4 ≠ 0)).congr hrep
  rw [integral_congr_ae hrep, integral_prod f hfint]
  have hphase (ω : Environment) :
      (∫ σ, f (ω, σ) ∂phaseLaw) = (‖v₀ ω‖ ^ 4 + ‖v₁ ω‖ ^ 4) / 2 := by
    rw [phaseLaw, PMF.integral_eq_sum]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton, f]
    ring
  simp_rw [hphase]
  rw [integral_div, integral_add
    ((Lp.memLp v₀).integrable_norm_pow (by norm_num : 4 ≠ 0))
    ((Lp.memLp v₁).integrable_norm_pow (by norm_num : 4 ≠ 0))]

/-- Exact fourth-moment averaging of the two native phase sectors. -/
theorem norm_nativePhaseComplexTail4_pow_four
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (N : ℕ) (x : Lattice) :
    ‖nativePhaseComplexTail4 D E hradius N x‖ ^ 4 =
      (‖anchoredNativeTail4 D E hradius N 0 x‖ ^ 4 +
        ‖anchoredNativeTail4 D E hradius N 1 x‖ ^ 4) / 2 := by
  rw [nativePhaseComplexTail4, norm_twoPhaseLift4_pow_four]

/-- Each anchored `L⁴` residual costs two translated origin tails. -/
theorem norm_anchoredNativeTail4_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    ‖anchoredNativeTail4 D E hradius N σ x‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  let a := phaseAnchor σ
  let A := nativeShiftedTailBound4 E.beta N
  have hx := norm_nativeComplexTail4_le_of_crossingArmTails
    D E hradius hβ (x - a) N
  have h₀ := norm_nativeComplexTail4_le_of_crossingArmTails
    D E hradius hβ (0 - a) N
  change ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a)‖ ≤ A at hx
  change ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a)‖ ≤ A at h₀
  have hA : 0 ≤ A := nativeShiftedTailBound4_nonneg hβ N
  calc
    ‖anchoredNativeTail4 D E hradius N σ x‖ ≤
        ‖streamTranslateLp D 4 a
          (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a))‖ +
        ‖streamTranslateLp D 4 a
          (nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a))‖ :=
      norm_sub_le _ _
    _ = ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (x - a)‖ +
        ‖nativeComplexTail4 D (actualOddFiniteField D E hradius) N (0 - a)‖ := by
      rw [norm_streamTranslateLp D, norm_streamTranslateLp D]
    _ ≤ 2 * A := by linarith

/-- The conservative augmented geometric `L⁴` estimate. -/
theorem norm_nativePhaseComplexTail4_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (x : Lattice) :
    ‖nativePhaseComplexTail4 D E hradius N x‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  let A := nativeShiftedTailBound4 E.beta N
  have hA : 0 ≤ A := nativeShiftedTailBound4_nonneg hβ N
  have h₀ := norm_anchoredNativeTail4_le D E hradius hβ N 0 x
  have h₁ := norm_anchoredNativeTail4_le D E hradius hβ N 1 x
  change ‖anchoredNativeTail4 D E hradius N 0 x‖ ≤ 2 * A at h₀
  change ‖anchoredNativeTail4 D E hradius N 1 x‖ ≤ 2 * A at h₁
  have hs₀ : ‖anchoredNativeTail4 D E hradius N 0 x‖ ^ 4 ≤ (2 * A) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) h₀ 4
  have hs₁ : ‖anchoredNativeTail4 D E hradius N 1 x‖ ^ 4 ≤ (2 * A) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) h₁ 4
  have hs : ‖nativePhaseComplexTail4 D E hradius N x‖ ^ 4 ≤ (2 * A) ^ 4 := by
    rw [nativePhaseComplexTail4, norm_twoPhaseLift4_pow_four]
    linarith
  exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hs


/-- The literal omitted increment as an augmented complex `L⁴` element.
Integrability is transferred from the actual native tail. -/
noncomputable def phaseOmittedIncrementLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    Lp ℂ 4 (law D) :=
  ((Lp.memLp (nativePhaseComplexTail4 D E hradius N x)).ae_eq
    ((coeFn_nativePhaseComplexTail4 D E hradius hβ N p).trans
      (nativePhaseResidual_eq_omitted D N F p hgradient))).toLp
    (phaseOmittedIncrement F x)

/-- Its representative is the literal full-height-minus-`F` increment. -/
theorem coeFn_phaseOmittedIncrementLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient =ᵐ[law D]
      phaseOmittedIncrement F x := by
  unfold phaseOmittedIncrementLp4
  exact MemLp.coeFn_toLp _

/-- The literal omitted `L⁴` element equals the native tail for every valid path. -/
theorem phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient =
      nativePhaseComplexTail4 D E hradius N x := by
  unfold phaseOmittedIncrementLp4
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp
      ((Lp.memLp (nativePhaseComplexTail4 D E hradius N x)).ae_eq
        ((coeFn_nativePhaseComplexTail4 D E hradius hβ N p).trans
          (nativePhaseResidual_eq_omitted D N F p hgradient))),
    coeFn_nativePhaseComplexTail4 D E hradius hβ N p,
    nativePhaseResidual_eq_omitted D N F p hgradient] with a hlit htail homitted
  rw [hlit, htail, homitted]

/-- The same two-origin-tail bound applies to the literal omitted increment. -/
theorem norm_phaseOmittedIncrementLp4_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ‖phaseOmittedIncrementLp4 D E hradius hβ N F p hgradient‖ ≤
      2 * nativeShiftedTailBound4 E.beta N := by
  rw [phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
    D E hradius hβ N F p hgradient]
  exact norm_nativePhaseComplexTail4_le D E hradius hβ N x

/-- South/west omitted `L⁴` increment. -/
noncomputable def phaseOmittedNegYLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : Lp ℂ 4 (law D) :=
  phaseOmittedIncrementLp4 D E hradius hβ N F C.negYPath C.negY_gradient

/-- The other axis omitted `L⁴` increment, with its own anchor shift. -/
noncomputable def phaseOmittedNegXLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : Lp ℂ 4 (law D) :=
  phaseOmittedIncrementLp4 D E hradius hβ N F C.negXPath C.negX_gradient

/-- Diagonal omitted `L⁴` increment using the actual two-edge path. -/
noncomputable def phaseOmittedNegDiagonalLp4
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : Lp ℂ 4 (law D) :=
  phaseOmittedIncrementLp4 D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient

theorem phaseOmittedNegYLp4_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegYLp4 D E hradius hβ N F C =
      nativePhaseComplexTail4 D E hradius N (-step 1) :=
  phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
    D E hradius hβ N F C.negYPath C.negY_gradient

theorem phaseOmittedNegXLp4_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegXLp4 D E hradius hβ N F C =
      nativePhaseComplexTail4 D E hradius N (-step 0) :=
  phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
    D E hradius hβ N F C.negXPath C.negX_gradient

theorem phaseOmittedNegDiagonalLp4_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 18 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegDiagonalLp4 D E hradius hβ N F C =
      nativePhaseComplexTail4 D E hradius N (-(step 0 + step 1)) :=
  phaseOmittedIncrementLp4_eq_nativePhaseComplexTail4
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N4.PhaseAugmentedN4
