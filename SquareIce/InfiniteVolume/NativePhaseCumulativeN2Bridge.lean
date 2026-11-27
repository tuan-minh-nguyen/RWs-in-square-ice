/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.NativePhaseCumulativePathDictionary
import SquareIce.InfiniteVolume.NativeN2DyadicBudget
import SquareIce.InfiniteVolume.PhaseSectorBridge

/-!
# Phase-augmented native omitted increments and the three-face `N2` budget

This module consumes the arbitrary-path dictionary on the literal
checkerboard-phase field. It does not promote the unphased scalar field.
The two phase sectors are combined in the actual complex `L²` space of
`Environment × Phase`; translation by either phase anchor is measure
preserving. The three omitted increments therefore have native Hilbert
representatives and an explicit crossing-arm tail bound.

The current native two-endpoint transport estimates each anchored residual by
two origin tails. The resulting factor `2` is retained explicitly throughout
the dyadic budget rather than hidden in a new field hypothesis.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProduct ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Set RCLike InnerProductSpace

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL2
open SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.ActualCrossingArm
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.DyadicBudget
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.Analysis.CumulativeSpectralGradient
open SquareIce.ComponentTranslation

noncomputable section

/-- Concatenation of the computable native face paths. -/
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

/-- An origin path to the negative checkerboard anchor, using the actual
negative-`x` native edge at phase one. -/
private noncomputable def originToNegPhaseAnchor (σ : Phase) :
    ComponentFacePath 0 (0 - phaseAnchor σ) := by
  by_cases hσ : σ = 0
  · subst σ
    simpa using (ComponentFacePath.refl (0 : Lattice))
  · have hσ1 : σ = 1 := (phase_anchor_eq_zero_or_one σ).resolve_left hσ
    subst σ
    simpa [phaseOneAnchor, step] using nativeNegXPath

/-- The joined origin path to an arbitrarily anchored endpoint. -/
private noncomputable def originToAnchoredPoint (σ : Phase) {x : Lattice}
    (p : ComponentFacePath 0 x) : ComponentFacePath 0 (x - phaseAnchor σ) := by
  have h := pathTrans (originToNegPhaseAnchor σ) (phaseAnchoredPath σ p)
  simpa only [sub_eq_add_neg] using h

/-- A two-valued observable represented by orthogonal even and odd phase
lifts. Its value is `v₀` on phase zero and `v₁` on phase one. -/
private noncomputable def twoPhaseLift (D : StationaryModel) (v₀ v₁ : D.H) : phaseH D :=
  (2 : ℂ)⁻¹ • (evenLift D 2 (v₀ + v₁) + oddLift D (v₀ - v₁))

private theorem coeFn_twoPhaseLift (D : StationaryModel) (v₀ v₁ : D.H) :
    twoPhaseLift D v₀ v₁ =ᵐ[law D] fun a =>
      if a.2 = 0 then v₀ a.1 else v₁ a.1 := by
  unfold twoPhaseLift
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹
      (evenLift D 2 (v₀ + v₁) + oddLift D (v₀ - v₁)),
    Lp.coeFn_add (evenLift D 2 (v₀ + v₁)) (oddLift D (v₀ - v₁)),
    coeFn_evenLift D 2 (v₀ + v₁), coeFn_oddLift_isometry D (v₀ - v₁),
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (Lp.coeFn_add v₀ v₁),
    Auxiliary.ae_comp (Auxiliary.measurePreserving_fst D phaseLaw) (Lp.coeFn_sub v₀ v₁)]
    with a hsmul hadd heven hodd hsum hsub
  rw [hsmul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hadd]
  simp only [Pi.add_apply]
  rw [heven, hodd]
  rw [hsum, hsub]
  rcases phase_eq_zero_or_one a.2 with h | h
  · simp [h]
    ring
  · simp [h, phaseSign_one]
    ring

private theorem norm_twoPhaseLift_sq (D : StationaryModel) (v₀ v₁ : D.H) :
    ‖twoPhaseLift D v₀ v₁‖ ^ 2 = (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) / 2 := by
  let u := evenLift D 2 (v₀ + v₁)
  let v := oddLift D (v₀ - v₁)
  have huv : re ⟪u, v⟫_ℂ = 0 := by
    dsimp [u, v]
    rw [inner_evenLift_oddLift]
    rfl
  have hadd : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), huv]
    ring
  have hu : ‖u‖ = ‖v₀ + v₁‖ := by
    dsimp [u]
    exact norm_evenLift D 2 (v₀ + v₁)
  have hv : ‖v‖ = ‖v₀ - v₁‖ := by
    dsimp [v]
    exact norm_oddLift D (v₀ - v₁)
  have hplus := norm_add_sq (𝕜 := ℂ) v₀ v₁
  have hminus := norm_sub_sq (𝕜 := ℂ) v₀ v₁
  change ‖(2 : ℂ)⁻¹ • (u + v)‖ ^ 2 = _
  rw [norm_smul]
  norm_num [norm_inv] at *
  rw [hu, hv] at hadd
  nlinarith

/-- The real-minus-cumulative residual on one checkerboard phase, complexified
for the native strong-stream calculation. -/
noncomputable def nativePhaseResidual (D : StationaryModel) (N : ℕ) (σ : Phase)
    {x : Lattice} (p : ComponentFacePath 0 x) (ω : Environment) : ℂ :=
  ((((normalizedHeight ω x - normalizedHeight ω 0 : ℤ) : ℝ) -
    cumulativePhasePathSum D N σ ω p : ℝ) : ℂ)

/-- The arbitrary-endpoint origin-tail difference at one phase anchor. -/
private noncomputable def anchoredNativeTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (N : ℕ) (σ : Phase) (x : Lattice) : D.H :=
  D.translateL (phaseAnchor σ)
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (x - phaseAnchor σ)) -
    D.translateL (phaseAnchor σ)
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - phaseAnchor σ))

private theorem coeFn_anchoredNativeTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (σ : Phase) {x : Lattice} (p : ComponentFacePath 0 x) :
    anchoredNativeTail D E hradius N σ x =ᵐ[D.π] fun ω =>
      nativePhaseResidual D N σ p ω := by
  let a := phaseAnchor σ
  let q₀ := originToNegPhaseAnchor σ
  let qx := originToAnchoredPoint σ p
  have hx := coeFn_nativeComplexTail_of_crossingArmTails
    D E hradius hβ (x - a) N qx
  have h₀ := coeFn_nativeComplexTail_of_crossingArmTails
    D E hradius hβ (0 - a) N q₀
  have hxT := (D.stationary a).quasiMeasurePreserving.tendsto_ae.eventually hx
  have h₀T := (D.stationary a).quasiMeasurePreserving.tendsto_ae.eventually h₀
  filter_upwards [Lp.coeFn_sub
      (D.translateL a (nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a)))
      (D.translateL a (nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a))),
    D.coeFn_translateL a
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a)),
    D.coeFn_translateL a
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a)), hxT, h₀T]
    with ω hsub htransx htrans₀ hrawx hraw₀
  change (D.translateL a
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a)) -
    D.translateL a
      (nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a))) ω = _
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

/-- The actual native complex tail on `Environment × Phase`. -/
noncomputable def nativePhaseComplexTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (N : ℕ) (x : Lattice) : phaseH D :=
  twoPhaseLift D (anchoredNativeTail D E hradius N 0 x)
    (anchoredNativeTail D E hradius N 1 x)

/-- Every finite path, at either phase, represents the same augmented `L²`
residue. Both phase anchors and the full arbitrary path are retained. -/
theorem coeFn_nativePhaseComplexTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) {x : Lattice} (p : ComponentFacePath 0 x) :
    nativePhaseComplexTail D E hradius N x =ᵐ[law D] fun a =>
      nativePhaseResidual D N a.2 p a.1 := by
  have h₀ : ∀ᵐ a ∂law D, anchoredNativeTail D E hradius N 0 x a.1 =
      nativePhaseResidual D N 0 p a.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (coeFn_anchoredNativeTail D E hradius hβ N 0 p)
  have h₁ : ∀ᵐ a ∂law D, anchoredNativeTail D E hradius N 1 x a.1 =
      nativePhaseResidual D N 1 p a.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (coeFn_anchoredNativeTail D E hradius hβ N 1 p)
  unfold nativePhaseComplexTail
  filter_upwards [coeFn_twoPhaseLift D (anchoredNativeTail D E hradius N 0 x)
    (anchoredNativeTail D E hradius N 1 x), h₀, h₁] with a hlift ha₀ ha₁
  rw [hlift]
  rcases phase_eq_zero_or_one a.2 with h | h
  · simpa [h] using ha₀
  · simpa [h] using ha₁

private theorem norm_anchoredNativeTail_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (σ : Phase) (x : Lattice) :
    ‖anchoredNativeTail D E hradius N σ x‖ ≤
      2 * nativeShiftedTailBound E.beta N := by
  let a := phaseAnchor σ
  let A := nativeShiftedTailBound E.beta N
  have hx := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (x - a) N
  have h₀ := norm_nativeComplexTail_le_of_crossingArmTails
    D E hradius hβ (0 - a) N
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a)‖ ≤ A at hx
  change ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a)‖ ≤ A at h₀
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  calc
    ‖anchoredNativeTail D E hradius N σ x‖ ≤
        ‖D.translateL a (nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a))‖ +
        ‖D.translateL a (nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a))‖ :=
      norm_sub_le _ _
    _ = ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (x - a)‖ +
        ‖nativeComplexTail D (actualOddFiniteField D E hradius) N (0 - a)‖ := by
      rw [D.norm_translateL, D.norm_translateL]
    _ ≤ 2 * A := by linarith

/-- The conservative augmented geometric estimate. The factor two is the
explicit cost of the two endpoint shifts; no new probabilistic input appears. -/
theorem norm_nativePhaseComplexTail_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (x : Lattice) :
    ‖nativePhaseComplexTail D E hradius N x‖ ≤
      2 * nativeShiftedTailBound E.beta N := by
  let A := nativeShiftedTailBound E.beta N
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  have h₀ := norm_anchoredNativeTail_le D E hradius hβ N 0 x
  have h₁ := norm_anchoredNativeTail_le D E hradius hβ N 1 x
  change ‖anchoredNativeTail D E hradius N 0 x‖ ≤ 2 * A at h₀
  change ‖anchoredNativeTail D E hradius N 1 x‖ ≤ 2 * A at h₁
  have hs₀ : ‖anchoredNativeTail D E hradius N 0 x‖ ^ 2 ≤ (2 * A) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₀
  have hs₁ : ‖anchoredNativeTail D E hradius N 1 x‖ ^ 2 ≤ (2 * A) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h₁
  have hs : ‖nativePhaseComplexTail D E hradius N x‖ ^ 2 ≤ (2 * A) ^ 2 := by
    rw [nativePhaseComplexTail, norm_twoPhaseLift_sq]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

/-- The literal full-height-minus-cutoff increment on the augmented carrier. -/
noncomputable def phaseOmittedIncrement
    (F : BoundedCovariantPhaseFaceField) (x : Lattice) (a : Ω) : ℂ :=
  (((normalizedHeight a.1 x - normalizedHeight a.1 0 : ℤ) : ℝ) : ℂ) -
    ((F.toFun a.2 a.1 x - F.toFun a.2 a.1 0 : ℝ) : ℂ)

private theorem nativePhaseResidual_eq_omitted_fixed
    (D : StationaryModel) (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (σ : Phase) {x : Lattice} (p : ComponentFacePath 0 x)
    (hgradient : ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ∀ᵐ ω ∂D.π, nativePhaseResidual D N σ p ω =
      phaseOmittedIncrement F x (ω, σ) := by
  filter_upwards [hgradient] with ω hω
  simp only [nativePhaseResidual, phaseOmittedIncrement, hω]
  push_cast
  ring

/-- A path-gradient identity on both phases is exactly the omitted-increment
identity on the fair checkerboard product. -/
theorem nativePhaseResidual_eq_omitted
    (D : StationaryModel) (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    {x : Lattice} (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    ∀ᵐ a ∂law D, nativePhaseResidual D N a.2 p a.1 = phaseOmittedIncrement F x a := by
  have h₀ : ∀ᵐ a ∂law D, nativePhaseResidual D N 0 p a.1 =
      phaseOmittedIncrement F x (a.1, 0) := Measure.quasiMeasurePreserving_fst.ae
    (nativePhaseResidual_eq_omitted_fixed D N F 0 p (hgradient 0))
  have h₁ : ∀ᵐ a ∂law D, nativePhaseResidual D N 1 p a.1 =
      phaseOmittedIncrement F x (a.1, 1) := Measure.quasiMeasurePreserving_fst.ae
    (nativePhaseResidual_eq_omitted_fixed D N F 1 p (hgradient 1))
  filter_upwards [h₀, h₁] with ⟨ω, τ⟩ ha₀ ha₁
  rcases phase_eq_zero_or_one τ with rfl | rfl
  · exact ha₀
  · exact ha₁

/-- The literal omitted increment as an augmented complex `L²` element.
Integrability is transferred from the native tail; its representative remains
the actual supplied field `F`, not a new surrogate. -/
noncomputable def phaseOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) : phaseH D :=
  ((Lp.memLp (nativePhaseComplexTail D E hradius N x)).ae_eq
    ((coeFn_nativePhaseComplexTail D E hradius hβ N p).trans
      (nativePhaseResidual_eq_omitted D N F p hgradient))).toLp
    (phaseOmittedIncrement F x)

/-- Its representative is the literal omitted increment on the augmented law. -/
theorem coeFn_phaseOmittedIncrementLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    phaseOmittedIncrementLp D E hradius hβ N F p hgradient =ᵐ[law D]
      phaseOmittedIncrement F x := by
  unfold phaseOmittedIncrementLp
  exact MemLp.coeFn_toLp _

/-- The literal omitted `L²` element is the native tail, independent of which
valid path representation was supplied. -/
theorem phaseOmittedIncrementLp_eq_nativePhaseComplexTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField) {x : Lattice}
    (p : ComponentFacePath 0 x)
    (hgradient : ∀ σ : Phase, ∀ᵐ ω ∂D.π,
      F.toFun σ ω x - F.toFun σ ω 0 = cumulativePhasePathSum D N σ ω p) :
    phaseOmittedIncrementLp D E hradius hβ N F p hgradient =
      nativePhaseComplexTail D E hradius N x := by
  unfold phaseOmittedIncrementLp
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp
      ((Lp.memLp (nativePhaseComplexTail D E hradius N x)).ae_eq
        ((coeFn_nativePhaseComplexTail D E hradius hβ N p).trans
          (nativePhaseResidual_eq_omitted D N F p hgradient))),
    coeFn_nativePhaseComplexTail D E hradius hβ N p,
    nativePhaseResidual_eq_omitted D N F p hgradient] with a hlit htail homitted
  rw [hlit, htail, homitted]

/-- The south/west omitted increment consumed by the two-axis term. -/
noncomputable def phaseOmittedNegYLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : phaseH D :=
  phaseOmittedIncrementLp D E hradius hβ N F C.negYPath C.negY_gradient

/-- The other axis omitted increment, with its own path and anchor shift. -/
noncomputable def phaseOmittedNegXLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : phaseH D :=
  phaseOmittedIncrementLp D E hradius hβ N F C.negXPath C.negX_gradient

/-- The diagonal omitted increment; the two-edge native path is not replaced
by an unconditional square-diagonal shortcut. -/
noncomputable def phaseOmittedNegDiagonalLp
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) : phaseH D :=
  phaseOmittedIncrementLp D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient

theorem phaseOmittedNegYLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegYLp D E hradius hβ N F C =
      nativePhaseComplexTail D E hradius N (-step 1) :=
  phaseOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N F C.negYPath C.negY_gradient

theorem phaseOmittedNegXLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegXLp D E hradius hβ N F C =
      nativePhaseComplexTail D E hradius N (-step 0) :=
  phaseOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N F C.negXPath C.negX_gradient

theorem phaseOmittedNegDiagonalLp_eq_native
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) :
    phaseOmittedNegDiagonalLp D E hradius hβ N F C =
      nativePhaseComplexTail D E hradius N (-(step 0 + step 1)) :=
  phaseOmittedIncrementLp_eq_nativePhaseComplexTail
    D E hradius hβ N F C.negDiagonalPath C.negDiagonal_gradient

/-- The augmented three-face amplitude, with exactly the scalar bridge's two
axis weights and its distinct diagonal weight. -/
noncomputable def phaseCelmass2N2xi
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : FiniteCell.Datum2) : ℝ :=
  let xi := fun i => (WithLp.fst P).ofLp i
  |xi 0 + xi 1| *
      (‖phaseOmittedNegYLp D E hradius hβ N F C‖ +
        ‖phaseOmittedNegXLp D E hradius hβ N F C‖) +
    |xi 0 - xi 1| * ‖phaseOmittedNegDiagonalLp D E hradius hβ N F C‖

lemma phaseCelmass2N2xi_nonneg
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : FiniteCell.Datum2) :
    0 ≤ phaseCelmass2N2xi D E hradius hβ N F C P := by
  unfold phaseCelmass2N2xi
  dsimp only
  positivity

/-- The augmented native geometric bound. All three dictionary paths have been
consumed by the omitted `L²` objects. -/
theorem phaseCelmass2N2xi_le_native_weight_mul_two_tailBound
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 10 < E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N) (P : FiniteCell.Datum2) :
    phaseCelmass2N2xi D E hradius hβ N F C P ≤
      datumWeight (WithLp.fst P) * (2 * nativeShiftedTailBound E.beta N) := by
  rw [phaseCelmass2N2xi, phaseOmittedNegYLp_eq_native,
    phaseOmittedNegXLp_eq_native, phaseOmittedNegDiagonalLp_eq_native]
  dsimp only
  let xi := fun i => (WithLp.fst P).ofLp i
  let A := nativeShiftedTailBound E.beta N
  have hy := norm_nativePhaseComplexTail_le D E hradius hβ N (-step 1)
  have hx := norm_nativePhaseComplexTail_le D E hradius hβ N (-step 0)
  have hd := norm_nativePhaseComplexTail_le D E hradius hβ N (-(step 0 + step 1))
  change ‖nativePhaseComplexTail D E hradius N (-step 1)‖ ≤ 2 * A at hy
  change ‖nativePhaseComplexTail D E hradius N (-step 0)‖ ≤ 2 * A at hx
  change ‖nativePhaseComplexTail D E hradius N (-(step 0 + step 1))‖ ≤ 2 * A at hd
  have hA : 0 ≤ A := nativeShiftedTailBound_nonneg hβ N
  calc
    _ ≤ |xi 0 + xi 1| * (2 * A + 2 * A) + |xi 0 - xi 1| * (2 * A) := by gcongr
    _ = datumWeight (WithLp.fst P) * (2 * A) := by
      unfold datumWeight
      dsimp [xi]
      ring

/-- The augmented `hN2` estimate at any sufficiently large dyadic scale.
The `16` in the premise is `4 * 2²`: the second factor is the retained
anchored-tail loss. -/
theorem phaseCelmass2_hN2_of_dyadic_scale
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    (N : ℕ) (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F N)
    (P : FiniteCell.Datum2) {r s d C2 : ℝ}
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d)
    (hscale : r * s ^ 2 ≤ (2 : ℝ) ^ N)
    (hC2 : 16 * datumWeight (WithLp.fst P) ^ 2 *
      dyadicIncrementSecondFactor E.beta ≤ C2) :
    4 * (r * s * phaseCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      N F C P) ^ 2 ≤ C2 * (s * d + s⁻¹) := by
  have hβ10 : 10 < E.beta := by linarith
  have ht := nativeShiftedTailBound_le_sqrtFactor_div_two_pow hβ N
  have hN := phaseCelmass2N2xi_le_native_weight_mul_two_tailBound
    D E hradius hβ10 N F C P
  let W := 2 * datumWeight (WithLp.fst P)
  let K := Real.sqrt (dyadicIncrementSecondFactor E.beta)
  let A := nativeShiftedTailBound E.beta N
  let R := (2 : ℝ) ^ N
  have hR : 0 < R := by dsimp [R]; positivity
  have hW : 0 ≤ W := mul_nonneg (by norm_num) (datumWeight_nonneg _)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg E.beta
  have hK_sq : K ^ 2 = dyadicIncrementSecondFactor E.beta := Real.sq_sqrt hF
  change phaseCelmass2N2xi D E hradius hβ10 N F C P ≤
    datumWeight (WithLp.fst P) * (2 * A) at hN
  change nativeShiftedTailBound E.beta N ≤ K / R at ht
  have hbound : phaseCelmass2N2xi D E hradius hβ10 N F C P ≤ W * (K / R) := by
    calc
      _ ≤ datumWeight (WithLp.fst P) * (2 * A) := hN
      _ = W * A := by dsimp [W]; ring
      _ ≤ W * (K / R) := mul_le_mul_of_nonneg_left ht hW
  have hb := four_amplitude_sq_le_of_dyadic_scale hr hs hd hR hW hK hscale
    (show 4 * W ^ 2 * K ^ 2 ≤ C2 by
      calc
        4 * W ^ 2 * K ^ 2 = 16 * datumWeight (WithLp.fst P) ^ 2 *
            dyadicIncrementSecondFactor E.beta := by
          rw [← hK_sq]
          dsimp [W]
          ring
        _ ≤ C2 := hC2)
  have hmono := (sq_le_sq₀
    (mul_nonneg (mul_nonneg hr.le (zero_le_one.trans hs))
      (phaseCelmass2N2xi_nonneg D E hradius hβ10 N F C P))
    (by positivity : 0 ≤ r * s * (W * (K / R)))).mpr
      (mul_le_mul_of_nonneg_left hbound (mul_nonneg hr.le (zero_le_one.trans hs)))
  exact (mul_le_mul_of_nonneg_left hmono (by norm_num)).trans hb

/-- The deterministic least-dyadic augmented `hN2` bound for a unit datum.
The constant is explicit and no scalar full-covariance representative is used. -/
theorem phaseCelmass2_hN2_of_leastDyadicCutoff
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E) (hβ : 14 ≤ E.beta)
    {r s d : ℝ} (F : BoundedCovariantPhaseFaceField)
    (C : PhaseCumulativeCutoffDictionary D F (leastDyadicCutoff r s))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hr : 0 < r) (hs : 1 ≤ s) (hd : 0 ≤ d) :
    4 * (r * s * phaseCelmass2N2xi D E hradius (by linarith : 10 < E.beta)
      (leastDyadicCutoff r s) F C (FiniteCell.pair p (s • p))) ^ 2 ≤
        (160 * dyadicIncrementSecondFactor E.beta) * (s * d + s⁻¹) := by
  apply phaseCelmass2_hN2_of_dyadic_scale D E hradius hβ _ F C
    (FiniteCell.pair p (s • p)) hr hs hd (leastDyadicCutoff_spec r s).le
  have hF : 0 ≤ dyadicIncrementSecondFactor E.beta :=
    dyadicIncrementSecondFactor_nonneg _
  have hweight := datumWeight_sq_le_ten hp
  change 16 * datumWeight p ^ 2 * dyadicIncrementSecondFactor E.beta ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hweight hF]

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.PhaseAugmentedN2
