/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.InfiniteVolume.PhaseZeroEvenExtension

/-!
# The exact phase blindness required by scalar cumulative promotion

Only the origin and negative-`x` agreements are needed to force the native
phase-one origin value to agree with phase zero.  We also expose the special
structure of the zeroth dyadic band: every active contribution at `x` is
rooted at `x` itself.  In particular its normalized value at the even origin
is zero.  These are facts about the literal cumulative construction, not an
auxiliary two-anchor extension.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
open SquareIce.Analysis.CumulativeNormalizedGeneration
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The origin and negative-`x` agreements already force phase blindness at
the origin.  The other two agreements in the scalar interface are irrelevant
to this identity. -/
theorem native_phaseOne_origin_eq_phaseZero_of_origin_negX
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (F : BoundedCovariantPhaseFaceField)
    (h0 : ∀ᵐ ω ∂D.π, F.toFun 0 ω 0 = G.data.toFun ω 0)
    (hX : ∀ᵐ ω ∂D.π, F.toFun 0 ω (-step 0) =
      G.data.toFun ω (-step 0)) :
    ∀ᵐ ω ∂D.π, F.toFun 1 ω 0 = F.toFun 0 ω 0 := by
  have hodd : OddFace (step 0) := by norm_num [OddFace, Int.odd_iff, step]
  have hX' := D.ae_translate (step 0) hX
  filter_upwards [hX', h0] with ω htrans horigin
  calc
    F.toFun 1 ω 0 = F.toFun 0 (translate (step 0) ω) (-step 0) := by
      have hc := F.covariant 1 (step 0) ω (-step 0)
      rw [phaseIncrement_eq_one_of_odd hodd] at hc
      simpa only [show (1 : Phase) + 1 = 0 by decide, neg_add_cancel] using hc.symm
    _ = G.data.toFun (translate (step 0) ω) (-step 0) := htrans
    _ = G.data.toFun ω 0 := by
      simpa only [neg_add_cancel] using G.covariant (step 0) ω (-step 0)
    _ = F.toFun 0 ω 0 := horigin.symm

/-- An active contribution in the literal zeroth dyadic band is rooted at the
same face at which its potential is evaluated.  The upper radius bound `1`
forces the component to be a singleton, and a singleton's dual fill contains
only its root. -/
theorem face_eq_seed_of_isActiveAt_dyadic_zero
    {D : StationaryModel}
    {hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω}
    {i : OddFaceIndex} {x : Lattice} {ω : Environment}
    (hi : (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt i x ω) :
    x = i.1 := by
  obtain ⟨hC, hp, hlow, hupp⟩ := hi
  change FiniteComponentAt i.1 ω at hC
  change componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 at hp
  change dyadicScale 0 < dualRadius (normalizedHeight ω) i.1 hC at hlow
  change dualRadius (normalizedHeight ω) i.1 hC ≤ 2 * dyadicScale 0 at hupp
  rw [dyadicScale_zero] at hlow hupp
  have hu : dualRadius (normalizedHeight ω) i.1 hC ≤ 1 := by linarith
  have hsingleton : complementComponent (normalizedHeight ω) i.1 = {i.1} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨seed_mem_complementComponent _ _, ?_⟩
    intro w hw
    by_contra hne
    have hr : 1 < dualRadius (normalizedHeight ω) i.1 hC :=
      SingletonComponent.one_lt_dualRadius_of_mem_ne i.2 hC hw hne
    linarith
  have hx : x ∈ dualFill (normalizedHeight ω) i.1 hC :=
    mem_dualFill_of_componentPotential_ne_zero hC hp
  rw [SingletonComponent.dualFill_singleton i.2 hsingleton hC] at hx
  exact hx

/-- The seed-saturated normalized zeroth band vanishes at the even origin on
 every environment.  No finiteness default or almost-everywhere selection is
 used in this evaluation. -/
theorem normalizedValue_dyadic_zero_origin
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (ω : Environment) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0)
      0 ω = 0 := by
  unfold AEActualBandData.normalizedValue
  apply Finset.sum_eq_zero
  intro i hi
  have hface := face_eq_seed_of_isActiveAt_dyadic_zero
    ((AEActualBandData.dyadicBand D hfinite 0).mem_components.mp hi)
  have ho : OddFace (0 : Lattice) := by rw [hface]; exact i.2
  norm_num [OddFace, Int.odd_iff] at ho

/-- If an odd face is active in the zeroth dyadic band, its normalized value
is the single normalized summand rooted at that face. -/
theorem normalizedValue_dyadic_zero_of_isActiveAt
    {D : StationaryModel}
    {hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω}
    {x : Lattice} (hx : OddFace x) {ω : Environment}
    (hi : (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt ⟨x, hx⟩ x ω) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0)
      x ω = normalizedSummand ⟨x, hx⟩ x ω := by
  let B := AEActualBandData.dyadicBand D hfinite 0
  have hc : B.components x ω = {⟨x, hx⟩} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨B.mem_components.mpr hi, ?_⟩
    intro j hj
    apply Subtype.ext
    exact (face_eq_seed_of_isActiveAt_dyadic_zero (B.mem_components.mp hj)).symm
  rw [AEActualBandData.normalizedValue, hc]
  simp only [Finset.sum_singleton, AEActualBandData.dyadicBand,
    AEActualBandData.saturated_seed]

/-- A zeroth-band active face has nonzero normalized value. -/
theorem normalizedValue_dyadic_zero_ne_zero_of_isActiveAt
    {D : StationaryModel}
    {hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω}
    {x : Lattice} (hx : OddFace x) {ω : Environment}
    (hi : (AEActualBandData.dyadicBand D hfinite 0).IsActiveAt ⟨x, hx⟩ x ω) :
    AEActualBandData.normalizedValue (AEActualBandData.dyadicBand D hfinite 0)
      x ω ≠ 0 := by
  rw [normalizedValue_dyadic_zero_of_isActiveAt hx hi]
  obtain ⟨hC, hp, hlow, hupp⟩ := hi
  change FiniteComponentAt x ω at hC
  change componentPotential (normalizedHeight ω) x hC x ≠ 0 at hp
  change dualRadius (normalizedHeight ω) x hC ≤ 2 * dyadicScale 0 at hupp
  apply normalizedSummand_ne_zero_of_cutoffActiveAt (N := 0)
  refine ⟨hC, hp, ?_⟩
  rw [dyadicScale_zero] at hupp
  simpa using hupp

end
end SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge

#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.native_phaseOne_origin_eq_phaseZero_of_origin_negX
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.face_eq_seed_of_isActiveAt_dyadic_zero
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.normalizedValue_dyadic_zero_origin
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.normalizedValue_dyadic_zero_of_isActiveAt
#check @SquareIce.InfiniteVolume.StationaryCellTrial.PhaseZeroScalarBridge.normalizedValue_dyadic_zero_ne_zero_of_isActiveAt
