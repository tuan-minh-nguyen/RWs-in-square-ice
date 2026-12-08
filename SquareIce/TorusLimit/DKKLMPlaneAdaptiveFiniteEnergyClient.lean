import SquareIce.TorusLimit.DKKLMPlaneAdaptiveFiniteEnergy
import SquareIce.TorusLimit.DKKLMPlaneExteriorClopenClient
import SquareIce.TorusLimit.DKKLMAdaptiveRandomSetFiniteEnergyClient

set_option autoImplicit false
set_option warningAsError true

/-!
# Charged adaptive plane client

On every sufficiently large even torus, the existing exterior event charges a
positive spin at `(24,16)` or `(28,16)`.  The second probe selects the empty
region when it is positive and the singleton `{(18,16)}` otherwise.  Thus both
branches occur inside the proper charged event.  The denominator floor is
`1/2`, by the original E8 gauge flip, and the adaptive exponent is one.

Compactness gives a weak cluster of the increasing original-E8 plane sequence
with a positive limiting denominator and conditional all-plus mass at least
`1/32`.  This is not the intended full-plane law or a highest-path estimate.
-/

open scoped BigOperators ENNReal NNReal Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneAdaptiveFiniteEnergy.Client

open InfiniteVolume OddSpinCompletion SignedEdgeLaws ProjectedSignedLaw
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.AdaptiveRandomSetFiniteEnergy
open SquareIce.TorusLimit.DKKLMAuxiliary.PlaneAdaptiveFiniteEnergy
open SquareIce.TorusLimit.DKKLMAuxiliary.ProtectiveFiniteFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.General.Client

noncomputable section

/-- The exterior probe selecting one of the two stopped regions. -/
def probePositiveEvent : Set PlaneSpinState := {s | planeSpin s positiveFace = true}

lemma isClopen_probePositiveEvent : IsClopen probePositiveEvent := by
  have heq : probePositiveEvent = planeAllPlusEvent {positiveFace} := by
    ext s
    simp [probePositiveEvent, planeAllPlusEvent]
  rw [heq]
  exact isClopen_planeAllPlusEvent _

/-- A genuinely sample-dependent stopped region on the plane carrier. -/
def probeRegion (s : PlaneSpinState) : Finset Lattice :=
  if planeSpin s positiveFace = true then ∅ else {targetFace}

lemma probeRegion_of_positive {s : PlaneSpinState}
    (hs : planeSpin s positiveFace = true) : probeRegion s = ∅ := by
  simp [probeRegion, hs]

lemma probeRegion_of_not_positive {s : PlaneSpinState}
    (hs : ¬ planeSpin s positiveFace = true) : probeRegion s = {targetFace} := by
  simp [probeRegion, hs]

lemma probeRegion_even : ∀ s ∈ chargedEvent, ∀ z ∈ probeRegion s, EvenFace z := by
  intro s _hs z hz
  by_cases hp : planeSpin s positiveFace = true
  · simp [probeRegion, hp] at hz
  · have hzt : z = targetFace := by simpa [probeRegion, hp] using hz
    rw [hzt]
    exact targetFace_even

lemma probeRegion_card_le_one : ∀ s ∈ chargedEvent, (probeRegion s).card ≤ 1 := by
  intro s _hs
  by_cases hp : planeSpin s positiveFace = true <;> simp [probeRegion, hp]

/-- The charged numerator is a finite union of adaptive selection cells, not
one fixed exterior cell pretending to encode the stopping rule. -/
theorem charged_adaptive_inter_eq :
    chargedEvent ∩ planeAdaptiveAllPlusEvent probeRegion =
      (chargedEvent ∩ probePositiveEvent) ∪
        ((chargedEvent ∩ probePositiveEventᶜ) ∩ planeAllPlusEvent {targetFace}) := by
  ext s
  constructor
  · rintro ⟨hC, hplus⟩
    by_cases hp : planeSpin s positiveFace = true
    · exact Or.inl ⟨hC, hp⟩
    · refine Or.inr ⟨⟨hC, hp⟩, ?_⟩
      intro z hz
      apply hplus
      simpa [probeRegion, hp] using hz
  · rintro (⟨hC, hp⟩ | ⟨⟨hC, hp⟩, hplus⟩)
    · refine ⟨hC, ?_⟩
      intro z hz
      change planeSpin s positiveFace = true at hp
      simp [probeRegion, hp] at hz
    · refine ⟨hC, ?_⟩
      intro z hz
      change ¬ planeSpin s positiveFace = true at hp
      have hzt : z = targetFace := by simpa [probeRegion, hp] using hz
      rw [hzt]
      exact hplus targetFace (by simp)

lemma isClopen_charged_adaptive_inter :
    IsClopen (chargedEvent ∩ planeAdaptiveAllPlusEvent probeRegion) := by
  rw [charged_adaptive_inter_eq]
  exact ((isClopen_planePatternEvent chargedCoordinates chargedPatterns).inter
    isClopen_probePositiveEvent).union
      (((isClopen_planePatternEvent chargedCoordinates chargedPatterns).inter
        isClopen_probePositiveEvent.compl).inter (isClopen_planeAllPlusEvent _))

lemma probe_residue_even {L : ℕ} [NeZero L] (hLlarge : (32 : ℤ) ≤ L) :
    EvenFace (vertexRep L (vertexMod L positiveFace)) := by
  rw [vertexRep_positiveFace_of_large hLlarge]
  exact positiveFace_even

lemma negative_residue_even {L : ℕ} [NeZero L] (hLlarge : (32 : ℤ) ≤ L) :
    EvenFace (vertexRep L (vertexMod L negativeFace)) := by
  rw [vertexRep_negativeFace_of_large hLlarge]
  exact negativeFace_even

lemma probe_residue_ne_target {L : ℕ} [NeZero L] (hLlarge : (32 : ℤ) ≤ L) :
    vertexMod L positiveFace ≠ vertexMod L targetFace := by
  intro h
  have hr := congrArg (vertexRep L) h
  rw [vertexRep_positiveFace_of_large hLlarge, vertexRep_targetFace_of_large hLlarge] at hr
  norm_num [positiveFace, targetFace] at hr

lemma negative_residue_ne_target {L : ℕ} [NeZero L] (hLlarge : (32 : ℤ) ≤ L) :
    vertexMod L negativeFace ≠ vertexMod L targetFace := by
  intro h
  have hr := congrArg (vertexRep L) h
  rw [vertexRep_negativeFace_of_large hLlarge, vertexRep_targetFace_of_large hLlarge] at hr
  norm_num [negativeFace, targetFace] at hr

/-- Literal finite-volume stability: equality of every off-region even spin
and every off-region auxiliary edge square preserves both charging and the
realized stopped region.  Edge equality is consumed by `CellStable`; only the
spin part is needed by this particular probe. -/
theorem charged_lifted_cellStable {L : ℕ} [NeZero L]
    (hL : Even L) (hLlarge : (32 : ℤ) ≤ L) :
    ∀ T, CellStable (planeOfState ⁻¹' chargedEvent) (liftedRegion L probeRegion) T := by
  intro T a b hs _he
  have hregion (x : State L) :
      liftedRegion L probeRegion x = ∅ ∨
        liftedRegion L probeRegion x = {vertexMod L targetFace} := by
    by_cases hp : planeSpin (planeOfState x) positiveFace = true
    · exact Or.inl (by simp [liftedRegion, probeRegion, hp, planeResidues])
    · exact Or.inr (by simp [liftedRegion, probeRegion, hp, planeResidues])
  have stable_of_off
      (hpOff : vertexMod L positiveFace ∉ T)
      (hnOff : vertexMod L negativeFace ∉ T) :
      ((a ∈ planeOfState ⁻¹' chargedEvent ∧ liftedRegion L probeRegion a = T) ↔
        (b ∈ planeOfState ⁻¹' chargedEvent ∧ liftedRegion L probeRegion b = T)) := by
    have hpSpin : planeSpin (planeOfState a) positiveFace =
        planeSpin (planeOfState b) positiveFace := by
      rw [planeSpin_planeOfState hL positiveFace_even a,
        planeSpin_planeOfState hL positiveFace_even b]
      exact hs _ (probe_residue_even hLlarge) hpOff
    have hnSpin : planeSpin (planeOfState a) negativeFace =
        planeSpin (planeOfState b) negativeFace := by
      rw [planeSpin_planeOfState hL negativeFace_even a,
        planeSpin_planeOfState hL negativeFace_even b]
      exact hs _ (negative_residue_even hLlarge) hnOff
    have hCeq : (planeOfState a ∈ chargedEvent ↔ planeOfState b ∈ chargedEvent) := by
      change (planeSpin (planeOfState a) negativeFace = true ∨
        planeSpin (planeOfState a) positiveFace = true) ↔
        (planeSpin (planeOfState b) negativeFace = true ∨
          planeSpin (planeOfState b) positiveFace = true)
      rw [hnSpin, hpSpin]
    have hReq : liftedRegion L probeRegion a = liftedRegion L probeRegion b := by
      unfold liftedRegion probeRegion
      rw [hpSpin]
    change ((planeOfState a ∈ chargedEvent ∧ liftedRegion L probeRegion a = T) ↔
      (planeOfState b ∈ chargedEvent ∧ liftedRegion L probeRegion b = T))
    rw [hCeq, hReq]
  by_cases hT : T = ∅
  · subst T
    exact stable_of_off (by simp) (by simp)
  · by_cases hTs : T = {vertexMod L targetFace}
    · subst T
      exact stable_of_off (by simp [probe_residue_ne_target hLlarge])
        (by simp [negative_residue_ne_target hLlarge])
    · have haR : liftedRegion L probeRegion a ≠ T := by
        rcases hregion a with ha | ha
        · simpa [ha] using Ne.symm hT
        · simpa [ha] using Ne.symm hTs
      have hbR : liftedRegion L probeRegion b ≠ T := by
        rcases hregion b with hb | hb
        · simpa [hb] using Ne.symm hT
        · simpa [hb] using Ne.symm hTs
      change ((planeOfState a ∈ chargedEvent ∧ liftedRegion L probeRegion a = T) ↔
        (planeOfState b ∈ chargedEvent ∧ liftedRegion L probeRegion b = T))
      simp [haR, hbR]

lemma e8Plane_charged_pos {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)] :
    0 < (e8PlaneProbability L 1 le_rfl : Measure PlaneSpinState).real chargedEvent := by
  exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (one_half_le_measureReal_chargedEvent (measurePreserving_planeGaugeFlip_e8Plane 1 le_rfl))

/-- Every sufficiently large member of the actual increasing plane sequence
has the exact normalized adaptive estimate. -/
theorem eventually_e8Sequence_charged_adaptive_ratio :
    ∀ᶠ k in atTop, (1 : ℝ) / 32 ≤
      (e8Sequence k : Measure PlaneSpinState).real
        (chargedEvent ∩ planeAdaptiveAllPlusEvent probeRegion) /
      (e8Sequence k : Measure PlaneSpinState).real chargedEvent := by
  filter_upwards [eventually_ge_atTop 15] with k hk
  have hL : Even (2 * (k + 1)) := ⟨k + 1, by omega⟩
  have hLlarge : (32 : ℤ) ≤ (2 * (k + 1) : ℕ) := by
    exact_mod_cast (show (32 : ℕ) ≤ 2 * (k + 1) by omega)
  have hmain := inv_mul_le_e8Plane_adaptiveAllPlus_div
    (L := 2 * (k + 1)) hL 1 le_rfl chargedEvent probeRegion probeRegion_even
    (charged_lifted_cellStable hL hLlarge) 1 probeRegion_card_le_one
    (isClopen_planePatternEvent chargedCoordinates chargedPatterns)
    isClopen_charged_adaptive_inter e8Plane_charged_pos
  norm_num at hmain ⊢
  exact hmain

/-- An actual weak cluster of the increasing original-E8 carriers, with a
strictly positive charged denominator and the adaptive conditional bound. -/
theorem exists_charged_adaptive_e8Plane_cluster :
    ∃ (π : ProbabilityMeasure PlaneSpinState) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (e8Sequence ∘ φ) atTop (𝓝 π) ∧
      0 < (π : Measure PlaneSpinState).real chargedEvent ∧
      (1 : ℝ) / 32 ≤ (π : Measure PlaneSpinState).real
        (chargedEvent ∩ planeAdaptiveAllPlusEvent probeRegion) /
      (π : Measure PlaneSpinState).real chargedEvent := by
  obtain ⟨π, φ, hφ, hπ⟩ := SeqCompactSpace.tendsto_subseq e8Sequence
  have hK := SquareIce.RaySpinka.LimitCoupling.tendsto_measureReal_of_isClopen hπ
    (isClopen_planePatternEvent chargedCoordinates chargedPatterns)
  have hfloor : ∀ᶠ k in atTop, (1 : ℝ) / 2 ≤
      ((e8Sequence ∘ φ) k : Measure PlaneSpinState).real chargedEvent :=
    Filter.Eventually.of_forall (fun k => one_half_le_e8Sequence_chargedEvent (φ k))
  have hpos : 0 < (π : Measure PlaneSpinState).real chargedEvent :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ge_of_tendsto hK hfloor)
  refine ⟨π, φ, hφ, hπ, hpos, ?_⟩
  apply le_plane_adaptive_ratio_of_tendsto hπ chargedEvent probeRegion
    (isClopen_planePatternEvent chargedCoordinates chargedPatterns)
    isClopen_charged_adaptive_inter (1 / 32) (1 / 2) (by norm_num) hfloor
  exact hφ.tendsto_atTop.eventually eventually_e8Sequence_charged_adaptive_ratio

lemma original_plane_negative :
    planeSpin (planeOfState (includeZeroWinding finiteState)) negativeFace = false := by
  rw [planeSpin_planeOfState (by decide) negativeFace_even]
  change torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 negativeFace) = false
  rw [torusSpin_finiteState_vertexMod negativeFace_even,
    finiteSpin_of_mem_inner negativeFace (by simp [negativeFace, innerCircuit])]

lemma original_plane_positive :
    planeSpin (planeOfState (includeZeroWinding finiteState)) positiveFace = true := by
  rw [planeSpin_planeOfState (by decide) positiveFace_even]
  change torusSpin (includeZeroWinding finiteState).1 (vertexMod 32 positiveFace) = true
  rw [torusSpin_finiteState_vertexMod positiveFace_even,
    finiteSpin_of_mem_outer positiveFace (by simp [positiveFace, outerCircuit])]

lemma opposite_plane_positive :
    planeSpin (planeOfState oppositeState) positiveFace = false := by
  rw [planeSpin_planeOfState (by decide) positiveFace_even]
  exact oppositeState_positiveFace_spin

lemma opposite_plane_negative :
    planeSpin (planeOfState oppositeState) negativeFace = true := by
  have h := planeSpin_planeGaugeFlip
    (planeOfState (includeZeroWinding finiteState)) negativeFace
  change planeSpin (planeOfState oppositeState) negativeFace =
    !planeSpin (planeOfState (includeZeroWinding finiteState)) negativeFace at h
  rw [h, original_plane_negative]
  rfl

/-- Two actual supported E8 atoms charge the proper exterior event and realize
respectively the empty and singleton stopped regions. -/
theorem actual_charged_branches :
    ∃ a b : State 32,
      a ∈ (e8PMF 32 1 le_rfl).support ∧ b ∈ (e8PMF 32 1 le_rfl).support ∧
      planeOfState a ∈ chargedEvent ∧ planeOfState b ∈ chargedEvent ∧
      probeRegion (planeOfState a) = ∅ ∧ probeRegion (planeOfState b) = {targetFace} := by
  refine ⟨includeZeroWinding finiteState, oppositeState, finiteState_e8_support,
    oppositeState_e8_support, Or.inr original_plane_positive,
    Or.inl opposite_plane_negative, probeRegion_of_positive original_plane_positive,
    probeRegion_of_not_positive ?_⟩
  rw [opposite_plane_positive]
  decide

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneAdaptiveFiniteEnergy.Client
