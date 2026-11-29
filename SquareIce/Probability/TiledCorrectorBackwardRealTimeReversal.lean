/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardFiniteReversal
import SquareIce.Probability.RealizedClockFixedTimeReversal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Finite real-time reversal data for the backward residual

This module joins the positive-count clock-prefix product law to the actual
terminal augmented state and reversed/flipped choice sequence. The mark law
on the right is still the pushforward of the original skeleton law; the
separate annealed finite-path reversal is required to identify an adjoint law.
No infinite-clock reversal or residual/bracket comparison is asserted here.

The zero-time and zero-count formulas retain the literal spatial `start`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.TiledQuenchedOccupationClock
open SquareIce.FullPlaneWalk.TiledCorrectorQbrsumDivergenceProbability
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.PoissonRestart
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

/-- Reversal and flipping on a fixed finite choice prefix is measurable; the
unused tail is the constant default specified by `qfbReverseChoices`. -/
lemma measurable_qfbReverseChoices (N : ℕ) : Measurable (qfbReverseChoices N) := by
  unfold qfbReverseChoices
  apply measurable_pi_lambda
  intro k
  by_cases hk : k < N
  · simp only [hk, ↓reduceIte]
    exact (measurable_of_countable qfbFlipChoice).comp
      (measurable_pi_apply (N - 1 - k))
  · simp only [hk, ↓reduceIte]
    exact measurable_const

/-- The terminal augmented state together with the reversed/flipped choices.
The terminal state is the initial state for the adjoint prefix at relative
position zero. -/
def qfbTerminalReverseMark (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (N : ℕ) (C : ℕ → Choice) :
    (Environment × GridOffset U) × (ℕ → Choice) :=
  (tiledSkeletonState U a start C N, qfbReverseChoices N C)

lemma measurable_qfbTerminalReverseMark (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (N : ℕ) :
    Measurable (qfbTerminalReverseMark U a start N) := by
  exact (measurable_tiledSkeletonProcess_at U a start N).prodMk
    (measurable_qfbReverseChoices N)

/-- On the actual positive-count stratum, the reversed exponential clock
prefix and the terminal-state/reversed-choice mark have an exact product law.
This is a finite-prefix theorem, not a reversal of the whole gap sequence. -/
theorem map_reverseClockPrefix_qfbTerminalReverseMark_restrict_count
    (U : Rect) (a : Environment × GridOffset U) (start : Lattice)
    (k : ℕ) (T : ℝ) :
    ((independentQuenchedLaw a.1 start).restrict
      {z | (realizedJumpClock z.1).count T = k + 1}).map
        (fun z => (reverseClockPrefix T (rateTwoClockPrefix k z.1),
          qfbTerminalReverseMark U a start (k + 1) z.2)) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        ((skeletonLaw a.1 start).map
          (qfbTerminalReverseMark U a start (k + 1))) := by
  exact map_reversedRateTwoClockPrefix_prod_restrict_count
    (skeletonLaw a.1 start) (measurable_qfbTerminalReverseMark U a start (k + 1)) k T

/-- The finite state path depends only on the corresponding `Iic` choice
prefix, including the literal arbitrary starting position. -/
lemma qfbFiniteStatePath_prefixChoices_frestrictLe (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    qfbFiniteStatePath U a start (prefixChoices (frestrictLe k C)) (k + 1) =
      qfbFiniteStatePath U a start C (k + 1) := by
  funext j
  unfold qfbFiniteStatePath tiledSkeletonState
  congr 1
  apply walkState_congr_of_choice_prefix
  intro l hl
  have hlk : l ≤ k := by omega
  simp [prefixChoices, frestrictLe_apply, hlk]

lemma measurable_qfbFiniteStatePath_joint (U : Rect) (start : Lattice) (N : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      qfbFiniteStatePath U q.1 start q.2 N) := by
  unfold qfbFiniteStatePath
  apply measurable_pi_lambda
  intro j
  exact measurable_tiledSkeletonState_uncurry U start j.1

/-- Integration over the original skeleton, pushed to a finite state path, is
the finite sum of its outgoing-rate-weighted fixed-history observables. -/
theorem lintegral_skeleton_qfbFiniteStatePath (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (F : (Fin (k + 1 + 1) → Environment × GridOffset U) → ℝ≥0∞) :
    (∫⁻ C, F (qfbFiniteStatePath U a start C (k + 1)) ∂skeletonLaw a.1 start) =
      ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbForwardFinitePathWeight U a start (prefixChoices h) (k + 1) *
          F (qfbFiniteStatePath U a start (prefixChoices h) (k + 1)) := by
  let H : ((i : ↥(Finset.Iic k)) → Choice) → ℝ≥0∞ := fun h =>
    F (qfbFiniteStatePath U a start (prefixChoices h) (k + 1))
  have hH : Measurable H := measurable_of_countable H
  calc
    (∫⁻ C, F (qfbFiniteStatePath U a start C (k + 1)) ∂skeletonLaw a.1 start) =
        ∫⁻ C, H (frestrictLe k C) ∂skeletonLaw a.1 start := by
      apply lintegral_congr
      intro C
      exact congrArg F (qfbFiniteStatePath_prefixChoices_frestrictLe U a start C k).symm
    _ = ∫⁻ h, H h ∂(skeletonLaw a.1 start).map (frestrictLe k) :=
      (lintegral_map hH (measurable_frestrictLe k)).symm
    _ = ∑ h, H h * (skeletonLaw a.1 start).map (frestrictLe k) {h} :=
      lintegral_fintype H
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _hh
      have hprefix : frestrictLe k (prefixChoices h) = h := by
        funext i
        have hi : (i : ℕ) ≤ k := Finset.mem_Iic.mp i.2
        simp [frestrictLe_apply, prefixChoices, hi]
      calc
        H h * (skeletonLaw a.1 start).map (frestrictLe k) {h} =
            H h * (skeletonLaw a.1 start).map (frestrictLe k)
              {frestrictLe k (prefixChoices h)} := by rw [hprefix]
        _ = H h * qfbForwardFinitePathWeight U a start (prefixChoices h) (k + 1) := by
          rw [map_frestrictLe_skeletonLaw_singleton]
          rfl
        _ = _ := mul_comm _ _

/-- The original annealed finite-state-path law is exactly the accepted full
finite-history family, before any clock restriction or reversal. -/
theorem map_qfbFiniteStatePath_jointLaw_compProd_skeleton (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      qfbFiniteStatePath U q.1 start q.2 (k + 1))
        ((jointLaw D U) ⊗ₘ
          ((skeletonKernel start).comap Prod.fst measurable_fst)) =
      qfbForwardFinitePathFamilyMeasure D U start k := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hpair : Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      F (qfbFiniteStatePath U q.1 start q.2 (k + 1))) :=
    hF.comp (measurable_qfbFiniteStatePath_joint U start (k + 1))
  rw [lintegral_map hF (measurable_qfbFiniteStatePath_joint U start (k + 1)),
    Measure.lintegral_compProd hpair]
  change (∫⁻ a, ∫⁻ C, F (qfbFiniteStatePath U a start C (k + 1))
    ∂skeletonLaw a.1 start ∂jointLaw D U) = _
  simp_rw [lintegral_skeleton_qfbFiniteStatePath U _ _ _ F]
  rw [lintegral_finsetSum]
  · unfold qfbForwardFinitePathFamilyMeasure
    conv_rhs =>
      rw [← Measure.sum_fintype, lintegral_sum_measure]
      simp only [tsum_fintype]
    apply Finset.sum_congr rfl
    intro h _hh
    rw [qfbForwardFinitePathLaw, lintegral_map hF
      (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1)),
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_qfbForwardFinitePathWeight U start (prefixChoices h) (k + 1))
        (g := fun a => F (qfbFiniteStatePath U a start (prefixChoices h) (k + 1)))
        (hF.comp (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1)))]
    simp only [Pi.mul_apply]
  · intro h _hh
    exact (measurable_qfbForwardFinitePathWeight U start (prefixChoices h) (k + 1)).mul
      (hF.comp (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1)))

instance qfbForwardFinitePathLaw_sFinite (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    SFinite (qfbForwardFinitePathLaw D U start C N) := by
  unfold qfbForwardFinitePathLaw
  infer_instance

instance qfbForwardFinitePathFamilyMeasure_sFinite (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    SFinite (qfbForwardFinitePathFamilyMeasure D U start k) := by
  unfold qfbForwardFinitePathFamilyMeasure
  rw [← Measure.sum_fintype]
  infer_instance

instance qfbForwardFinitePathFamilyMeasure_isProbability (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    IsProbabilityMeasure (qfbForwardFinitePathFamilyMeasure D U start k) := by
  rw [← map_qfbFiniteStatePath_jointLaw_compProd_skeleton]
  exact Measure.isProbabilityMeasure_map
    (measurable_qfbFiniteStatePath_joint U start (k + 1)).aemeasurable

/-- Projection of the literal augmented quenched law to the full clock and
completed finite state path. The clock remains independent of the accepted
annealed finite-path family. -/
theorem map_clock_qfbFiniteStatePath_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1)))
        (tiledAugmentedQuenchedLaw D U start) =
      rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k) := by
  let hP := measurable_qfbFiniteStatePath_joint U start (k + 1)
  have hW : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1))) :=
    (measurable_fst.comp measurable_snd).prodMk (hP.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  apply Measure.ext_of_lintegral
  intro F hF
  have hFW : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      F (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1))) := hF.comp hW
  rw [lintegral_map hF hW]
  have hinner : Measurable (fun q : (Environment × GridOffset U) × RateTwoClockSpace =>
      ∫⁻ C, F (q.2, qfbFiniteStatePath U q.1 start C (k + 1))
        ∂skeletonLaw q.1.1 start) := by
    let κ' : Kernel ((Environment × GridOffset U) × RateTwoClockSpace) (ℕ → Choice) :=
      (skeletonKernel start).comap (fun q => q.1.1) (by fun_prop)
    change Measurable (fun q => ∫⁻ C,
      F (q.2, qfbFiniteStatePath U q.1 start C (k + 1)) ∂κ' q)
    apply Measurable.lintegral_kernel_prod_right
    exact hF.comp ((measurable_snd.comp measurable_fst).prodMk
      (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hproject (g : RateTwoClockSpace) :
      (∫⁻ a, ∫⁻ C, F (g, qfbFiniteStatePath U a start C (k + 1))
        ∂skeletonLaw a.1 start ∂jointLaw D U) =
        ∫⁻ p, F (g, p) ∂qfbForwardFinitePathFamilyMeasure D U start k := by
    have hgF : Measurable (fun p : Fin (k + 1 + 1) → Environment × GridOffset U =>
        F (g, p)) := hF.comp (measurable_const.prodMk measurable_id)
    have hgFP : Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
        F (g, qfbFiniteStatePath U q.1 start q.2 (k + 1))) := hgF.comp hP
    have hmap := congrArg (fun ν : Measure (Fin (k + 1 + 1) →
        Environment × GridOffset U) => ∫⁻ p, F (g, p) ∂ν)
      (map_qfbFiniteStatePath_jointLaw_compProd_skeleton D U start k)
    rw [lintegral_map hgF hP, Measure.lintegral_compProd hgFP] at hmap
    exact hmap
  calc
    (∫⁻ q, F (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1))
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ a, ∫⁻ z, F (z.1, qfbFiniteStatePath U a start z.2 (k + 1))
          ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
      rw [tiledAugmentedQuenchedLaw,
        Measure.lintegral_compProd hFW]
      simp only [tiledAugmentedQuenchedKernel_apply]
    _ = ∫⁻ a, ∫⁻ g, ∫⁻ C, F (g, qfbFiniteStatePath U a start C (k + 1))
          ∂skeletonLaw a.1 start ∂rateTwoGapLaw ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      rw [independentQuenchedLaw]
      apply lintegral_prod
      exact (hF.comp ((measurable_fst).prodMk
        (hP.comp (measurable_const.prodMk measurable_snd)))).aemeasurable
    _ = ∫⁻ g, ∫⁻ a, ∫⁻ C, F (g, qfbFiniteStatePath U a start C (k + 1))
          ∂skeletonLaw a.1 start ∂jointLaw D U ∂rateTwoGapLaw :=
      lintegral_lintegral_swap hinner.aemeasurable
    _ = ∫⁻ g, ∫⁻ p, F (g, p) ∂qfbForwardFinitePathFamilyMeasure D U start k
          ∂rateTwoGapLaw := by
      apply lintegral_congr
      intro g
      exact hproject g
    _ = _ := (lintegral_prod F hF.aemeasurable).symm

/-- The clock marginal of the literal augmented quenched law is the actual
independent rate-two gap law. -/
theorem hasLaw_clock_tiledAugmentedQuenchedLaw (D : StationaryModel) (U : Rect)
    (start : Lattice) (k : ℕ) :
    HasLaw (fun q : (Environment × GridOffset U) × QuenchedSpace => q.2.1)
      rateTwoGapLaw (tiledAugmentedQuenchedLaw D U start) := by
  have hW : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1))) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_qfbFiniteStatePath_joint U start (k + 1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  refine ⟨(measurable_fst.comp measurable_snd).aemeasurable, ?_⟩
  rw [show (fun q : (Environment × GridOffset U) × QuenchedSpace => q.2.1) =
      Prod.fst ∘ (fun q => (q.2.1,
        qfbFiniteStatePath U q.1 start q.2.2 (k + 1))) from rfl,
    ← Measure.map_map measurable_fst hW,
    map_clock_qfbFiniteStatePath_tiledAugmentedQuenchedLaw]
  exact Measure.fst_prod

/-- On the literal augmented quenched law, the measurable clock-prefix
straddle event is almost everywhere the realized positive-count event. -/
theorem ae_count_straddle_tiledAugmentedQuenchedLaw (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    {q : (Environment × GridOffset U) × QuenchedSpace |
      rateTwoClockPrefix k q.2.1 ∈ clockPrefixStraddle T} =ᵐ[
        tiledAugmentedQuenchedLaw D U start]
      {q | (realizedJumpClock q.2.1).count T = k + 1} := by
  exact (hasLaw_clock_tiledAugmentedQuenchedLaw D U start k).measurePreserving
    (measurable_fst.comp measurable_snd) |>.quasiMeasurePreserving.ae
      (ae_rateTwoClockPrefix_straddle_iff_count k T)

/-- Clock-prefix reversal composed with the accepted full finite-path reversal.
The source is the product of the actual exponential clock and the original
finite-path family; the target mark is exactly the separately constructed
adjoint reversed-history family. -/
theorem map_reverseClockPrefix_reverseFinitePathFamilyMeasure_restrict_count
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k)).restrict
      {w | (realizedJumpClock w.1).count T = k + 1}).map
        (fun w => (reverseClockPrefix T (rateTwoClockPrefix k w.1),
          w.2 ∘ Fin.rev)) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedFinitePathFamilyMeasure D U k) := by
  rw [map_reversedRateTwoClockPrefix_prod_restrict_count
    (qfbForwardFinitePathFamilyMeasure D U start k)
    (measurable_qfbReverseFiniteStatePath U (k + 1)) k T,
    map_reverse_qfbForwardFinitePathFamilyMeasure]

/-- **Real-time finite-prefix reversal on the literal augmented quenched law.**
On the actual count `k + 1` stratum, the original initial state and choices
map to the terminal state and reversed/flipped steps via the reversed state
path. Simultaneously the completed gaps and straddling full gap are reversed.
The target is the exact restricted exponential-prefix product with the m8
adjoint reversed-history family. -/
theorem map_reverseClockPrefix_reverseFiniteStatePath_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((tiledAugmentedQuenchedLaw D U start).restrict
      {q | (realizedJumpClock q.2.1).count T = k + 1}).map
        (fun q => (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
          (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev)) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedFinitePathFamilyMeasure D U k) := by
  let W : ((Environment × GridOffset U) × QuenchedSpace) →
      (RateTwoClockSpace × (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
    fun q => (q.2.1, qfbFiniteStatePath U q.1 start q.2.2 (k + 1))
  let R : (RateTwoClockSpace × (Fin (k + 1 + 1) → Environment × GridOffset U)) →
      (ClockPrefix k × (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
    fun w => (reverseClockPrefix T (rateTwoClockPrefix k w.1), w.2 ∘ Fin.rev)
  let S : Set (RateTwoClockSpace ×
      (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
    {w | rateTwoClockPrefix k w.1 ∈ clockPrefixStraddle T}
  have hW : Measurable W :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_qfbFiniteStatePath_joint U start (k + 1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hR : Measurable R :=
    ((continuous_reverseClockPrefix T).measurable.comp
      ((measurable_rateTwoClockPrefix k).comp measurable_fst)).prodMk
        ((measurable_qfbReverseFiniteStatePath U (k + 1)).comp measurable_snd)
  have hS : MeasurableSet S :=
    (measurableSet_clockPrefixStraddle T).preimage
      ((measurable_rateTwoClockPrefix k).comp measurable_fst)
  rw [← Measure.restrict_congr_set (ae_count_straddle_tiledAugmentedQuenchedLaw D U start k T)]
  change ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map (R ∘ W) = _
  have hrestricted :
      ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map W =
        (rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k)).restrict S := by
    calc
      _ = ((tiledAugmentedQuenchedLaw D U start).map W).restrict S :=
        (Measure.restrict_map hW hS).symm
      _ = _ := by
        simpa only [W] using congrArg (fun ν => ν.restrict S)
          (map_clock_qfbFiniteStatePath_tiledAugmentedQuenchedLaw D U start k)
  have hprod : S =ᵐ[rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k)]
      {w | (realizedJumpClock w.1).count T = k + 1} := by
    exact Measure.quasiMeasurePreserving_fst.ae
      (ae_rateTwoClockPrefix_straddle_iff_count k T)
  calc
    ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map (R ∘ W) =
        (((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map W).map R :=
      (Measure.map_map hR hW).symm
    _ = ((rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k)).restrict S).map R := by
      rw [hrestricted]
    _ = ((rateTwoGapLaw.prod (qfbForwardFinitePathFamilyMeasure D U start k)).restrict
        {w | (realizedJumpClock w.1).count T = k + 1}).map R := by
      rw [Measure.restrict_congr_set hprod]
    _ = _ := by
      simpa only [R] using
        (map_reverseClockPrefix_reverseFinitePathFamilyMeasure_restrict_count D U start k T)

/-- Occupation over the empty zero-length interval vanishes. -/
theorem qfbCurrentOccupation_zero (U : Rect)
    (Φ : Environment × GridOffset U → ℝ) (a : Environment × GridOffset U)
    (start : Lattice) (z : QuenchedSpace) :
    qfbCurrentOccupation U Φ a start 0 z = 0 := by
  simp [qfbCurrentOccupation]

/-- The literal backward residual vanishes at zero time on every fibre. -/
theorem qfbBackwardResidual_zero_of_realizedClock_of_realizedClock (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace) :
    qfbBackwardResidual U V a start 0 z = 0 := by
  have hcount : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2
      (realizedJumpClock z.1).first_pos
  simp [qfbBackwardResidual, qfbSignedJumpSum, qfbCurrentOccupation_zero, hcount]

/-- Before the first realized jump, occupation is the elapsed time times the
observable at the literal state obtained by translating by `start`. -/
theorem qfbCurrentOccupation_of_count_zero (U : Rect)
    (Φ : Environment × GridOffset U → ℝ) (a : Environment × GridOffset U)
    (start : Lattice) (z : QuenchedSpace) {T : ℝ} (hT : 0 ≤ T)
    (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbCurrentOccupation U Φ a start T z =
      T * Φ (jointTranslate U start a) := by
  rw [qfbCurrentOccupation_eq_holdingSum U Φ a start z hT, hcount]
  simp [JumpClock.holdingStart, tiledSkeletonState, smul_eq_mul]

/-- Before the first realized jump, the backward residual is the unfinished
adjoint drift at the literal `start`-translated initial state. -/
theorem qfbBackwardResidual_of_count_zero (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ)
    (a : Environment × GridOffset U) (start : Lattice) (z : QuenchedSpace)
    {T : ℝ} (hT : 0 ≤ T) (hcount : (realizedJumpClock z.1).count T = 0) :
    qfbBackwardResidual U V a start T z =
      -(T * qfbBackwardCompensator U V (jointTranslate U start a)) := by
  unfold qfbBackwardResidual
  rw [hcount, qfbCurrentOccupation_eq_holdingSum U
    (qfbBackwardCompensator U V) a start z hT, hcount]
  simp [qfbSignedJumpSum, JumpClock.holdingStart, tiledSkeletonState, smul_eq_mul]

/-- At `T = 0`, the literal backward residual/bracket comparison is an exact
zero equality on the original augmented quenched law. -/
theorem integral_qfbBackwardResidual_sq_zero (D : StationaryModel) (U : Rect)
    (V : Axis → (Environment × GridOffset U) → ℝ) (start : Lattice) :
    (∫ q : (Environment × GridOffset U) × QuenchedSpace,
      (qfbBackwardResidual U V q.1 start 0 q.2) ^ 2
        ∂tiledAugmentedQuenchedLaw D U start) =
      (tiledAnnealedOccupation D U
        (fun a => (qfbBackwardBracketDensity U V a : ℂ)) start 0).re := by
  simp [qfbBackwardResidual_zero_of_realizedClock_of_realizedClock, tiledAnnealedOccupation]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
