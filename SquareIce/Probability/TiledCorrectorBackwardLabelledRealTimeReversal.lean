/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.TiledCorrectorBackwardRealTimeReversal

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Choice-labelled finite real-time reversal

The state-only reversal does not forget information in this labelled version:
the finite choice prefix is retained alongside the finite state path. Fixed
history reversal carries the deterministic choice coordinate through the same
annealed detailed-balance calculation. Thus terminal-anchored adjoint residuals
that depend on both states and choices can be transported.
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

/-- The full choice sequence obtained by extending the `Iic k` prefix by the
standard default. Only this finite prefix enters the length `k+1` path. -/
def qfbFiniteChoicePrefix (k : ℕ) (C : ℕ → Choice) : ℕ → Choice :=
  prefixChoices (frestrictLe k C)

lemma measurable_qfbFiniteChoicePrefix (k : ℕ) :
    Measurable (qfbFiniteChoicePrefix k) := by
  unfold qfbFiniteChoicePrefix prefixChoices
  apply measurable_pi_lambda
  intro j
  by_cases hj : j ≤ k
  · simp only [hj, ↓reduceDIte]
    exact measurable_pi_apply j
  · simp only [hj, ↓reduceDIte]
    exact measurable_const

/-- Reversing the finite-prefix extension is exactly reversing the original
choice sequence; values outside the completed prefix are the same default. -/
theorem qfbReverseChoices_qfbFiniteChoicePrefix (N : ℕ) (C : ℕ → Choice) (k : ℕ)
    (hN : N = k + 1) :
    qfbReverseChoices N (qfbFiniteChoicePrefix k C) = qfbReverseChoices N C := by
  subst N
  funext j
  by_cases hj : j < k + 1
  · simp [qfbReverseChoices, hj, qfbFiniteChoicePrefix, prefixChoices,
      frestrictLe_apply]
  · simp [qfbReverseChoices, hj]

lemma measurable_qfbFiniteChoicePrefix_path_joint (U : Rect) (start : Lattice) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      (qfbFiniteChoicePrefix k q.2, qfbFiniteStatePath U q.1 start q.2 (k + 1))) :=
  (measurable_qfbFiniteChoicePrefix k).comp measurable_snd |>.prodMk
    (measurable_qfbFiniteStatePath_joint U start (k + 1))

/-- A fixed-history original finite path law retaining its choice coordinate. -/
noncomputable def qfbForwardLabelledFinitePathLaw (D : StationaryModel)
    (U : Rect) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    Measure ((ℕ → Choice) × (Fin (N + 1) → Environment × GridOffset U)) :=
  Measure.map (fun a => (C, qfbFiniteStatePath U a start C N))
    ((jointLaw D U).withDensity (fun a => qfbForwardFinitePathWeight U a start C N))

/-- A fixed-history adjoint finite path law retaining its choice coordinate. -/
noncomputable def qfbAdjointLabelledFinitePathLaw (D : StationaryModel)
    (U : Rect) (C : ℕ → Choice) (N : ℕ) :
    Measure ((ℕ → Choice) × (Fin (N + 1) → Environment × GridOffset U)) :=
  Measure.map (fun b => (C, qfbFiniteStatePath U b 0 C N))
    ((jointLaw D U).withDensity (fun b => qfbAdjointFinitePathWeight U b 0 C N))

/-- Fixed-history annealed reversal retaining the full choice coordinate. -/
theorem map_reverse_qfbForwardLabelledFinitePathLaw (D : StationaryModel)
    (U : Rect) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    Measure.map (fun x : (ℕ → Choice) ×
        (Fin (N + 1) → Environment × GridOffset U) =>
          (qfbReverseChoices N x.1, x.2 ∘ Fin.rev))
      (qfbForwardLabelledFinitePathLaw D U start C N) =
        qfbAdjointLabelledFinitePathLaw D U (qfbReverseChoices N C) N := by
  have hsource : Measurable (fun a => (C, qfbFiniteStatePath U a start C N)) :=
    measurable_const.prodMk (measurable_qfbFiniteStatePath U start C N)
  have htarget : Measurable (fun b =>
      (qfbReverseChoices N C, qfbFiniteStatePath U b 0 (qfbReverseChoices N C) N)) :=
    measurable_const.prodMk (measurable_qfbFiniteStatePath U 0 (qfbReverseChoices N C) N)
  have hrev : Measurable (fun x : (ℕ → Choice) ×
      (Fin (N + 1) → Environment × GridOffset U) =>
        (qfbReverseChoices N x.1, x.2 ∘ Fin.rev)) :=
    ((measurable_qfbReverseChoices N).comp measurable_fst).prodMk
      ((measurable_qfbReverseFiniteStatePath U N).comp measurable_snd)
  apply Measure.ext_of_lintegral
  intro F hF
  have hFR : Measurable (fun x : (ℕ → Choice) ×
      (Fin (N + 1) → Environment × GridOffset U) =>
        F (qfbReverseChoices N x.1, x.2 ∘ Fin.rev)) := hF.comp hrev
  have hG : Measurable (fun p : Fin (N + 1) → Environment × GridOffset U =>
      F (qfbReverseChoices N C, p)) := hF.comp (measurable_const.prodMk measurable_id)
  rw [qfbForwardLabelledFinitePathLaw, qfbAdjointLabelledFinitePathLaw,
    lintegral_map hF hrev, lintegral_map hFR hsource,
    lintegral_map hF htarget,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_qfbForwardFinitePathWeight U start C N)
      (g := fun a => F (qfbReverseChoices N C,
        qfbFiniteStatePath U a start C N ∘ Fin.rev))
      (hG.comp (measurable_qfbReverseFiniteStatePath U N |>.comp
        (measurable_qfbFiniteStatePath U start C N))),
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_qfbAdjointFinitePathWeight U 0 (qfbReverseChoices N C) N)
      (g := fun b => F (qfbReverseChoices N C,
        qfbFiniteStatePath U b 0 (qfbReverseChoices N C) N))
      (hG.comp (measurable_qfbFiniteStatePath U 0 (qfbReverseChoices N C) N))]
  simpa only [Pi.mul_apply] using
    (lintegral_qfbFinitePath_reverse D U start C N hG)

/-- The complete original choice-labelled finite-history family. -/
noncomputable def qfbForwardLabelledFinitePathFamilyMeasure (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    Measure ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
  ∑ h : (i : ↥(Finset.Iic k)) → Choice,
    qfbForwardLabelledFinitePathLaw D U start (prefixChoices h) (k + 1)

/-- The complete adjoint choice-labelled reversed-history family. -/
noncomputable def qfbAdjointReversedLabelledFinitePathFamilyMeasure
    (D : StationaryModel) (U : Rect) (k : ℕ) :
    Measure ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
  ∑ h : (i : ↥(Finset.Iic k)) → Choice,
    qfbAdjointLabelledFinitePathLaw D U
      (qfbReverseChoices (k + 1) (prefixChoices h)) (k + 1)

/-- Full finite-history reversal retaining choices and states. -/
theorem map_reverse_qfbForwardLabelledFinitePathFamilyMeasure
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun x : (ℕ → Choice) ×
        (Fin (k + 1 + 1) → Environment × GridOffset U) =>
          (qfbReverseChoices (k + 1) x.1, x.2 ∘ Fin.rev))
      (qfbForwardLabelledFinitePathFamilyMeasure D U start k) =
        qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k := by
  have hrev : Measurable (fun x : (ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U) =>
        (qfbReverseChoices (k + 1) x.1, x.2 ∘ Fin.rev)) :=
    ((measurable_qfbReverseChoices (k + 1)).comp measurable_fst).prodMk
      ((measurable_qfbReverseFiniteStatePath U (k + 1)).comp measurable_snd)
  unfold qfbForwardLabelledFinitePathFamilyMeasure
    qfbAdjointReversedLabelledFinitePathFamilyMeasure
  rw [Measure.map_finset_sum' hrev.aemeasurable]
  apply Finset.sum_congr rfl
  intro h _hh
  exact map_reverse_qfbForwardLabelledFinitePathLaw D U start (prefixChoices h) (k + 1)

/-- Integration over the original skeleton into the choice-labelled path is
the outgoing-rate-weighted finite sum over histories. -/
theorem lintegral_skeleton_qfbLabelledFinitePath (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (F : ((ℕ → Choice) × (Fin (k + 1 + 1) → Environment × GridOffset U)) → ℝ≥0∞) :
    (∫⁻ C, F (qfbFiniteChoicePrefix k C, qfbFiniteStatePath U a start C (k + 1))
      ∂skeletonLaw a.1 start) =
      ∑ h : (i : ↥(Finset.Iic k)) → Choice,
        qfbForwardFinitePathWeight U a start (prefixChoices h) (k + 1) *
          F (prefixChoices h, qfbFiniteStatePath U a start (prefixChoices h) (k + 1)) := by
  let H : ((i : ↥(Finset.Iic k)) → Choice) → ℝ≥0∞ := fun h =>
    F (prefixChoices h, qfbFiniteStatePath U a start (prefixChoices h) (k + 1))
  have hH : Measurable H := measurable_of_countable H
  calc
    (∫⁻ C, F (qfbFiniteChoicePrefix k C, qfbFiniteStatePath U a start C (k + 1))
        ∂skeletonLaw a.1 start) =
        ∫⁻ C, H (frestrictLe k C) ∂skeletonLaw a.1 start := by
      apply lintegral_congr
      intro C
      exact congrArg F (congrArg (qfbFiniteChoicePrefix k C, ·)
        (qfbFiniteStatePath_prefixChoices_frestrictLe U a start C k).symm)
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

/-- The original annealed law of finite choices and finite states is exactly
the choice-labelled forward family. -/
theorem map_qfbLabelledFinitePath_jointLaw_compProd_skeleton
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      (qfbFiniteChoicePrefix k q.2, qfbFiniteStatePath U q.1 start q.2 (k + 1)))
        ((jointLaw D U) ⊗ₘ ((skeletonKernel start).comap Prod.fst measurable_fst)) =
      qfbForwardLabelledFinitePathFamilyMeasure D U start k := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hpair : Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
      F (qfbFiniteChoicePrefix k q.2, qfbFiniteStatePath U q.1 start q.2 (k + 1))) :=
    hF.comp (measurable_qfbFiniteChoicePrefix_path_joint U start k)
  rw [lintegral_map hF (measurable_qfbFiniteChoicePrefix_path_joint U start k),
    Measure.lintegral_compProd hpair]
  change (∫⁻ a, ∫⁻ C, F (qfbFiniteChoicePrefix k C,
    qfbFiniteStatePath U a start C (k + 1)) ∂skeletonLaw a.1 start ∂jointLaw D U) = _
  simp_rw [lintegral_skeleton_qfbLabelledFinitePath U _ _ _ F]
  rw [lintegral_finsetSum]
  · unfold qfbForwardLabelledFinitePathFamilyMeasure
    conv_rhs =>
      rw [← Measure.sum_fintype, lintegral_sum_measure]
      simp only [tsum_fintype]
    apply Finset.sum_congr rfl
    intro h _hh
    rw [qfbForwardLabelledFinitePathLaw, lintegral_map hF
      (measurable_const.prodMk
        (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1))),
      lintegral_withDensity_eq_lintegral_mul _
        (measurable_qfbForwardFinitePathWeight U start (prefixChoices h) (k + 1))
        (g := fun a => F (prefixChoices h,
          qfbFiniteStatePath U a start (prefixChoices h) (k + 1)))
        (hF.comp (measurable_const.prodMk
          (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1))))]
    simp only [Pi.mul_apply]
  · intro h _hh
    exact (measurable_qfbForwardFinitePathWeight U start (prefixChoices h) (k + 1)).mul
      (hF.comp (measurable_const.prodMk
        (measurable_qfbFiniteStatePath U start (prefixChoices h) (k + 1))))

instance qfbForwardLabelledFinitePathLaw_sFinite (D : StationaryModel)
    (U : Rect) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    SFinite (qfbForwardLabelledFinitePathLaw D U start C N) := by
  unfold qfbForwardLabelledFinitePathLaw
  infer_instance

instance qfbForwardLabelledFinitePathFamilyMeasure_sFinite (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    SFinite (qfbForwardLabelledFinitePathFamilyMeasure D U start k) := by
  unfold qfbForwardLabelledFinitePathFamilyMeasure
  rw [← Measure.sum_fintype]
  infer_instance

instance qfbAdjointLabelledFinitePathLaw_sFinite (D : StationaryModel)
    (U : Rect) (C : ℕ → Choice) (N : ℕ) :
    SFinite (qfbAdjointLabelledFinitePathLaw D U C N) := by
  unfold qfbAdjointLabelledFinitePathLaw
  infer_instance

instance qfbAdjointReversedLabelledFinitePathFamilyMeasure_sFinite
    (D : StationaryModel) (U : Rect) (k : ℕ) :
    SFinite (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  unfold qfbAdjointReversedLabelledFinitePathFamilyMeasure
  rw [← Measure.sum_fintype]
  infer_instance

/-- The actual law's full clock and choice-labelled finite path are the
independent product of the rate-two clock and forward labelled family. -/
theorem map_clock_qfbLabelledFinitePath_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.2.1, (qfbFiniteChoicePrefix k q.2.2,
        qfbFiniteStatePath U q.1 start q.2.2 (k + 1))))
      (tiledAugmentedQuenchedLaw D U start) =
      rateTwoGapLaw.prod (qfbForwardLabelledFinitePathFamilyMeasure D U start k) := by
  let hP := measurable_qfbFiniteChoicePrefix_path_joint U start k
  have hW : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (q.2.1, (qfbFiniteChoicePrefix k q.2.2,
        qfbFiniteStatePath U q.1 start q.2.2 (k + 1)))) :=
    (measurable_fst.comp measurable_snd).prodMk (hP.comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  apply Measure.ext_of_lintegral
  intro F hF
  have hFW : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      F (q.2.1, (qfbFiniteChoicePrefix k q.2.2,
        qfbFiniteStatePath U q.1 start q.2.2 (k + 1)))) := hF.comp hW
  rw [lintegral_map hF hW]
  have hinner : Measurable (fun q : (Environment × GridOffset U) × RateTwoClockSpace =>
      ∫⁻ C, F (q.2, (qfbFiniteChoicePrefix k C,
        qfbFiniteStatePath U q.1 start C (k + 1))) ∂skeletonLaw q.1.1 start) := by
    let κ' : Kernel ((Environment × GridOffset U) × RateTwoClockSpace) (ℕ → Choice) :=
      (skeletonKernel start).comap (fun q => q.1.1) (by fun_prop)
    change Measurable (fun q => ∫⁻ C, F (q.2, (qfbFiniteChoicePrefix k C,
      qfbFiniteStatePath U q.1 start C (k + 1))) ∂κ' q)
    apply Measurable.lintegral_kernel_prod_right
    exact hF.comp ((measurable_snd.comp measurable_fst).prodMk
      (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hproject (g : RateTwoClockSpace) :
      (∫⁻ a, ∫⁻ C, F (g, (qfbFiniteChoicePrefix k C,
        qfbFiniteStatePath U a start C (k + 1))) ∂skeletonLaw a.1 start ∂jointLaw D U) =
        ∫⁻ p, F (g, p) ∂qfbForwardLabelledFinitePathFamilyMeasure D U start k := by
    have hgF : Measurable (fun p : (ℕ → Choice) ×
        (Fin (k + 1 + 1) → Environment × GridOffset U) => F (g, p)) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have hgFP : Measurable (fun q : (Environment × GridOffset U) × (ℕ → Choice) =>
        F (g, (qfbFiniteChoicePrefix k q.2,
          qfbFiniteStatePath U q.1 start q.2 (k + 1)))) := hgF.comp hP
    have hmap := congrArg (fun ν : Measure ((ℕ → Choice) ×
        (Fin (k + 1 + 1) → Environment × GridOffset U)) => ∫⁻ p, F (g, p) ∂ν)
      (map_qfbLabelledFinitePath_jointLaw_compProd_skeleton D U start k)
    rw [lintegral_map hgF hP, Measure.lintegral_compProd hgFP] at hmap
    exact hmap
  calc
    (∫⁻ q, F (q.2.1, (qfbFiniteChoicePrefix k q.2.2,
        qfbFiniteStatePath U q.1 start q.2.2 (k + 1)))
        ∂tiledAugmentedQuenchedLaw D U start) =
        ∫⁻ a, ∫⁻ z, F (z.1, (qfbFiniteChoicePrefix k z.2,
          qfbFiniteStatePath U a start z.2 (k + 1)))
          ∂independentQuenchedLaw a.1 start ∂jointLaw D U := by
      rw [tiledAugmentedQuenchedLaw, Measure.lintegral_compProd hFW]
      simp only [tiledAugmentedQuenchedKernel_apply]
    _ = ∫⁻ a, ∫⁻ g, ∫⁻ C, F (g, (qfbFiniteChoicePrefix k C,
          qfbFiniteStatePath U a start C (k + 1)))
          ∂skeletonLaw a.1 start ∂rateTwoGapLaw ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      rw [independentQuenchedLaw]
      apply lintegral_prod
      exact (hF.comp ((measurable_fst).prodMk
        (hP.comp (measurable_const.prodMk measurable_snd)))).aemeasurable
    _ = ∫⁻ g, ∫⁻ a, ∫⁻ C, F (g, (qfbFiniteChoicePrefix k C,
          qfbFiniteStatePath U a start C (k + 1)))
          ∂skeletonLaw a.1 start ∂jointLaw D U ∂rateTwoGapLaw :=
      lintegral_lintegral_swap hinner.aemeasurable
    _ = ∫⁻ g, ∫⁻ p, F (g, p) ∂qfbForwardLabelledFinitePathFamilyMeasure D U start k
          ∂rateTwoGapLaw := by
      apply lintegral_congr
      intro g
      exact hproject g
    _ = _ := (lintegral_prod F hF.aemeasurable).symm

/-- Restricted clock reversal times the choice-labelled family whose mark is
simultaneously flipped/reversed in choices and states. -/
theorem map_reverseClockPrefix_reverseLabelledFinitePathFamilyMeasure_restrict_count
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((rateTwoGapLaw.prod (qfbForwardLabelledFinitePathFamilyMeasure D U start k)).restrict
      {w | (realizedJumpClock w.1).count T = k + 1}).map
        (fun w => (reverseClockPrefix T (rateTwoClockPrefix k w.1),
          (qfbReverseChoices (k + 1) w.2.1, w.2.2 ∘ Fin.rev))) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  have hmark : Measurable (fun x : (ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U) =>
        (qfbReverseChoices (k + 1) x.1, x.2 ∘ Fin.rev)) :=
    ((measurable_qfbReverseChoices (k + 1)).comp measurable_fst).prodMk
      ((measurable_qfbReverseFiniteStatePath U (k + 1)).comp measurable_snd)
  rw [map_reversedRateTwoClockPrefix_prod_restrict_count
    (qfbForwardLabelledFinitePathFamilyMeasure D U start k) hmark k T,
    map_reverse_qfbForwardLabelledFinitePathFamilyMeasure]

/-- Positive-count reversal on the literal augmented quenched law, retaining
both the finite choice prefix and the complete finite state path. -/
theorem map_reverseClockPrefix_reverseLabelledFinitePath_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((tiledAugmentedQuenchedLaw D U start).restrict
      {q | (realizedJumpClock q.2.1).count T = k + 1}).map
        (fun q => (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
          (qfbReverseChoices (k + 1) (qfbFiniteChoicePrefix k q.2.2),
            (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev))) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  let W : ((Environment × GridOffset U) × QuenchedSpace) →
      (RateTwoClockSpace × ((ℕ → Choice) ×
        (Fin (k + 1 + 1) → Environment × GridOffset U))) :=
    fun q => (q.2.1, (qfbFiniteChoicePrefix k q.2.2,
      qfbFiniteStatePath U q.1 start q.2.2 (k + 1)))
  let R : (RateTwoClockSpace × ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U))) →
      (ClockPrefix k × ((ℕ → Choice) ×
        (Fin (k + 1 + 1) → Environment × GridOffset U))) :=
    fun w => (reverseClockPrefix T (rateTwoClockPrefix k w.1),
      (qfbReverseChoices (k + 1) w.2.1, w.2.2 ∘ Fin.rev))
  let S : Set (RateTwoClockSpace × ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U))) :=
    {w | rateTwoClockPrefix k w.1 ∈ clockPrefixStraddle T}
  have hW : Measurable W :=
    (measurable_fst.comp measurable_snd).prodMk
      ((measurable_qfbFiniteChoicePrefix_path_joint U start k).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hR : Measurable R :=
    ((continuous_reverseClockPrefix T).measurable.comp
      ((measurable_rateTwoClockPrefix k).comp measurable_fst)).prodMk
      (((measurable_qfbReverseChoices (k + 1)).comp
        (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_qfbReverseFiniteStatePath U (k + 1)).comp
        (measurable_snd.comp measurable_snd)))
  have hS : MeasurableSet S :=
    (measurableSet_clockPrefixStraddle T).preimage
      ((measurable_rateTwoClockPrefix k).comp measurable_fst)
  rw [← Measure.restrict_congr_set (ae_count_straddle_tiledAugmentedQuenchedLaw D U start k T)]
  change ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map (R ∘ W) = _
  have hrestricted :
      ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map W =
        (rateTwoGapLaw.prod
          (qfbForwardLabelledFinitePathFamilyMeasure D U start k)).restrict S := by
    calc
      _ = ((tiledAugmentedQuenchedLaw D U start).map W).restrict S :=
        (Measure.restrict_map hW hS).symm
      _ = _ := by
        simpa only [W] using congrArg (fun ν => ν.restrict S)
          (map_clock_qfbLabelledFinitePath_tiledAugmentedQuenchedLaw D U start k)
  have hprod : S =ᵐ[rateTwoGapLaw.prod
      (qfbForwardLabelledFinitePathFamilyMeasure D U start k)]
      {w | (realizedJumpClock w.1).count T = k + 1} := by
    exact Measure.quasiMeasurePreserving_fst.ae
      (ae_rateTwoClockPrefix_straddle_iff_count k T)
  calc
    ((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map (R ∘ W) =
        (((tiledAugmentedQuenchedLaw D U start).restrict (W ⁻¹' S)).map W).map R :=
      (Measure.map_map hR hW).symm
    _ = ((rateTwoGapLaw.prod
        (qfbForwardLabelledFinitePathFamilyMeasure D U start k)).restrict S).map R := by
      rw [hrestricted]
    _ = ((rateTwoGapLaw.prod
        (qfbForwardLabelledFinitePathFamilyMeasure D U start k)).restrict
        {w | (realizedJumpClock w.1).count T = k + 1}).map R := by
      rw [Measure.restrict_congr_set hprod]
    _ = _ := by
      simpa only [R] using
        (map_reverseClockPrefix_reverseLabelledFinitePathFamilyMeasure_restrict_count D U start k T)

/-- The same literal joint pushforward with the original full choice sequence;
its values outside the completed prefix are irrelevant and agree by
`qfbReverseChoices_qfbFiniteChoicePrefix`. -/
theorem map_reverseClockPrefix_reverseOriginalChoices_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ) :
    ((tiledAugmentedQuenchedLaw D U start).restrict
      {q | (realizedJumpClock q.2.1).count T = k + 1}).map
        (fun q => (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
          (qfbReverseChoices (k + 1) q.2.2,
            (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev))) =
      ((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  simpa only [qfbReverseChoices_qfbFiniteChoicePrefix (k + 1) _ k rfl] using
    (map_reverseClockPrefix_reverseLabelledFinitePath_tiledAugmentedQuenchedLaw D U start k T)

/-- Reverse and flip a finite `Iic k` choice history. -/
def qfbReverseFiniteHistory (k : ℕ) (h : (i : ↥(Finset.Iic k)) → Choice) :
    (i : ↥(Finset.Iic k)) → Choice :=
  fun i => qfbReverseChoices (k + 1) (prefixChoices h) i.1

/-- The finite history read from the reversed full sequence. -/
theorem prefixChoices_qfbReverseFiniteHistory (k : ℕ)
    (h : (i : ↥(Finset.Iic k)) → Choice) :
    prefixChoices (qfbReverseFiniteHistory k h) =
      qfbReverseChoices (k + 1) (prefixChoices h) := by
  funext j
  by_cases hj : j ≤ k
  · simp [qfbReverseFiniteHistory, prefixChoices, hj]
  · have hj' : ¬j < k + 1 := by omega
    simp [prefixChoices, qfbReverseChoices, hj, hj']

/-- Reverse-and-flip is involutive on finite histories. -/
theorem qfbReverseFiniteHistory_involutive (k : ℕ) :
    Function.Involutive (qfbReverseFiniteHistory k) := by
  intro h
  funext i
  have hi : (i : ℕ) ≤ k := Finset.mem_Iic.mp i.2
  simp [qfbReverseFiniteHistory, qfbReverseChoices, prefixChoices, hi]
  apply congrArg h
  apply Subtype.ext
  change k - (k - (i : ℕ)) = (i : ℕ)
  omega

/-- The adjoint labelled family summed over every adjoint finite history. -/
noncomputable def qfbAdjointFullLabelledFinitePathFamilyMeasure
    (D : StationaryModel) (U : Rect) (k : ℕ) :
    Measure ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U)) :=
  ∑ h : (i : ↥(Finset.Iic k)) → Choice,
    qfbAdjointLabelledFinitePathLaw D U (prefixChoices h) (k + 1)

/-- Reindexing the reversed histories gives the full adjoint labelled family. -/
theorem qfbAdjointReversedLabelledFinitePathFamilyMeasure_eq_full
    (D : StationaryModel) (U : Rect) (k : ℕ) :
    qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k =
      qfbAdjointFullLabelledFinitePathFamilyMeasure D U k := by
  unfold qfbAdjointReversedLabelledFinitePathFamilyMeasure
    qfbAdjointFullLabelledFinitePathFamilyMeasure
  let e := (qfbReverseFiniteHistory_involutive k).toPerm (qfbReverseFiniteHistory k)
  apply Fintype.sum_equiv e
  intro h
  change qfbAdjointLabelledFinitePathLaw D U
      (qfbReverseChoices (k + 1) (prefixChoices h)) (k + 1) =
    qfbAdjointLabelledFinitePathLaw D U (prefixChoices (e h)) (k + 1)
  rw [show prefixChoices (e h) = qfbReverseChoices (k + 1) (prefixChoices h) from
    prefixChoices_qfbReverseFiniteHistory k h]

/-- Measurable `ENNReal` observables transport directly from the original
positive-count residual variables to the adjoint reversed labelled family. -/
theorem lintegral_reverseOriginalChoices_tiledAugmentedQuenchedLaw
    (D : StationaryModel) (U : Rect) (start : Lattice) (k : ℕ) (T : ℝ)
    {F : ClockPrefix k × ((ℕ → Choice) ×
      (Fin (k + 1 + 1) → Environment × GridOffset U)) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ q, F (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        (qfbReverseChoices (k + 1) q.2.2,
          (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev))
      ∂(tiledAugmentedQuenchedLaw D U start).restrict
        {q | (realizedJumpClock q.2.1).count T = k + 1}) =
      ∫⁻ x, F x ∂((exponentialClockPrefix 2 k).restrict (clockPrefixStraddle T)).prod
        (qfbAdjointReversedLabelledFinitePathFamilyMeasure D U k) := by
  have hclock : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      reverseClockPrefix T (rateTwoClockPrefix k q.2.1)) :=
    (continuous_reverseClockPrefix T).measurable.comp
      ((measurable_rateTwoClockPrefix k).comp (measurable_fst.comp measurable_snd))
  have hpath : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev) :=
    (measurable_qfbReverseFiniteStatePath U (k + 1)).comp
      ((measurable_qfbFiniteStatePath_joint U start (k + 1)).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmap : Measurable (fun q : (Environment × GridOffset U) × QuenchedSpace =>
      (reverseClockPrefix T (rateTwoClockPrefix k q.2.1),
        (qfbReverseChoices (k + 1) q.2.2,
          (qfbFiniteStatePath U q.1 start q.2.2 (k + 1)) ∘ Fin.rev))) :=
    hclock.prodMk (((measurable_qfbReverseChoices (k + 1)).comp
      (measurable_snd.comp measurable_snd)).prodMk hpath)
  rw [← map_reverseClockPrefix_reverseOriginalChoices_tiledAugmentedQuenchedLaw D U start k T,
    lintegral_map hF hmap]

end


end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
