/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Probability.Kernel.WithDensity
import SquareIce.Probability.Reversal.Trajectory

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Choice-labelled detailed balance for the finite adjoint reversal

This module compares the actual outgoing square-ice law with the separately
constructed adjoint law on the original augmented state.  The basic result is
an ` ENNReal`-valued detailed-balance identity for every directed choice.
Its only probabilistic input is translation invariance of `jointLaw`.

No real-time reversal, optional sampling, or equality of the two quenched
trajectory laws is asserted.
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
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

lemma measurable_jointTranslate_fixed (U : Rect) (z : Lattice) :
    Measurable (jointTranslate U z) := by
  exact (measurable_jointTranslate_uncurry U).comp
    (measurable_id.prodMk measurable_const)

lemma measurable_qfbAdjointRate (U : Rect) (c : Choice) :
    Measurable (fun a : Environment × GridOffset U => qfbAdjointRate U a c) := by
  rcases c with ⟨i, b⟩
  cases b
  · exact ((measurable_currentForwardRate 0 i).comp measurable_fst).comp
      (measurable_jointTranslate_fixed U (-step i))
  · exact ((measurable_currentBackwardRate 0 i).comp measurable_fst).comp
      (measurable_jointTranslate_fixed U (step i))


/-- The adjoint outgoing law as a measurable kernel on the augmented state. -/
noncomputable def qfbAdjointChoiceMeasureKernel (U : Rect) :
    Kernel (Environment × GridOffset U) Choice where
  toFun a := (qfbAdjointChoicePMF U a).toMeasure
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro c _hc
    by_cases hc : c ∈ s
    · simp only [hc, Set.indicator_of_mem, qfbAdjointChoicePMF_apply]
      exact ((measurable_qfbAdjointRate U c).div_const 2).ennreal_ofReal
    · simp [hc]

instance qfbAdjointChoiceMeasureKernel_isMarkov (U : Rect) :
    IsMarkovKernel (qfbAdjointChoiceMeasureKernel U) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (qfbAdjointChoicePMF U a).toMeasure
    infer_instance

@[simp] lemma qfbFlipChoice_qfbFlipChoice (c : Choice) :
    qfbFlipChoice (qfbFlipChoice c) = c := by
  rcases c with ⟨i, b⟩
  cases b <;> rfl

@[simp] lemma spatialJump_qfbFlipChoice_add_spatialJump (c : Choice) :
    spatialJump (qfbFlipChoice c) + spatialJump c = 0 := by
  rw [spatialJump_qfbFlipChoice]
  abel

lemma jointTranslate_qfbFlipChoice_forwardSucc (U : Rect) (c : Choice)
    (a : Environment × GridOffset U) :
    jointTranslate U (spatialJump (qfbFlipChoice c))
        (jointTranslate U (spatialJump c) a) = a := by
  rw [← jointTranslate_add, spatialJump_qfbFlipChoice_add_spatialJump,
    jointTranslate_zero]

/-- The adjoint outgoing rate at the forward successor, after flipping the
choice, is exactly the original rate at the predecessor. -/
@[simp] theorem qfbAdjointRate_forwardSucc_qfbFlipChoice (U : Rect)
    (a : Environment × GridOffset U) (c : Choice) :
    qfbAdjointRate U (jointTranslate U (spatialJump c) a) (qfbFlipChoice c) =
      currentRate a.1 0 c := by
  rcases c with ⟨i, b⟩
  cases b <;>
    simp [qfbAdjointRate, qfbAdjointForwardRate, qfbAdjointBackwardRate,
      qfbFlipChoice, spatialJump, currentRate, ← jointTranslate_add]

/-- Choice-labelled detailed balance on the stationary augmented law.  The
left side integrates an initial observable, the original outgoing weight and
a terminal observable.  The right side integrates the same two-state cylinder
in reversed order with the literal adjoint outgoing weight. -/
theorem lintegral_qfb_choice_detailedBalance (D : StationaryModel) (U : Rect)
    (c : Choice) {f g : (Environment × GridOffset U) → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * ENNReal.ofReal (currentRate a.1 0 c / 2) *
        g (jointTranslate U (spatialJump c) a) ∂jointLaw D U) =
      ∫⁻ b, g b * ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2) *
        f (jointTranslate U (spatialJump (qfbFlipChoice c)) b) ∂jointLaw D U := by
  let H : (Environment × GridOffset U) → ℝ≥0∞ := fun b =>
    g b * ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2) *
      f (jointTranslate U (spatialJump (qfbFlipChoice c)) b)
  have hrate : Measurable (fun b : Environment × GridOffset U =>
      ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2)) :=
    ((measurable_qfbAdjointRate U (qfbFlipChoice c)).div_const 2).ennreal_ofReal
  have hH : Measurable H := by
    exact (hg.mul hrate).mul (hf.comp
      (measurable_jointTranslate_fixed U (spatialJump (qfbFlipChoice c))))
  calc
    (∫⁻ a, f a * ENNReal.ofReal (currentRate a.1 0 c / 2) *
        g (jointTranslate U (spatialJump c) a) ∂jointLaw D U) =
        ∫⁻ a, H (jointTranslate U (spatialJump c) a) ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      simp only [H, qfbAdjointRate_forwardSucc_qfbFlipChoice,
        jointTranslate_qfbFlipChoice_forwardSucc]
      ring
    _ = ∫⁻ b, H b ∂jointLaw D U :=
      (measurePreserving_jointTranslate D U (spatialJump c)).lintegral_comp hH
    _ = _ := rfl


/-- The same detailed-balance calculation for an arbitrary measurable
observable of the ordered pair of states. -/
theorem lintegral_qfb_choice_reversal (D : StationaryModel) (U : Rect)
    (c : Choice) {F : (Environment × GridOffset U) ×
      (Environment × GridOffset U) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ a, ENNReal.ofReal (currentRate a.1 0 c / 2) *
        F (a, jointTranslate U (spatialJump c) a) ∂jointLaw D U) =
      ∫⁻ b, ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2) *
        F (jointTranslate U (spatialJump (qfbFlipChoice c)) b, b) ∂jointLaw D U := by
  let H : (Environment × GridOffset U) → ℝ≥0∞ := fun b =>
    ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2) *
      F (jointTranslate U (spatialJump (qfbFlipChoice c)) b, b)
  have hrate : Measurable (fun b : Environment × GridOffset U =>
      ENNReal.ofReal (qfbAdjointRate U b (qfbFlipChoice c) / 2)) :=
    ((measurable_qfbAdjointRate U (qfbFlipChoice c)).div_const 2).ennreal_ofReal
  have hpair : Measurable (fun b : Environment × GridOffset U =>
      (jointTranslate U (spatialJump (qfbFlipChoice c)) b, b)) :=
    (measurable_jointTranslate_fixed U _).prodMk measurable_id
  have hH : Measurable H := hrate.mul (hF.comp hpair)
  calc
    (∫⁻ a, ENNReal.ofReal (currentRate a.1 0 c / 2) *
        F (a, jointTranslate U (spatialJump c) a) ∂jointLaw D U) =
        ∫⁻ a, H (jointTranslate U (spatialJump c) a) ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      simp only [H, qfbAdjointRate_forwardSucc_qfbFlipChoice,
        jointTranslate_qfbFlipChoice_forwardSucc]
    _ = ∫⁻ b, H b ∂jointLaw D U :=
      (measurePreserving_jointTranslate D U (spatialJump c)).lintegral_comp hH
    _ = _ := rfl

/-- The original one-choice sub-Markov kernel on the augmented state.  It is
weighted by the literal outgoing rate and moves by the selected lattice jump. -/
noncomputable def qfbForwardChoiceStepKernel (U : Rect) (c : Choice) :
    Kernel (Environment × GridOffset U) (Environment × GridOffset U) :=
  (Kernel.deterministic (jointTranslate U (spatialJump c))
    (measurable_jointTranslate_fixed U (spatialJump c))).withDensity
      (fun a _ => ENNReal.ofReal (currentRate a.1 0 c / 2))

/-- The adjoint one-choice sub-Markov kernel on the same augmented state. -/
noncomputable def qfbAdjointChoiceStepKernel (U : Rect) (c : Choice) :
    Kernel (Environment × GridOffset U) (Environment × GridOffset U) :=
  (Kernel.deterministic (jointTranslate U (spatialJump c))
    (measurable_jointTranslate_fixed U (spatialJump c))).withDensity
      (fun a _ => ENNReal.ofReal (qfbAdjointRate U a c / 2))

instance qfbForwardChoiceStepKernel_isSFinite (U : Rect) (c : Choice) :
    IsSFiniteKernel (qfbForwardChoiceStepKernel U c) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro a b
  exact ENNReal.ofReal_ne_top

instance qfbAdjointChoiceStepKernel_isSFinite (U : Rect) (c : Choice) :
    IsSFiniteKernel (qfbAdjointChoiceStepKernel U c) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro a b
  exact ENNReal.ofReal_ne_top

@[simp] theorem lintegral_qfbForwardChoiceStepKernel (U : Rect) (c : Choice)
    (a : Environment × GridOffset U) {F : (Environment × GridOffset U) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ b, F b ∂qfbForwardChoiceStepKernel U c a) =
      ENNReal.ofReal (currentRate a.1 0 c / 2) *
        F (jointTranslate U (spatialJump c) a) := by
  have hweight : Measurable (Function.uncurry fun (x : Environment × GridOffset U)
      (_ : Environment × GridOffset U) => ENNReal.ofReal (currentRate x.1 0 c / 2)) := by
    exact ((((measurable_currentRate 0 c).comp measurable_fst).div_const 2).ennreal_ofReal).comp
      measurable_fst
  have hWF : Measurable (fun b => ENNReal.ofReal (currentRate a.1 0 c / 2) * F b) := by
    exact measurable_const.mul hF
  rw [qfbForwardChoiceStepKernel, Kernel.lintegral_withDensity _ hweight _ hF,
    Kernel.deterministic_apply, lintegral_dirac' _ hWF]

@[simp] theorem lintegral_qfbAdjointChoiceStepKernel (U : Rect) (c : Choice)
    (a : Environment × GridOffset U) {F : (Environment × GridOffset U) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ b, F b ∂qfbAdjointChoiceStepKernel U c a) =
      ENNReal.ofReal (qfbAdjointRate U a c / 2) *
        F (jointTranslate U (spatialJump c) a) := by
  have hweight : Measurable (Function.uncurry fun (x : Environment × GridOffset U)
      (_ : Environment × GridOffset U) => ENNReal.ofReal (qfbAdjointRate U x c / 2)) := by
    exact (((measurable_qfbAdjointRate U c).div_const 2).ennreal_ofReal).comp
      measurable_fst
  have hWF : Measurable (fun b => ENNReal.ofReal (qfbAdjointRate U a c / 2) * F b) := by
    exact measurable_const.mul hF
  rw [qfbAdjointChoiceStepKernel, Kernel.lintegral_withDensity _ hweight _ hF,
    Kernel.deterministic_apply, lintegral_dirac' _ hWF]


/-- The augmented pre-jump state agrees with the literal position used by the
original history-dependent `nextChoiceKernel`. -/
theorem currentRate_tiledSkeletonState_prefixChoices (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : ↥(Finset.Iic k)) → Choice) (c : Choice) :
    currentRate (tiledSkeletonState U a start (prefixChoices h) (k + 1)).1 0 c =
      currentRate a.1 (prefixState start h) c := by
  exact (currentRate_translate a.1 (prefixState start h) c).symm

/-- The forward sub-Markov weight is exactly the original next-choice
singleton mass on every finite history, not a freshly selected target law. -/
theorem ofReal_currentRate_eq_nextChoiceKernel_singleton (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : ↥(Finset.Iic k)) → Choice) (c : Choice) :
    ENNReal.ofReal (currentRate
        (tiledSkeletonState U a start (prefixChoices h) (k + 1)).1 0 c / 2) =
      nextChoiceKernel a.1 start k h {c} := by
  rw [nextChoiceKernel_apply, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton c),
    choicePMF_apply, currentRate_tiledSkeletonState_prefixChoices]

/-- The adjoint sub-Markov weight is likewise exactly the m8 adjoint
next-choice singleton mass on the same finite history and augmented state. -/
theorem ofReal_qfbAdjointRate_eq_adjointNextChoiceKernel_singleton (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) {k : ℕ}
    (h : (i : ↥(Finset.Iic k)) → Choice) (c : Choice) :
    ENNReal.ofReal (qfbAdjointRate U
        (tiledSkeletonState U a start (prefixChoices h) (k + 1)) c / 2) =
      qfbAdjointNextChoiceKernel U a start k h {c} := by
  change _ = (qfbAdjointChoicePMF U
    (tiledSkeletonState U a start (prefixChoices h) (k + 1))).toMeasure {c}
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton c),
    qfbAdjointChoicePMF_apply]

/-- **The one-choice finite-cylinder reversal in law.**  Swapping the initial
and terminal coordinates of the original weighted two-state measure gives the
corresponding adjoint two-state measure for the flipped choice. -/
theorem map_swap_compProd_qfbForwardChoiceStepKernel (D : StationaryModel)
    (U : Rect) (c : Choice) :
    Measure.map Prod.swap (jointLaw D U ⊗ₘ qfbForwardChoiceStepKernel U c) =
      jointLaw D U ⊗ₘ qfbAdjointChoiceStepKernel U (qfbFlipChoice c) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF measurable_swap]
  have hswap : Measurable (fun p : (Environment × GridOffset U) ×
      (Environment × GridOffset U) => F p.swap) := hF.comp measurable_swap
  rw [Measure.lintegral_compProd (f := fun p : (Environment × GridOffset U) ×
      (Environment × GridOffset U) => F p.swap) hswap,
    Measure.lintegral_compProd (f := F) hF]
  simp only [Prod.swap_prod_mk]
  have hleft (a : Environment × GridOffset U) :
      Measurable (fun b => F (b, a)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  have hright (a : Environment × GridOffset U) :
      Measurable (fun b => F (a, b)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  simp_rw [lintegral_qfbForwardChoiceStepKernel _ _ _ (hleft _),
    lintegral_qfbAdjointChoiceStepKernel _ _ _ (hright _)]
  exact lintegral_qfb_choice_reversal D U c (hF.comp measurable_swap)



lemma qfbMeasurableEquiv_preimage_singleton {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) (y : β) :
    e ⁻¹' {y} = {e.symm y} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    rw [← h, e.symm_apply_apply]
  · intro h
    rw [h, e.apply_symm_apply]

lemma qfbMeasure_compProd_singleton {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsSFiniteKernel κ]
    (a : α) (b : β) :
    (μ ⊗ₘ κ) {(a, b)} = μ {a} * κ a {b} := by
  rw [Measure.compProd_apply (MeasurableSet.singleton (a, b))]
  have hfun : (fun x => κ x (Prod.mk x ⁻¹' {(a, b)})) =
      ({a} : Set α).indicator (fun _ => κ a {b}) := by
    funext x
    by_cases hx : x = a
    · subst x
      have hset : Prod.mk a ⁻¹' {(a, b)} = {b} := by
        ext y
        simp
      rw [hset]
      simp
    · have hset : Prod.mk x ⁻¹' {(a, b)} = ∅ := by
        ext y
        simp [hx]
      rw [hset]
      rw [Set.indicator_of_notMem (by simpa using hx)]
      simp
  rw [hfun, lintegral_indicator (MeasurableSet.singleton a), lintegral_singleton]
  exact mul_comm _ _

lemma prefixState_frestrictLe (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    prefixState start (frestrictLe k C) = walkState start C (k + 1) := by
  unfold prefixState
  apply walkState_congr_of_choice_prefix
  intro j hj
  simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]


/-- The original initial finite-history singleton has its outgoing-rate mass. -/
lemma finiteSkeletonKernel_singleton_zero (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) :
    finiteSkeletonKernel start 0 ω {frestrictLe 0 C} =
      ∏ j ∈ Finset.range (0 + 1), ENNReal.ofReal
        (currentRate (translate (walkState start C j) ω) 0 (C j) / 2) := by
  rw [finiteSkeletonKernel, initialChoiceKernel_apply]
  let e := (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm
  change (Measure.map e (choicePMF ω start).toMeasure) {frestrictLe 0 C} = _
  rw [e.map_apply, qfbMeasurableEquiv_preimage_singleton]
  have he : e.symm (frestrictLe 0 C) = C 0 := by
    simp [e, MeasurableEquiv.piUnique_apply, frestrictLe_apply]
    exact congrArg C (congrArg Subtype.val
      (Subsingleton.elim default ⟨0, Finset.mem_Iic.mpr (le_refl 0)⟩))
  rw [he, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    choicePMF_apply, currentRate_translate]
  simp

/-- Appending one original history multiplies by exactly the original
`nextChoiceKernel` mass at the literal prefix position. -/
lemma finiteSkeletonKernel_singleton_succ (ω : Environment) (start : Lattice)
    (C : ℕ → Choice) (k : ℕ)
    (ih : finiteSkeletonKernel start k ω {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (currentRate (translate (walkState start C j) ω) 0 (C j) / 2)) :
    finiteSkeletonKernel start (k + 1) ω {frestrictLe (k + 1) C} =
      ∏ j ∈ Finset.range (k + 1 + 1), ENNReal.ofReal
        (currentRate (translate (walkState start C j) ω) 0 (C j) / 2) := by
  rw [finiteSkeletonKernel]
  rw [Kernel.map_apply
    (finiteSkeletonKernel start k ⊗ₖ
      (nextChoiceJointKernel start k).map (MeasurableEquiv.piSingleton
        (X := fun _ : ℕ => Choice) k)) measurable_IicProdIoc ω,
    compProd_nextChoiceJointKernel_apply]
  let e := MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => Choice) (Nat.le_succ k)
  change (Measure.map e (finiteSkeletonKernel start k ω ⊗ₘ
    (nextChoiceKernel ω start k).map (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k)))
      {frestrictLe (k + 1) C} = _
  rw [e.map_apply, qfbMeasurableEquiv_preimage_singleton]
  have he : e.symm (frestrictLe (k + 1) C) =
      (frestrictLe k C,
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k) (C (k + 1))) := by
    apply Prod.ext
    · funext i
      rfl
    · funext i
      cases Nat.mem_Ioc_succ' i
      rfl
  rw [he, qfbMeasure_compProd_singleton, ih]
  rw [Kernel.map_apply (nextChoiceKernel ω start k)
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k).measurable
    (frestrictLe k C)]
  rw [MeasurableEquiv.map_apply, qfbMeasurableEquiv_preimage_singleton,
    MeasurableEquiv.symm_apply_apply, nextChoiceKernel_apply,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    choicePMF_apply, prefixState_frestrictLe, currentRate_translate]
  exact (Finset.prod_range_succ
    (fun j => ENNReal.ofReal (currentRate (translate (walkState start C j) ω) 0
      (C j) / 2)) (k + 1)).symm

/-- Exact singleton mass of every original finite history, as a product of
the original outgoing probabilities along that history. -/
theorem finiteSkeletonKernel_frestrictLe_singleton (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    finiteSkeletonKernel start k ω {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (currentRate (translate (walkState start C j) ω) 0 (C j) / 2) := by
  induction k with
  | zero => exact finiteSkeletonKernel_singleton_zero ω start C
  | succ k ih => exact finiteSkeletonKernel_singleton_succ ω start C k ih

/-- The same product formula for the finite marginal of the actual original
`skeletonLaw`. -/
theorem map_frestrictLe_skeletonLaw_singleton (ω : Environment)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    (skeletonLaw ω start).map (frestrictLe k) {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (currentRate (translate (walkState start C j) ω) 0 (C j) / 2) := by
  rw [← finiteSkeletonKernel_apply, finiteSkeletonKernel_frestrictLe_singleton]


lemma measurable_tiledSkeletonState_prefixChoices_joint (U : Rect)
    (start : Lattice) (k : ℕ) :
    Measurable (fun q : (Environment × GridOffset U) ×
      ((i : ↥(Finset.Iic k)) → Choice) =>
        tiledSkeletonState U q.1 start (prefixChoices q.2) (k + 1)) := by
  unfold tiledSkeletonState
  have hw : Measurable (fun q : (Environment × GridOffset U) ×
      ((i : ↥(Finset.Iic k)) → Choice) =>
        walkState start (prefixChoices q.2) (k + 1)) :=
    (measurable_of_countable (fun h : (i : ↥(Finset.Iic k)) → Choice =>
      walkState start (prefixChoices h) (k + 1))).comp measurable_snd
  exact (measurable_jointTranslate_uncurry U).comp (measurable_fst.prodMk hw)

/-- Initial adjoint outgoing choice, on the actual m8 initial augmented state. -/
noncomputable def qfbAdjointInitialChoiceKernel (U : Rect) (start : Lattice) :
    Kernel (Environment × GridOffset U) ((i : ↥(Finset.Iic 0)) → Choice) :=
  ((qfbAdjointChoiceMeasureKernel U).comap (jointTranslate U start)
    (measurable_jointTranslate_fixed U start)).map
      (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm

instance qfbAdjointInitialChoiceKernel_isMarkov (U : Rect) (start : Lattice) :
    IsMarkovKernel (qfbAdjointInitialChoiceKernel U start) := by
  unfold qfbAdjointInitialChoiceKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] lemma qfbAdjointInitialChoiceKernel_apply (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    qfbAdjointInitialChoiceKernel U start a =
      (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure.map
        (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm := by
  rw [qfbAdjointInitialChoiceKernel, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
  rfl

/-- The adjoint next-choice transition with the initial augmented state
retained as a measurable parameter. -/
noncomputable def qfbAdjointNextChoiceJointKernel (U : Rect) (start : Lattice)
    (k : ℕ) : Kernel ((Environment × GridOffset U) ×
      ((i : ↥(Finset.Iic k)) → Choice)) Choice :=
  (qfbAdjointChoiceMeasureKernel U).comap
    (fun q => tiledSkeletonState U q.1 start (prefixChoices q.2) (k + 1))
    (measurable_tiledSkeletonState_prefixChoices_joint U start k)

instance qfbAdjointNextChoiceJointKernel_isMarkov (U : Rect) (start : Lattice)
    (k : ℕ) : IsMarkovKernel (qfbAdjointNextChoiceJointKernel U start k) := by
  unfold qfbAdjointNextChoiceJointKernel
  infer_instance

@[simp] lemma qfbAdjointNextChoiceJointKernel_apply (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ)
    (h : (i : ↥(Finset.Iic k)) → Choice) (A : Set Choice) :
    qfbAdjointNextChoiceJointKernel U start k (a, h) A =
      qfbAdjointNextChoiceKernel U a start k h A := rfl

/-- Initial finite marginal of the separately constructed adjoint trajectory. -/
theorem qfbAdjointSkeletonLaw_map_frestrictLe_zero (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    (qfbAdjointSkeletonLaw U a start).map (frestrictLe 0) =
      (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure.map
        (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm := by
  unfold qfbAdjointSkeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

/-- Every finite marginal of the adjoint trajectory has the actual iterated
m8 adjoint next-choice kernel, by Ionescu--Tulcea alone. -/
theorem qfbAdjointSkeletonLaw_map_frestrictLe (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) =
      (Kernel.partialTraj (X := fun _ : ℕ => Choice)
        (qfbAdjointNextChoiceKernel U a start) 0 k) ∘ₘ
        ((qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure.map
          (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm) := by
  unfold qfbAdjointSkeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (measurable_frestrictLe k), Kernel.traj_map_frestrictLe]


/-- Finite-horizon adjoint kernels, recursively using the literal m8
initial and history-dependent adjoint transitions. -/
noncomputable def qfbAdjointFiniteSkeletonKernel (U : Rect) (start : Lattice) :
    (k : ℕ) → Kernel (Environment × GridOffset U) ((i : ↥(Finset.Iic k)) → Choice)
  | 0 => qfbAdjointInitialChoiceKernel U start
  | k + 1 =>
      (qfbAdjointFiniteSkeletonKernel U start k ⊗ₖ
        (qfbAdjointNextChoiceJointKernel U start k).map
          (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k)).map
            (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))

instance qfbAdjointFiniteSkeletonKernel_isMarkov (U : Rect) (start : Lattice)
    (k : ℕ) : IsMarkovKernel (qfbAdjointFiniteSkeletonKernel U start k) := by
  induction k with
  | zero =>
      rw [qfbAdjointFiniteSkeletonKernel]
      infer_instance
  | succ k ih =>
      rw [qfbAdjointFiniteSkeletonKernel]
      let _ := ih
      let _ := Kernel.IsMarkovKernel.map (qfbAdjointNextChoiceJointKernel U start k)
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k).measurable
      exact Kernel.IsMarkovKernel.map _ measurable_IicProdIoc

lemma qfbAdjoint_compProd_nextChoiceJointKernel_apply (U : Rect) (start : Lattice)
    (k : ℕ) (K : Kernel (Environment × GridOffset U) ((i : ↥(Finset.Iic k)) → Choice))
    [IsSFiniteKernel K] (a : Environment × GridOffset U) :
    (K ⊗ₖ (qfbAdjointNextChoiceJointKernel U start k).map
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k)) a =
      K a ⊗ₘ (qfbAdjointNextChoiceKernel U a start k).map
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k) := by
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  congr with h
  rw [Kernel.map_apply' (f := ( MeasurableEquiv.piSingleton
      (X := fun _ : ℕ => Choice) k)) (qfbAdjointNextChoiceJointKernel U start k)
      (by fun_prop) (a, h) (hs.preimage (by fun_prop)),
    Kernel.map_apply' (f := ( MeasurableEquiv.piSingleton
      (X := fun _ : ℕ => Choice) k)) (qfbAdjointNextChoiceKernel U a start k)
      (by fun_prop) h (hs.preimage (by fun_prop))]
  rfl

/-- The recursive adjoint finite kernel is exactly the corresponding marginal
of the m8 adjoint trajectory, not a new target-law assumption. -/
theorem qfbAdjointFiniteSkeletonKernel_apply (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    qfbAdjointFiniteSkeletonKernel U start k a =
      (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) := by
  induction k with
  | zero =>
      rw [qfbAdjointFiniteSkeletonKernel, qfbAdjointInitialChoiceKernel_apply,
        qfbAdjointSkeletonLaw_map_frestrictLe_zero]
  | succ k ih =>
      rw [qfbAdjointFiniteSkeletonKernel, Kernel.map_apply _ (by fun_prop),
        qfbAdjoint_compProd_nextChoiceJointKernel_apply, ih,
        qfbAdjointSkeletonLaw_map_frestrictLe, Measure.compProd_eq_comp_prod]
      rw [Measure.map_comp _ _ (f := IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))
        measurable_IicProdIoc, Measure.comp_assoc]
      conv_rhs => rw [qfbAdjointSkeletonLaw_map_frestrictLe]
      rw [← Kernel.map_comp, Kernel.partialTraj_succ_of_le
        (X := fun _ : ℕ => Choice) (κ := qfbAdjointNextChoiceKernel U a start)
        (Nat.zero_le k)]


@[simp] lemma tiledSkeletonState_prefixChoices_frestrictLe (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    tiledSkeletonState U a start (prefixChoices (frestrictLe k C)) (k + 1) =
      tiledSkeletonState U a start C (k + 1) := by
  unfold tiledSkeletonState
  have h := prefixState_frestrictLe start C k
  unfold prefixState at h
  exact congrArg (fun z => jointTranslate U z a) h

/-- The adjoint initial finite-history singleton has its adjoint-rate mass. -/
lemma qfbAdjointFiniteSkeletonKernel_singleton_zero (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) :
    qfbAdjointFiniteSkeletonKernel U start 0 a {frestrictLe 0 C} =
      ∏ j ∈ Finset.range (0 + 1), ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U a start C j) (C j) / 2) := by
  rw [qfbAdjointFiniteSkeletonKernel, qfbAdjointInitialChoiceKernel_apply]
  let e := (MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => Choice)).symm
  change (Measure.map e (qfbAdjointChoicePMF U (jointTranslate U start a)).toMeasure)
    {frestrictLe 0 C} = _
  rw [e.map_apply, qfbMeasurableEquiv_preimage_singleton]
  have he : e.symm (frestrictLe 0 C) = C 0 := by
    simp [e, MeasurableEquiv.piUnique_apply, frestrictLe_apply]
    exact congrArg C (congrArg Subtype.val
      (Subsingleton.elim default ⟨0, Finset.mem_Iic.mpr (le_refl 0)⟩))
  rw [he, PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),
    qfbAdjointChoicePMF_apply]
  simp [tiledSkeletonState]

/-- Appending one adjoint history multiplies by exactly the m8 adjoint
next-choice mass at the literal augmented prefix state. -/
lemma qfbAdjointFiniteSkeletonKernel_singleton_succ (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ)
    (ih : qfbAdjointFiniteSkeletonKernel U start k a {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U a start C j) (C j) / 2)) :
    qfbAdjointFiniteSkeletonKernel U start (k + 1) a {frestrictLe (k + 1) C} =
      ∏ j ∈ Finset.range (k + 1 + 1), ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U a start C j) (C j) / 2) := by
  rw [qfbAdjointFiniteSkeletonKernel]
  rw [Kernel.map_apply
    (qfbAdjointFiniteSkeletonKernel U start k ⊗ₖ
      (qfbAdjointNextChoiceJointKernel U start k).map (MeasurableEquiv.piSingleton
        (X := fun _ : ℕ => Choice) k)) measurable_IicProdIoc a,
    qfbAdjoint_compProd_nextChoiceJointKernel_apply]
  let e := MeasurableEquiv.IicProdIoc (X := fun _ : ℕ => Choice) (Nat.le_succ k)
  change (Measure.map e (qfbAdjointFiniteSkeletonKernel U start k a ⊗ₘ
    (qfbAdjointNextChoiceKernel U a start k).map
      (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k)))
      {frestrictLe (k + 1) C} = _
  rw [e.map_apply, qfbMeasurableEquiv_preimage_singleton]
  have he : e.symm (frestrictLe (k + 1) C) =
      (frestrictLe k C,
        (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k) (C (k + 1))) := by
    apply Prod.ext
    · funext i
      rfl
    · funext i
      cases Nat.mem_Ioc_succ' i
      rfl
  rw [he, qfbMeasure_compProd_singleton, ih]
  rw [Kernel.map_apply (qfbAdjointNextChoiceKernel U a start k)
    (MeasurableEquiv.piSingleton (X := fun _ : ℕ => Choice) k).measurable
    (frestrictLe k C)]
  rw [MeasurableEquiv.map_apply, qfbMeasurableEquiv_preimage_singleton,
    MeasurableEquiv.symm_apply_apply,
    ← ofReal_qfbAdjointRate_eq_adjointNextChoiceKernel_singleton,
    tiledSkeletonState_prefixChoices_frestrictLe]
  exact (Finset.prod_range_succ
    (fun j => ENNReal.ofReal (qfbAdjointRate U (tiledSkeletonState U a start C j)
      (C j) / 2)) (k + 1)).symm

/-- Exact singleton mass of every adjoint finite history, as the product of
the m8 adjoint outgoing probabilities along that history. -/
theorem qfbAdjointFiniteSkeletonKernel_frestrictLe_singleton (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    qfbAdjointFiniteSkeletonKernel U start k a {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U a start C j) (C j) / 2) := by
  induction k with
  | zero => exact qfbAdjointFiniteSkeletonKernel_singleton_zero U a start C
  | succ k ih => exact qfbAdjointFiniteSkeletonKernel_singleton_succ U a start C k ih

/-- The adjoint product formula for the finite marginal of the actual m8
`qfbAdjointSkeletonLaw`. -/
theorem map_frestrictLe_qfbAdjointSkeletonLaw_singleton (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) {frestrictLe k C} =
      ∏ j ∈ Finset.range (k + 1), ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U a start C j) (C j) / 2) := by
  rw [← qfbAdjointFiniteSkeletonKernel_apply,
    qfbAdjointFiniteSkeletonKernel_frestrictLe_singleton]

/-- One successor on the augmented skeleton, in the form used by the
successor-rate adjoint identity. -/
theorem tiledSkeletonState_succ_eq_jointTranslate (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    tiledSkeletonState U a start C (k + 1) =
      jointTranslate U (spatialJump (C k)) (tiledSkeletonState U a start C k) := by
  unfold tiledSkeletonState
  rw [walkState_succ, ← jointTranslate_add]
  congr 1
  abel

/-- The complete state vector on a fixed completed-choice prefix. -/
def qfbFiniteStatePath (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    (Fin (N + 1) → Environment × GridOffset U) :=
  fun j => tiledSkeletonState U a start C j.1

/-- Product of the original outgoing probabilities on a fixed choice prefix. -/
def qfbForwardFinitePathWeight (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range N, ENNReal.ofReal
    (currentRate (tiledSkeletonState U a start C k).1 0 (C k) / 2)

/-- Product of the adjoint outgoing probabilities on a fixed choice prefix. -/
def qfbAdjointFinitePathWeight (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) : ℝ≥0∞ :=
  ∏ k ∈ Finset.range N, ENNReal.ofReal
    (qfbAdjointRate U (tiledSkeletonState U a start C k) (C k) / 2)

lemma measurable_qfbFiniteStatePath (U : Rect) (start : Lattice)
    (C : ℕ → Choice) (N : ℕ) :
    Measurable (fun a : Environment × GridOffset U => qfbFiniteStatePath U a start C N) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_jointTranslate_fixed U (walkState start C j.1)

lemma measurable_qfbForwardFinitePathWeight (U : Rect) (start : Lattice)
    (C : ℕ → Choice) (N : ℕ) :
    Measurable (fun a : Environment × GridOffset U =>
      qfbForwardFinitePathWeight U a start C N) := by
  unfold qfbForwardFinitePathWeight
  apply Finset.measurable_prod
  intro k _hk
  exact (((measurable_currentRate 0 (C k)).comp measurable_fst).comp
    (measurable_jointTranslate_fixed U (walkState start C k))).div_const 2 |>.ennreal_ofReal

lemma measurable_qfbAdjointFinitePathWeight (U : Rect) (start : Lattice)
    (C : ℕ → Choice) (N : ℕ) :
    Measurable (fun a : Environment × GridOffset U =>
      qfbAdjointFinitePathWeight U a start C N) := by
  unfold qfbAdjointFinitePathWeight
  apply Finset.measurable_prod
  intro k _hk
  exact ((measurable_qfbAdjointRate U (C k)).comp
    (measurable_jointTranslate_fixed U (walkState start C k))).div_const 2 |>.ennreal_ofReal

/-- On the terminal-anchored reversed prefix, the product of adjoint
probabilities is exactly the product of original probabilities. -/
theorem qfbAdjointFinitePathWeight_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    qfbAdjointFinitePathWeight U (tiledSkeletonState U a start C N) 0
        (qfbReverseChoices N C) N = qfbForwardFinitePathWeight U a start C N := by
  unfold qfbAdjointFinitePathWeight qfbForwardFinitePathWeight
  calc
    (∏ k ∈ Finset.range N, ENNReal.ofReal
        (qfbAdjointRate U (tiledSkeletonState U (tiledSkeletonState U a start C N) 0
          (qfbReverseChoices N C) k) ((qfbReverseChoices N C) k) / 2)) =
      ∏ k ∈ Finset.range N, ENNReal.ofReal
        (currentRate (tiledSkeletonState U a start C (N - 1 - k)).1 0
          (C (N - 1 - k)) / 2) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hklt : k < N := Finset.mem_range.mp hk
      have hkle : k ≤ N := Nat.le_of_lt hklt
      have hindex : N - k = (N - 1 - k) + 1 := by omega
      simp only [qfbReverseChoices, hklt, ↓reduceIte]
      rw [tiledSkeletonState_qfbReverseChoices_zero U a start C hkle,
        hindex, tiledSkeletonState_succ_eq_jointTranslate,
        qfbAdjointRate_forwardSucc_qfbFlipChoice]
    _ = _ := Finset.prod_range_reflect
      (fun k => ENNReal.ofReal (currentRate (tiledSkeletonState U a start C k).1 0
        (C k) / 2)) N

/-- Reversing the choices and anchoring at the original terminal state gives
exactly `Fin.rev` of the original finite state vector. -/
theorem qfbFiniteStatePath_reverse (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    qfbFiniteStatePath U (tiledSkeletonState U a start C N) 0
        (qfbReverseChoices N C) N =
      (qfbFiniteStatePath U a start C N) ∘ Fin.rev := by
  funext j
  have hj : j.1 ≤ N := Nat.le_of_lt_succ j.2
  simp only [qfbFiniteStatePath, Function.comp_apply, Fin.val_rev]
  have hsub : N + 1 - (j.1 + 1) = N - j.1 := by omega
  rw [hsub]
  exact tiledSkeletonState_qfbReverseChoices_zero U a start C (N := N) (k := j.1) hj

/-- Annealed reversal of the complete fixed-choice finite cylinder observable. -/
theorem lintegral_qfbFinitePath_reverse (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ)
    {F : (Fin (N + 1) → Environment × GridOffset U) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ a, qfbForwardFinitePathWeight U a start C N *
        F ((qfbFiniteStatePath U a start C N) ∘ Fin.rev) ∂jointLaw D U) =
      ∫⁻ b, qfbAdjointFinitePathWeight U b 0 (qfbReverseChoices N C) N *
        F (qfbFiniteStatePath U b 0 (qfbReverseChoices N C) N) ∂jointLaw D U := by
  let H : (Environment × GridOffset U) → ℝ≥0∞ := fun b =>
    qfbAdjointFinitePathWeight U b 0 (qfbReverseChoices N C) N *
      F (qfbFiniteStatePath U b 0 (qfbReverseChoices N C) N)
  have hH : Measurable H :=
    (measurable_qfbAdjointFinitePathWeight U 0 (qfbReverseChoices N C) N).mul
      (hF.comp (measurable_qfbFiniteStatePath U 0 (qfbReverseChoices N C) N))
  calc
    (∫⁻ a, qfbForwardFinitePathWeight U a start C N *
        F ((qfbFiniteStatePath U a start C N) ∘ Fin.rev) ∂jointLaw D U) =
        ∫⁻ a, H (tiledSkeletonState U a start C N) ∂jointLaw D U := by
      apply lintegral_congr
      intro a
      simp only [H, qfbAdjointFinitePathWeight_reverse, qfbFiniteStatePath_reverse]
    _ = ∫⁻ b, H b ∂jointLaw D U :=
      (measurePreserving_jointTranslate D U (walkState start C N)).lintegral_comp hH
    _ = _ := rfl


/-- The original fixed-choice subprobability law on the finite state vector.
The choice coordinates are fixed, so this is not normalized by its total mass. -/
noncomputable def qfbForwardFinitePathLaw (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    Measure (Fin (N + 1) → Environment × GridOffset U) :=
  Measure.map (fun a => qfbFiniteStatePath U a start C N)
    ((jointLaw D U).withDensity (fun a => qfbForwardFinitePathWeight U a start C N))

/-- The adjoint fixed-choice subprobability law on the finite state vector. -/
noncomputable def qfbAdjointFinitePathLaw (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    Measure (Fin (N + 1) → Environment × GridOffset U) :=
  Measure.map (fun a => qfbFiniteStatePath U a start C N)
    ((jointLaw D U).withDensity (fun a => qfbAdjointFinitePathWeight U a start C N))


/-- The total mass of the original finite path law is literally the original
`skeletonLaw` mass of its fixed choice cylinder. -/
theorem qfbForwardFinitePathLaw_univ (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    qfbForwardFinitePathLaw D U start C (k + 1) Set.univ =
      ∫⁻ a, (skeletonLaw a.1 start).map (frestrictLe k) {frestrictLe k C}
        ∂jointLaw D U := by
  rw [qfbForwardFinitePathLaw,
    Measure.map_apply (measurable_qfbFiniteStatePath U start C (k + 1))
      MeasurableSet.univ]
  simp only [Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  apply lintegral_congr
  intro a
  rw [map_frestrictLe_skeletonLaw_singleton]
  rfl


/-- The total mass of the adjoint finite path law is literally the m8
adjoint trajectory's mass of its fixed choice cylinder. -/
theorem qfbAdjointFinitePathLaw_univ (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    qfbAdjointFinitePathLaw D U start C (k + 1) Set.univ =
      ∫⁻ a, (qfbAdjointSkeletonLaw U a start).map (frestrictLe k) {frestrictLe k C}
        ∂jointLaw D U := by
  rw [qfbAdjointFinitePathLaw,
    Measure.map_apply (measurable_qfbFiniteStatePath U start C (k + 1))
      MeasurableSet.univ]
  simp only [Set.preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  apply lintegral_congr
  intro a
  rw [map_frestrictLe_qfbAdjointSkeletonLaw_singleton]
  rfl

lemma measurable_qfbReverseFiniteStatePath (U : Rect) (N : ℕ) :
    Measurable (fun p : Fin (N + 1) → Environment × GridOffset U => p ∘ Fin.rev) := by
  apply measurable_pi_lambda
  intro j
  exact measurable_pi_apply j.rev

/-- **Fixed-prefix finite-cylinder pushforward.**  The original
finite-state law, transported by `Fin.rev`, is exactly the adjoint law of the
m8 reversed-and-flipped choices anchored at zero.  The initial augmented laws
are both the actual `jointLaw D U`; no adjoint target law is used as a premise. -/
theorem map_reverse_qfbForwardFinitePathLaw (D : StationaryModel) (U : Rect)
    (start : Lattice) (C : ℕ → Choice) (N : ℕ) :
    Measure.map (fun p : Fin (N + 1) → Environment × GridOffset U => p ∘ Fin.rev)
        (qfbForwardFinitePathLaw D U start C N) =
      qfbAdjointFinitePathLaw D U 0 (qfbReverseChoices N C) N := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hrev := measurable_qfbReverseFiniteStatePath U N
  have hforwardPath := measurable_qfbFiniteStatePath U start C N
  have hadjointPath := measurable_qfbFiniteStatePath U 0 (qfbReverseChoices N C) N
  have hFrev : Measurable (fun p : Fin (N + 1) → Environment × GridOffset U =>
      F (p ∘ Fin.rev)) := hF.comp hrev
  have hGF : Measurable (fun a : Environment × GridOffset U =>
      F (qfbFiniteStatePath U a start C N ∘ Fin.rev)) := hFrev.comp hforwardPath
  have hGA : Measurable (fun a : Environment × GridOffset U =>
      F (qfbFiniteStatePath U a 0 (qfbReverseChoices N C) N)) := hF.comp hadjointPath
  rw [qfbForwardFinitePathLaw, qfbAdjointFinitePathLaw,
    lintegral_map hF hrev,
    lintegral_map (f := fun p : Fin (N + 1) → Environment × GridOffset U =>
      F (p ∘ Fin.rev)) hFrev hforwardPath,
    lintegral_map hF hadjointPath,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_qfbForwardFinitePathWeight U start C N)
      (g := fun a : Environment × GridOffset U =>
        F (qfbFiniteStatePath U a start C N ∘ Fin.rev)) hGF,
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_qfbAdjointFinitePathWeight U 0 (qfbReverseChoices N C) N)
      (g := fun a : Environment × GridOffset U =>
        F (qfbFiniteStatePath U a 0 (qfbReverseChoices N C) N)) hGA]
  simpa only [Pi.mul_apply] using
    lintegral_qfbFinitePath_reverse D U start C N hF



/-- The full finite-history original state-path family. It sums the exact
fixed-history subprobability laws over the finite type of `Iic k` histories. -/
noncomputable def qfbForwardFinitePathFamilyMeasure (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    Measure (Fin (k + 1 + 1) → Environment × GridOffset U) :=
  ∑ h : (i : ↥(Finset.Iic k)) → Choice,
    qfbForwardFinitePathLaw D U start (prefixChoices h) (k + 1)

/-- The full target family of m8 adjoint reversed histories, retaining their
original-history indexing. No adjoint finite-marginal formula is assumed. -/
noncomputable def qfbAdjointReversedFinitePathFamilyMeasure (D : StationaryModel)
    (U : Rect) (k : ℕ) : Measure (Fin (k + 1 + 1) → Environment × GridOffset U) :=
  ∑ h : (i : ↥(Finset.Iic k)) → Choice,
    qfbAdjointFinitePathLaw D U 0
      (qfbReverseChoices (k + 1) (prefixChoices h)) (k + 1)

/-- **Full finite-history state-path reversal.**  Reversing every finite state
vector transports the complete original finite-history family to the complete
m8 adjoint reversed-history family. -/
theorem map_reverse_qfbForwardFinitePathFamilyMeasure (D : StationaryModel)
    (U : Rect) (start : Lattice) (k : ℕ) :
    Measure.map (fun p : Fin (k + 1 + 1) → Environment × GridOffset U => p ∘ Fin.rev)
        (qfbForwardFinitePathFamilyMeasure D U start k) =
      qfbAdjointReversedFinitePathFamilyMeasure D U k := by
  have hrev := measurable_qfbReverseFiniteStatePath U (k + 1)
  unfold qfbForwardFinitePathFamilyMeasure qfbAdjointReversedFinitePathFamilyMeasure
  rw [Measure.map_finset_sum' hrev.aemeasurable]
  apply Finset.sum_congr rfl
  intro h _hh
  exact map_reverse_qfbForwardFinitePathLaw D U start (prefixChoices h) (k + 1)

/-- **Annealed finite-prefix reversal of the actual trajectory laws.**  The
left side is the original `skeletonLaw` mass of a fixed finite history,
integrated over the stationary augmented initial law.  The right side is the
m8 adjoint trajectory's mass of the reversed-and-flipped history, anchored at
relative position zero. -/
theorem lintegral_original_adjoint_prefix_reverse (D : StationaryModel)
    (U : Rect) (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    (∫⁻ a, (skeletonLaw a.1 start).map (frestrictLe k) {frestrictLe k C}
        ∂jointLaw D U) =
      ∫⁻ b, (qfbAdjointSkeletonLaw U b 0).map (frestrictLe k)
        {frestrictLe k (qfbReverseChoices (k + 1) C)} ∂jointLaw D U := by
  rw [← qfbForwardFinitePathLaw_univ, ← qfbAdjointFinitePathLaw_univ]
  have hrev := measurable_qfbReverseFiniteStatePath U (k + 1)
  calc
    qfbForwardFinitePathLaw D U start C (k + 1) Set.univ =
        (Measure.map (fun p : Fin (k + 1 + 1) → Environment × GridOffset U =>
          p ∘ Fin.rev) (qfbForwardFinitePathLaw D U start C (k + 1))) Set.univ := by
      rw [Measure.map_apply hrev MeasurableSet.univ]
      simp
    _ = qfbAdjointFinitePathLaw D U 0 (qfbReverseChoices (k + 1) C) (k + 1)
        Set.univ := by rw [map_reverse_qfbForwardFinitePathLaw]

end

end SquareIce.FullPlaneWalk.TiledCorrectorForwardBackwardCurrent
