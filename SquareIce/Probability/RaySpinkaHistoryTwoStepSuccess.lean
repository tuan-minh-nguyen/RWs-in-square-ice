import SquareIce.Probability.RaySpinkaAdaptiveTwoStageConditional
import SquareIce.Probability.RaySpinkaAdaptiveLoop

/-!
# The second-stage history estimate in Ray--Spinka (4.8)

This module isolates two steps of the two-iteration argument which are missing
from the concrete examples. First, absolute-height domination transfers an
exact zero-height circuit to the dominated height. Second, the literal
extension-fibre resampling kernel is retained as the posterior law on every
charged intermediate history. A lower bound `1/2` on the controlled-loops
event and a lower bound `c` on success after every charged good history imply
the paper's `c/2` lower bound after the second iteration.

The two historywise probability bounds are premises of the general composition
theorem. They are precisely the remaining inputs supplied by the scale-loss
estimate and Corollary 4.3; neither is asserted or computed here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.HistoryTwoStepSuccess

open FiniteColoringModel

noncomputable section

/-- If `h` vanishes at a point and `|h'|` is dominated by `|h|` there, then
`h'` also vanishes at that point. -/
lemma eq_zero_of_abs_le_of_eq_zero {x y : ℤ} (hx : x = 0) (hyx : |y| ≤ |x|) :
    y = 0 := by
  rw [hx, abs_zero] at hyx
  exact abs_eq_zero.mp (le_antisymm hyx (abs_nonneg y))

/-- Recertify the same graph-separating circuit for the dominated height.
Exact zero on the original circuit gives both zero and the required modulo-six
level condition on the new circuit. -/
def recertifyZeroHeightLoop {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (γ : CertifiedLevelLoop h v 6)
    (hzero : ∀ z ∈ γ.circuit, h z = 0)
    (hdom : ∀ z ∈ γ.circuit, |h' z| ≤ |h z|) : CertifiedLevelLoop h' v 6 where
  circuit := γ.circuit
  enclosed := γ.enclosed
  exterior := γ.exterior
  target_mem := γ.target_mem
  circuit_subset := γ.circuit_subset
  exterior_not_mem := γ.exterior_not_mem
  exterior_not_circuit := γ.exterior_not_circuit
  separates := γ.separates
  level := by
    intro z hz
    have hz' : h' z = 0 := eq_zero_of_abs_le_of_eq_zero (hzero z hz) (hdom z hz)
    simp [hz']
  circuit_ne := γ.circuit_ne

@[simp] lemma recertifyZeroHeightLoop_circuit {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (γ : CertifiedLevelLoop h v 6)
    (hzero : ∀ z ∈ γ.circuit, h z = 0)
    (hdom : ∀ z ∈ γ.circuit, |h' z| ≤ |h z|) :
    (recertifyZeroHeightLoop γ hzero hdom).circuit = γ.circuit := rfl

@[simp] lemma recertifyZeroHeightLoop_enclosed {h h' : ℤ × ℤ → ℤ} {v : ℤ × ℤ}
    (γ : CertifiedLevelLoop h v 6)
    (hzero : ∀ z ∈ γ.circuit, h z = 0)
    (hdom : ∀ z ∈ γ.circuit, |h' z| ≤ |h z|) :
    (recertifyZeroHeightLoop γ hzero hdom).enclosed = γ.enclosed := rfl

/-- The deterministic last sentence of the proof of (4.8): a selected
zero-height modulo-six loop for `h` is the same zero-height loop for `h'`
when `|h'| ≤ |h|` on its circuit. The state is therefore a literal successful
`CommonZeroHeightLoop`, rather than merely a loop of height zero modulo six. -/
theorem commonZeroHeightLoop_of_abs_le {v : ℤ × ℤ} {new : AdaptiveLoopState v}
    {h h' : ℤ × ℤ → ℤ} (C : Finset (CertifiedLevelLoop h v 6))
    (hC : C.Nonempty)
    (hstate :
      let γ := outermostEnclosedLoop C hC
      new.prime = some γ.enclosed ∧ new.unprimed = γ.enclosed ∧
        new.succeeded = true)
    (hzero : ∀ z ∈ (outermostEnclosedLoop C hC).circuit, h z = 0)
    (hdom : ∀ z ∈ (outermostEnclosedLoop C hC).circuit, |h' z| ≤ |h z|) :
    CommonZeroHeightLoop new h h' := by
  let γ := outermostEnclosedLoop C hC
  have hzero' : ∀ z ∈ γ.circuit, h' z = 0 := by
    intro z hz
    exact eq_zero_of_abs_le_of_eq_zero (hzero z hz) (hdom z hz)
  rcases hstate with ⟨hprime, hunprimed, hsucceeded⟩
  refine ⟨C, hC, outermostLoop?_eq_some C hC, hprime, hunprimed, hsucceeded, ?_⟩
  intro z hz
  exact ⟨hzero z hz, hzero' z hz⟩

/-- The literal controlled-loops event between two consecutive iterations.
`oldPrime = D'_i`, `newPrime = D'_{i+1}`, and `newDomain = D_{i+1}`.
The four conjuncts of `BoundedLossGeometry` are exactly the inclusions and
non-enclosure in Ray--Spinka (4.8). -/
def ControlledLoopsGeometry {v : ℤ × ℤ} (a s : ℕ)
    (before middle : AdaptiveLoopState v) : Prop :=
  ∃ oldPrime newPrime newDomain : Finset (ℤ × ℤ),
    before.prime = some oldPrime ∧
    enclosedDyadicExponent oldPrime v = s ∧
    middle.prime = some newPrime ∧
    middle.unprimed = newDomain ∧
    BoundedLossGeometry v a s oldPrime newPrime newDomain

/-- The deterministic prefix of the existing two-iteration transition is
precisely the controlled-loops event, without using its final success field. -/
lemma controlledLoopsGeometry_of_twoIterationTransition {v : ℤ × ℤ} {a s : ℕ}
    {h h' : ℤ × ℤ → ℤ} (T : TwoIterationTransition v a s h h') :
    ControlledLoopsGeometry a s T.state0 T.state1 := by
  exact ⟨T.oldPrime, T.newPrime, T.new, T.before_prime, T.oldExponent,
    T.middle_prime, T.middle_unprimed, T.boundedLoss⟩

/-- Joint law of an intermediate history and its second-step output. Keeping
the history in the sample makes `κ h` the exact posterior second-step law on
every charged history `h`; no off-support default kernel is used. -/
noncomputable def historySecondStepLaw {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) : PMF (H × Ω) :=
  μ.bind fun h => (κ h).map fun ω => (h, ω)

/-- Forgetting the second-step output recovers the intermediate history law. -/
@[simp] theorem historySecondStepLaw_map_fst {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) :
    (historySecondStepLaw μ κ).map Prod.fst = μ := by
  simp only [historySecondStepLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have hconst (h : H) : (κ h).map (fun _ => h) = PMF.pure h := by
    exact PMF.map_const (κ h) h
  simp_rw [hconst]
  exact PMF.bind_pure μ

/-- Forgetting the retained history gives exactly the mixture of the posterior
laws. Thus `κ` is not replaced by an unconditional marginal. -/
@[simp] theorem historySecondStepLaw_map_snd {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) :
    (historySecondStepLaw μ κ).map Prod.snd = μ.bind κ := by
  simp only [historySecondStepLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (μ.bind fun h => (κ h).map id) = μ.bind κ
  simp only [PMF.map_id]

/-- Exact point mass of a retained history and its posterior output. -/
theorem historySecondStepLaw_apply {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) (h : H) (ω : Ω) :
    historySecondStepLaw μ κ (h, ω) = μ h * κ h ω := by
  classical
  rw [historySecondStepLaw, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply, tsum_eq_single ω]
    · simp
    · intro ω' hω'
      have hne : (h, ω) ≠ (h, ω') := by
        intro heq
        exact hω' (congrArg Prod.snd heq).symm
      simp [hne]
  · intro h' hh'
    have hmap : ((κ h').map fun ω' => (h', ω')) (h, ω) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro ω'
      have hne : (h, ω) ≠ (h', ω') := by
        intro heq
        exact hh' (congrArg Prod.fst heq).symm
      simp [hne]
    rw [hmap, mul_zero]

/-- Tower form of the two-step success estimate. On the good intermediate
histories, `κ h` supplies the second-step lower bound. Histories outside the
support of `μ` need no bound and receive no artificial output law. -/
theorem historySecondStepLaw_success_lowerBound {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) (good : Set H) (success : Set (H × Ω)) (c : ℝ≥0∞)
    (hgood : 1 / 2 ≤ μ.toOuterMeasure good)
    (hsecond : ∀ h ∈ μ.support, h ∈ good →
      c ≤ (κ h).toOuterMeasure {ω | (h, ω) ∈ success}) :
    c / 2 ≤ (historySecondStepLaw μ κ).toOuterMeasure success := by
  classical
  let J : Set (H × Ω) := success ∩ Prod.fst ⁻¹' good
  have hgood' : (2 : ℝ≥0∞)⁻¹ ≤ μ.toOuterMeasure good := by
    simpa [one_div] using hgood
  calc
    c / 2 = c * (2 : ℝ≥0∞)⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ c * μ.toOuterMeasure good := mul_le_mul' le_rfl hgood'
    _ = ∑' h, c * good.indicator μ h := by
      rw [PMF.toOuterMeasure_apply, ENNReal.tsum_mul_left]
    _ ≤ ∑' h, μ h * ((κ h).map fun ω => (h, ω)).toOuterMeasure J := by
      apply ENNReal.tsum_le_tsum
      intro h
      by_cases hh : h ∈ good
      · by_cases hμ : μ h = 0
        · simp [hμ]
        · have hb := hsecond h ((μ.mem_support_iff h).2 hμ) hh
          have hmap : ((κ h).map fun ω => (h, ω)).toOuterMeasure J =
              (κ h).toOuterMeasure {ω | (h, ω) ∈ success} := by
            rw [PMF.toOuterMeasure_map_apply]
            congr 1
            ext ω
            simp [J, hh]
          rw [Set.indicator_of_mem hh, hmap]
          simpa [mul_comm] using mul_le_mul' hb (le_refl (μ h))
      · simp [J, hh, PMF.toOuterMeasure_map_apply]
    _ = (historySecondStepLaw μ κ).toOuterMeasure J := by
      rw [historySecondStepLaw, PMF.toOuterMeasure_bind_apply]
    _ ≤ (historySecondStepLaw μ κ).toOuterMeasure success :=
      (historySecondStepLaw μ κ).toOuterMeasure.mono Set.inter_subset_left

/-- Positive historywise success gives positive unconditional two-step success. -/
theorem historySecondStepLaw_success_pos {H Ω : Type*} (μ : PMF H)
    (κ : H → PMF Ω) (good : Set H) (success : Set (H × Ω)) {c : ℝ≥0∞}
    (hc : 0 < c) (hgood : 1 / 2 ≤ μ.toOuterMeasure good)
    (hsecond : ∀ h ∈ μ.support, h ∈ good →
      c ≤ (κ h).toOuterMeasure {ω | (h, ω) ∈ success}) :
    0 < (historySecondStepLaw μ κ).toOuterMeasure success := by
  exact (ENNReal.div_pos hc.ne' (by norm_num)).trans_le
    (historySecondStepLaw_success_lowerBound μ κ good success c hgood hsecond)

/-- Source-shaped form of the two-step estimate.  The good event is the
literal controlled-loops geometry and the final event is the literal common
zero-height loop which makes the second iteration succeed.  The remaining
`hgood` and `hsecond` premises are respectively the bounded-loss estimate and
the Corollary-4.3/sign-recurrence estimate after every charged good history. -/
theorem historySecondStepLaw_twoIteration_success_lowerBound {H Ω : Type*}
    (μ : PMF H) (κ : H → PMF Ω) {v : ℤ × ℤ} (a s : ℕ)
    (before middle : H → AdaptiveLoopState v)
    (after : H → Ω → AdaptiveLoopState v)
    (height height' : H → Ω → ℤ × ℤ → ℤ) (c : ℝ≥0∞)
    (hgood : 1 / 2 ≤ μ.toOuterMeasure
      {h | ControlledLoopsGeometry a s (before h) (middle h)})
    (hsecond : ∀ h ∈ μ.support,
      ControlledLoopsGeometry a s (before h) (middle h) →
      c ≤ (κ h).toOuterMeasure {ω |
        CommonZeroHeightLoop (after h ω) (height h ω) (height' h ω)}) :
    c / 2 ≤ (historySecondStepLaw μ κ).toOuterMeasure {q |
      CommonZeroHeightLoop (after q.1 q.2) (height q.1 q.2) (height' q.1 q.2)} := by
  exact historySecondStepLaw_success_lowerBound μ κ _ _ c hgood hsecond

/-- Reindexing the literal adaptive second stage displays it as a retained
history followed by its uniform extension-fibre posterior. -/
theorem adaptiveExteriorSecondStage_eq_map_historySecondStepLaw
    {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H) :
    adaptiveExteriorSecondStage μ ι τ =
      (historySecondStepLaw μ fun z =>
        fiberResamplingLaw M (ι (τ z.1))
          (observedPattern M (ι (τ z.1)) z.1)).map
        (fun q => (q.1.1, q.2, q.1.2)) := by
  simp [adaptiveExteriorSecondStage, historySecondStepLaw,
    PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- The `c/2` estimate for the actual adaptive second-stage law. The good
set is evaluated on the retained intermediate pair `(a,d)`, while success is
evaluated on the complete output `(a,b,d)`. On each charged good pair, `b`
has exactly its uniform extension-fibre law. -/
theorem adaptiveExteriorSecondStage_success_lowerBound
    {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (μ : PMF (Coloring M × Coloring N))
    (ι : H → K → V) (τ : Coloring M → H)
    (good : Set (Coloring M × Coloring N))
    (success : Set (Coloring M × Coloring M × Coloring N)) (c : ℝ≥0∞)
    (hgood : 1 / 2 ≤ μ.toOuterMeasure good)
    (hsecond : ∀ a d, (a, d) ∈ μ.support → (a, d) ∈ good →
      c ≤ (fiberResamplingLaw M (ι (τ a))
        (observedPattern M (ι (τ a)) a)).toOuterMeasure
          {b | (a, b, d) ∈ success}) :
    c / 2 ≤ (adaptiveExteriorSecondStage μ ι τ).toOuterMeasure success := by
  let κ := fun z : Coloring M × Coloring N =>
    fiberResamplingLaw M (ι (τ z.1))
      (observedPattern M (ι (τ z.1)) z.1)
  let S : Set ((Coloring M × Coloring N) × Coloring M) :=
    {q | (q.1.1, q.2, q.1.2) ∈ success}
  have h := historySecondStepLaw_success_lowerBound μ κ good S c hgood (by
    rintro ⟨a, d⟩ had hgoodad
    exact hsecond a d had hgoodad)
  rw [adaptiveExteriorSecondStage_eq_map_historySecondStepLaw,
    PMF.toOuterMeasure_map_apply]
  exact h

/-- Positive historywise bounds give positive success probability for the
complete two-stage independent adaptive construction as well. -/
theorem adaptiveExteriorTwoStageIndependentCoupling_success_lowerBound
    {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι₁ : H → K → V) (τ₁ : Coloring M → H)
    (ι₂ : H → K → V) (τ₂ : Coloring M → H)
    [Nonempty (Coloring M)] (ν : PMF (Coloring N))
    (good : Set (Coloring M × Coloring N))
    (success : Set (Coloring M × Coloring M × Coloring N)) (c : ℝ≥0∞)
    (hgood : 1 / 2 ≤
      (adaptiveExteriorIndependentCoupling M N ι₁ τ₁ ν).toOuterMeasure good)
    (hsecond : ∀ a d,
      (a, d) ∈ (adaptiveExteriorIndependentCoupling M N ι₁ τ₁ ν).support →
      (a, d) ∈ good →
      c ≤ (fiberResamplingLaw M (ι₂ (τ₂ a))
        (observedPattern M (ι₂ (τ₂ a)) a)).toOuterMeasure
          {b | (a, b, d) ∈ success}) :
    c / 2 ≤ (adaptiveExteriorTwoStageIndependentCoupling
      M N ι₁ τ₁ ι₂ τ₂ ν).toOuterMeasure success := by
  exact adaptiveExteriorSecondStage_success_lowerBound
    (adaptiveExteriorIndependentCoupling M N ι₁ τ₁ ν)
    ι₂ τ₂ good success c hgood hsecond

end

end SquareIce.RaySpinka.HistoryTwoStepSuccess
