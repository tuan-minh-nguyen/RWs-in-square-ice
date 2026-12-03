import SquareIce.Probability.RaySpinkaAdaptiveHistoryTransition
import SquareIce.Probability.RaySpinkaNativeExteriorCell

/-!
# The adaptive transition on a correlated predecessor history

`NestedHistoryInput` starts with an arbitrary law on predecessor pairs. Each
predecessor selects its two observed exteriors and independently resamples the
two remaining extension fibres. Histories may therefore be correlated, unlike
in a fresh product sample.

The selected circuit exchange has constant point mass on each predecessor
fibre. It consequently preserves the entire correlated input law. Marginals
survive whenever the predecessor has the two original marginals. The paired
output of `adaptiveHistoryTransition` is a concrete such predecessor, giving a
genuine subsequent iteration without resetting to independent whole pairs.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested

open FiniteColoringModel
open SquareIce.RaySpinka
open SquareIce.RaySpinka.AdaptiveHistoryTransition
noncomputable section

local instance nestedHistoryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V W K L J H I : Type*}
  [Fintype V] [Fintype W] [Fintype K] [Fintype L] [Fintype J]
  [Fintype H] [Fintype I]

/-- Having both newly sampled configurations in the extension fibre selected
by a predecessor pair. -/
def PredecessorFibre {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I)
    (p₀ p : Coloring M × Coloring N) : Prop :=
  observedPattern M (ι (τ p₀.1)) p.1 = observedPattern M (ι (τ p₀.1)) p₀.1 ∧
  observedPattern N (κ (υ p₀.2)) p.2 = observedPattern N (κ (υ p₀.2)) p₀.2

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
lemma PredecessorFibre.left_history
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (hτ : AdaptiveObservationRule ι τ) {p₀ p : Coloring M × Coloring N}
    (hp : PredecessorFibre ι τ κ υ p₀ p) : τ p.1 = τ p₀.1 := by
  have hr : restrict (ι (τ p₀.1)) p.1.1 = restrict (ι (τ p₀.1)) p₀.1.1 :=
    congrArg Subtype.val hp.1
  exact (hτ p₀.1 p.1 hr.symm).symm

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
lemma PredecessorFibre.right_history
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (hυ : AdaptiveObservationRule κ υ) {p₀ p : Coloring M × Coloring N}
    (hp : PredecessorFibre ι τ κ υ p₀ p) : υ p.2 = υ p₀.2 := by
  have hr : restrict (κ (υ p₀.2)) p.2.1 = restrict (κ (υ p₀.2)) p₀.2.1 :=
    congrArg Subtype.val hp.2
  exact (hυ p₀.2 p.2 hr.symm).symm

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The swap carries a predecessor fibre into itself. -/
theorem PredecessorFibre.adaptiveCircuitSwap [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    {p₀ p : Coloring M × Coloring N} (hp : PredecessorFibre ι τ κ υ p₀ p) :
    PredecessorFibre ι τ κ υ p₀ (SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveCircuitSwap A p) := by
  have hpl := hp.left_history hτ
  have hpr := hp.right_history hυ
  constructor
  · apply Subtype.ext
    change restrict (ι (τ p₀.1)) (SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveCircuitSwap A p).1.1 =
      restrict (ι (τ p₀.1)) p₀.1.1
    rw [← hpl, adaptiveCircuitSwap_left_restrict]
    have hr := congrArg Subtype.val hp.1
    rw [← hpl] at hr
    exact hr
  · apply Subtype.ext
    change restrict (κ (υ p₀.2)) (SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveCircuitSwap A p).2.1 =
      restrict (κ (υ p₀.2)) p₀.2.1
    rw [← hpr, adaptiveCircuitSwap_right_restrict]
    have hr := congrArg Subtype.val hp.2
    rw [← hpr] at hr
    exact hr

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- In fact membership in the predecessor fibre is exact, not just an
implication. -/
theorem PredecessorFibre.adaptiveCircuitSwap_iff [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (p₀ p : Coloring M × Coloring N) :
    PredecessorFibre ι τ κ υ p₀ (SquareIce.RaySpinka.AdaptiveHistoryTransition.adaptiveCircuitSwap A p) ↔ PredecessorFibre ι τ κ υ p₀ p := by
  constructor
  · intro hp
    have htwo := PredecessorFibre.adaptiveCircuitSwap A hτ hυ hp
    simpa [adaptiveCircuitSwap_involutive A hτ hυ p] using htwo
  · exact PredecessorFibre.adaptiveCircuitSwap A hτ hυ

/-- The genuine product of the two smaller-field kernels selected by a fixed
predecessor. -/
noncomputable def predecessorKernel {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I)
    (p₀ : Coloring M × Coloring N) : PMF (Coloring M × Coloring N) :=
  independentColoringCoupling
    (fiberResamplingLaw M (ι (τ p₀.1))
      (observedPattern M (ι (τ p₀.1)) p₀.1))
    (fiberResamplingLaw N (κ (υ p₀.2))
      (observedPattern N (κ (υ p₀.2)) p₀.2))

omit [Fintype H] [Fintype I] in
/-- Exact point mass of a predecessor kernel: constant on its product fibre
and zero off it. -/
theorem predecessorKernel_apply {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (p₀ p : Coloring M × Coloring N) :
    predecessorKernel ι τ κ υ p₀ p =
      if PredecessorFibre ι τ κ υ p₀ p then
        (Fintype.card (Extension M (ι (τ p₀.1))
          (restrict (ι (τ p₀.1)) p₀.1.1)) : ℝ≥0∞)⁻¹ *
        (Fintype.card (Extension N (κ (υ p₀.2))
          (restrict (κ (υ p₀.2)) p₀.2.1)) : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [predecessorKernel, independentColoringCoupling_apply,
    fiberResamplingLaw_apply_observed_of M (ι (τ p₀.1)) p₀.1 p.1,
    fiberResamplingLaw_apply_observed_of N (κ (υ p₀.2)) p₀.2 p.2]
  by_cases hl : observedPattern M (ι (τ p₀.1)) p.1 =
      observedPattern M (ι (τ p₀.1)) p₀.1
  · by_cases hr : observedPattern N (κ (υ p₀.2)) p.2 =
        observedPattern N (κ (υ p₀.2)) p₀.2
    · have hrl : restrict (ι (τ p₀.1)) p.1.1 = restrict (ι (τ p₀.1)) p₀.1.1 :=
        congrArg Subtype.val hl
      have hrr : restrict (κ (υ p₀.2)) p.2.1 = restrict (κ (υ p₀.2)) p₀.2.1 :=
        congrArg Subtype.val hr
      simp [PredecessorFibre, hl, hr, hrl, hrr]
    · simp [PredecessorFibre, hl, hr]
  · simp [PredecessorFibre, hl]

omit [Fintype H] [Fintype I] in
/-- Pointwise invariance of every predecessor-kernel point mass. -/
theorem predecessorKernel_swap [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (p₀ p : Coloring M × Coloring N) :
    predecessorKernel ι τ κ υ p₀ (adaptiveCircuitSwap A p) = predecessorKernel ι τ κ υ p₀ p := by
  rw [predecessorKernel_apply, predecessorKernel_apply,
    PredecessorFibre.adaptiveCircuitSwap_iff A hτ hυ]

omit [Fintype H] [Fintype I] in
private lemma predecessorKernel_map_swap [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (p₀ : Coloring M × Coloring N) :
    (predecessorKernel ι τ κ υ p₀).map (adaptiveCircuitSwap A) = predecessorKernel ι τ κ υ p₀ := by
  classical
  apply PMF.ext
  intro p
  rw [PMF.map_apply, tsum_eq_single (adaptiveCircuitSwap A p)]
  · simp only [adaptiveCircuitSwap_involutive A hτ hυ p, if_true]
    exact predecessorKernel_swap A hτ hυ p₀ p
  · intro q hq
    have hne : p ≠ adaptiveCircuitSwap A q := by
      intro heq
      apply hq
      have hqeq : adaptiveCircuitSwap A p = q := by
        simpa only [adaptiveCircuitSwap_involutive A hτ hυ] using
          congrArg (adaptiveCircuitSwap A) heq
      exact hqeq.symm
    simp [hne]

/-- Mix the two literal extension-fibre kernels over an arbitrarily correlated
predecessor history. -/
noncomputable def nestedHistoryInput
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I)
    (ρ : PMF (Coloring M × Coloring N)) : PMF (Coloring M × Coloring N) :=
  ρ.bind (predecessorKernel ι τ κ υ)

omit [Fintype H] [Fintype I] in
/-- The whole correlated nested law, not merely its two marginals, is preserved
by the history-selected involution. -/
theorem nestedHistoryInput_map_swap [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (ρ : PMF (Coloring M × Coloring N)) :
    (nestedHistoryInput ι τ κ υ ρ).map (adaptiveCircuitSwap A) = nestedHistoryInput ι τ κ υ ρ := by
  simp only [nestedHistoryInput, PMF.map_bind]
  simp_rw [predecessorKernel_map_swap A hτ hυ]

omit [Fintype H] [Fintype I] in
/-- The left kernel mixture is the actual adaptive domain--Markov resampling
of the predecessor's left marginal. -/
theorem nestedHistoryInput_fst
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ρ : PMF (Coloring M × Coloring N))
    (hρ : ρ.map Prod.fst = PMF.uniformOfFintype (Coloring M)) :
    (nestedHistoryInput ι τ κ υ ρ).map Prod.fst = PMF.uniformOfFintype (Coloring M) := by
  classical
  simp only [nestedHistoryInput, predecessorKernel, PMF.map_bind]
  simp_rw [independentColoringCoupling_fst]
  let q : Coloring M → PMF (Coloring M) := fun c =>
    fiberResamplingLaw M (ι (τ c)) (observedPattern M (ι (τ c)) c)
  change ρ.bind (q ∘ Prod.fst) = _
  rw [← PMF.bind_map, hρ]
  exact adaptiveExplorationResamplingLaw_eq_uniform M ι τ hτ

omit [Fintype H] [Fintype I] in
/-- The corresponding right marginal identity. -/
theorem nestedHistoryInput_snd
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    [Nonempty (Coloring N)]
    (hυ : AdaptiveObservationRule κ υ) (ρ : PMF (Coloring M × Coloring N))
    (hρ : ρ.map Prod.snd = PMF.uniformOfFintype (Coloring N)) :
    (nestedHistoryInput ι τ κ υ ρ).map Prod.snd = PMF.uniformOfFintype (Coloring N) := by
  classical
  simp only [nestedHistoryInput, predecessorKernel, PMF.map_bind]
  simp_rw [independentColoringCoupling_snd]
  let q : Coloring N → PMF (Coloring N) := fun d =>
    fiberResamplingLaw N (κ (υ d)) (observedPattern N (κ (υ d)) d)
  change ρ.bind (q ∘ Prod.snd) = _
  rw [← PMF.bind_map, hρ]
  exact adaptiveExplorationResamplingLaw_eq_uniform N κ υ hυ

/-- The flagged transition applied to the correlated nested input. -/
noncomputable def nestedHistoryTransition [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (ρ : PMF (Coloring M × Coloring N)) : PMF (AdaptiveHistoryState M N H I) :=
  (nestedHistoryInput ι τ κ υ ρ).map (adaptiveHistoryOutput A)

omit [Fintype H] [Fintype I] in
/-- Exact original first marginal on a genuine correlated predecessor provided
its own first marginal was the original finite law. -/
@[simp] theorem nestedHistoryTransition_fst [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (ρ : PMF (Coloring M × Coloring N))
    (hρ : ρ.map Prod.fst = PMF.uniformOfFintype (Coloring M)) :
    (nestedHistoryTransition A ρ).map (fun q => q.2.2.2.1) =
      PMF.uniformOfFintype (Coloring M) := by
  classical
  rw [nestedHistoryTransition, PMF.map_comp]
  have hfun : (fun q : AdaptiveHistoryState M N H I => q.2.2.2.1) ∘
      adaptiveHistoryOutput A = Prod.fst ∘ adaptiveCircuitSwap A := by
    funext p
    simp [adaptiveHistoryOutput, adaptiveCircuitSwap, outerBeforeInnerOutput]
  rw [hfun, ← PMF.map_comp, nestedHistoryInput_map_swap A hτ hυ,
    nestedHistoryInput_fst hτ ρ hρ]

omit [Fintype H] [Fintype I] in
/-- Exact original second marginal on the same predecessor. -/
@[simp] theorem nestedHistoryTransition_snd [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hυ : AdaptiveObservationRule κ υ) (ρ : PMF (Coloring M × Coloring N))
    (hρ : ρ.map Prod.snd = PMF.uniformOfFintype (Coloring N)) :
    (nestedHistoryTransition A ρ).map (fun q => q.2.2.2.2) =
      PMF.uniformOfFintype (Coloring N) := by
  classical
  rw [nestedHistoryTransition, PMF.map_comp]
  have hfun : (fun q : AdaptiveHistoryState M N H I => q.2.2.2.2) ∘
      adaptiveHistoryOutput A = Prod.snd := by
    funext p
    simp [adaptiveHistoryOutput, outerBeforeInnerOutput]
  rw [hfun, nestedHistoryInput_snd hυ ρ hρ]

omit [Fintype H] [Fintype I] in
/-- Whole-interior disagreement on the nested transition is exactly failure. -/
theorem nestedHistoryTransition_disagreement_eq_failure [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (ρ : PMF (Coloring M × Coloring N)) :
    (nestedHistoryTransition A ρ).toOuterMeasure
      {q | ¬ StateInteriorAgreement A q} =
    (nestedHistoryTransition A ρ).toOuterMeasure {q | StateSuccess q = false} := by
  classical
  rw [nestedHistoryTransition, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  change (¬ StateInteriorAgreement A (adaptiveHistoryOutput A p)) ↔
    StateSuccess (adaptiveHistoryOutput A p) = false
  rw [adaptiveHistoryOutput_agreement_iff]
  cases hflag : StateSuccess (adaptiveHistoryOutput A p) <;> simp

/-- A finite bind expansion for real expectations. -/
private lemma expect_bind_fintype {α β : Type*} [Fintype α] [Fintype β]
    (ρ : PMF α) (κ : α → PMF β) (F : β → ℝ) :
    Coupling.expect (ρ.bind κ) F =
      ∑ a, (ρ a).toReal * Coupling.expect (κ a) F := by
  classical
  calc
    Coupling.expect (ρ.bind κ) F =
        ∑ b, ∑ a, ((ρ a).toReal * (κ a b).toReal) * F b := by
      unfold Coupling.expect
      apply Finset.sum_congr rfl
      intro b hb
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum, Finset.sum_mul]
      · apply Finset.sum_congr rfl
        intro a ha
        rw [ENNReal.toReal_mul]
      · intro a ha
        exact ENNReal.mul_ne_top (ρ.apply_ne_top a) ((κ a).apply_ne_top b)
    _ = ∑ a, ∑ b, ((ρ a).toReal * (κ a b).toReal) * F b := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a ha
      unfold Coupling.expect
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring

omit [Fintype H] [Fintype I] in
/-- Conditioning on a predecessor replaces the left summary observable by its
predecessor value and integrates the right observable over its literal fibre. -/
theorem predecessorKernel_expect_summary_mul
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (hτ : AdaptiveObservationRule ι τ)
    (p₀ : Coloring M × Coloring N)
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ) (F : Coloring N → ℝ) :
    Coupling.expect (predecessorKernel ι τ κ υ p₀)
      (fun p => G (adaptiveExteriorSummary ι τ p.1) * F p.2) =
    G (adaptiveExteriorSummary ι τ p₀.1) *
      Coupling.expect
        (fiberResamplingLaw N (κ (υ p₀.2))
          (observedPattern N (κ (υ p₀.2)) p₀.2)) F := by
  rw [predecessorKernel, independentColoringCoupling_expect_mul
    (fiberResamplingLaw M (ι (τ p₀.1)) (observedPattern M (ι (τ p₀.1)) p₀.1))
    (fiberResamplingLaw N (κ (υ p₀.2)) (observedPattern N (κ (υ p₀.2)) p₀.2))
    (fun c => G (adaptiveExteriorSummary ι τ c)) F]
  congr 1
  apply SquareIce.RaySpinka.NativeExteriorCell.expect_fiberResamplingLaw_eq_of_observed_eq
  intro c hc
  exact congrArg G ((adaptiveExteriorSummary_eq_observedPattern_iff
    ι τ hτ c p₀.1).mpr hc)

omit [Fintype H] [Fintype I] in
/-- The corresponding predecessor-level formula after mixing. -/
theorem nestedHistoryInput_expect_summary_mul
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (hτ : AdaptiveObservationRule ι τ) (ρ : PMF (Coloring M × Coloring N))
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ) (F : Coloring N → ℝ) :
    Coupling.expect (nestedHistoryInput ι τ κ υ ρ)
      (fun p => G (adaptiveExteriorSummary ι τ p.1) * F p.2) =
    Coupling.expect ρ (fun p₀ => G (adaptiveExteriorSummary ι τ p₀.1) *
      Coupling.expect
        (fiberResamplingLaw N (κ (υ p₀.2))
          (observedPattern N (κ (υ p₀.2)) p₀.2)) F) := by
  classical
  rw [nestedHistoryInput, expect_bind_fintype]
  change (∑ p₀, (ρ p₀).toReal * Coupling.expect (predecessorKernel ι τ κ υ p₀)
      (fun p => G (adaptiveExteriorSummary ι τ p.1) * F p.2)) =
    ∑ p₀, (ρ p₀).toReal * (G (adaptiveExteriorSummary ι τ p₀.1) *
      Coupling.expect (fiberResamplingLaw N (κ (υ p₀.2))
        (observedPattern N (κ (υ p₀.2)) p₀.2)) F)
  apply Finset.sum_congr rfl
  intro p₀ hp₀
  exact congrArg (fun x => (ρ p₀).toReal * x)
    (predecessorKernel_expect_summary_mul hτ p₀ G F)

/-- After the flagged swap, the same predecessor-level formula holds. -/
theorem nestedHistoryTransition_predecessor_expect [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (ρ : PMF (Coloring M × Coloring N))
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ) (F : Coloring N → ℝ) :
    Coupling.expect (nestedHistoryTransition A ρ)
      (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
    Coupling.expect ρ (fun p₀ => G (adaptiveExteriorSummary ι τ p₀.1) *
      Coupling.expect
        (fiberResamplingLaw N (κ (υ p₀.2))
          (observedPattern N (κ (υ p₀.2)) p₀.2)) F) := by
  classical
  rw [nestedHistoryTransition]
  calc
    Coupling.expect ((nestedHistoryInput ι τ κ υ ρ).map (adaptiveHistoryOutput A))
        (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
      Coupling.expect (nestedHistoryInput ι τ κ υ ρ)
        (fun p => G (adaptiveExteriorSummary ι τ
          (adaptiveHistoryOutput A p).2.2.2.1) * F (adaptiveHistoryOutput A p).2.2.2.2) := by
      exact (Coupling.expect_comp_of_map (nestedHistoryInput ι τ κ υ ρ)
        ((nestedHistoryInput ι τ κ υ ρ).map (adaptiveHistoryOutput A))
        (adaptiveHistoryOutput A) rfl _).symm
    _ = Coupling.expect (nestedHistoryInput ι τ κ υ ρ)
        (fun p => G (adaptiveExteriorSummary ι τ p.1) * F p.2) := by
      congr 1
      funext p
      have hp := adaptiveHistoryOutput_exteriorSummary_second A hτ p
      have hp1 := congrArg Prod.fst hp
      have hp2 := congrArg Prod.snd hp
      change G (adaptiveExteriorSummary ι τ (adaptiveHistoryOutput A p).2.2.2.1) *
        F (adaptiveHistoryOutput A p).2.2.2.2 = _
      simp only at hp1 hp2
      rw [hp1, hp2]
    _ = _ := nestedHistoryInput_expect_summary_mul hτ ρ G F

/-- Exterior/whole-second factorization survives on a correlated predecessor.
The predecessor hypothesis is an actual factorization for the transformed
right observable, not independence of two full configurations after the step. -/
theorem nestedHistoryTransition_expect_exteriorSummary_mul [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (ρ : PMF (Coloring M × Coloring N))
    (hρfst : ρ.map Prod.fst = PMF.uniformOfFintype (Coloring M))
    (hρsnd : ρ.map Prod.snd = PMF.uniformOfFintype (Coloring N))
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ)
    (hind : ∀ F' : Coloring N → ℝ,
      Coupling.expect ρ (fun p => G (adaptiveExteriorSummary ι τ p.1) * F' p.2) =
      Coupling.expect (ρ.map Prod.fst) (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (ρ.map Prod.snd) F')
    (F : Coloring N → ℝ) :
    Coupling.expect (nestedHistoryTransition A ρ)
      (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
    Coupling.expect (PMF.uniformOfFintype (Coloring M))
      (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (PMF.uniformOfFintype (Coloring N)) F := by
  classical
  let F₀ : Coloring N → ℝ := fun d =>
    Coupling.expect
      (fiberResamplingLaw N (κ (υ d)) (observedPattern N (κ (υ d)) d)) F
  calc
    Coupling.expect (nestedHistoryTransition A ρ)
        (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
      Coupling.expect ρ (fun p₀ => G (adaptiveExteriorSummary ι τ p₀.1) * F₀ p₀.2) :=
        nestedHistoryTransition_predecessor_expect A hτ ρ G F
    _ = Coupling.expect (ρ.map Prod.fst)
          (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (ρ.map Prod.snd) F₀ := hind F₀
    _ = Coupling.expect (PMF.uniformOfFintype (Coloring M))
          (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (PMF.uniformOfFintype (Coloring N)) F := by
      rw [hρfst]
      congr 1
      calc
        Coupling.expect (ρ.map Prod.snd) F₀ =
            Coupling.expect ((ρ.map Prod.snd).bind fun d =>
              fiberResamplingLaw N (κ (υ d)) (observedPattern N (κ (υ d)) d)) F := by
          rw [expect_bind_fintype]
          rfl
        _ = Coupling.expect (adaptiveExplorationResamplingLaw N κ υ) F := by
          rw [hρsnd]
          rfl
        _ = Coupling.expect (PMF.uniformOfFintype (Coloring N)) F := by
          rw [adaptiveExplorationResamplingLaw_eq_uniform N κ υ hυ]

/-- The paired output of one native transition, retained as the correlated
predecessor for the next iteration. -/
noncomputable def previousPairLaw [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    PMF (Coloring M × Coloring N) :=
  (adaptiveHistoryTransition A).map (fun q => (q.2.2.2.1, q.2.2.2.2))

omit [Fintype H] [Fintype I] in
@[simp] theorem previousPairLaw_fst [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    (previousPairLaw A).map Prod.fst = PMF.uniformOfFintype (Coloring M) := by
  classical
  rw [previousPairLaw, PMF.map_comp]
  change (adaptiveHistoryTransition A).map (fun q => q.2.2.2.1) = _
  exact adaptiveHistoryTransition_fst A hτ hυ

omit [Fintype H] [Fintype I] in
@[simp] theorem previousPairLaw_snd [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hυ : AdaptiveObservationRule κ υ) :
    (previousPairLaw A).map Prod.snd = PMF.uniformOfFintype (Coloring N) := by
  classical
  rw [previousPairLaw, PMF.map_comp]
  change (adaptiveHistoryTransition A).map (fun q => q.2.2.2.2) = _
  exact adaptiveHistoryTransition_snd A hυ

/-- The first transition supplies the exact predecessor factorization needed
by the next iteration, for every transformed observable of its second output. -/
theorem previousPairLaw_factorization [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ)
    (F' : Coloring N → ℝ) :
    Coupling.expect (previousPairLaw A)
      (fun p => G (adaptiveExteriorSummary ι τ p.1) * F' p.2) =
    Coupling.expect ((previousPairLaw A).map Prod.fst)
      (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect ((previousPairLaw A).map Prod.snd) F' := by
  classical
  calc
    Coupling.expect (previousPairLaw A)
        (fun p => G (adaptiveExteriorSummary ι τ p.1) * F' p.2) =
      Coupling.expect (adaptiveHistoryTransition A)
        (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F' q.2.2.2.2) := by
      exact (Coupling.expect_comp_of_map (adaptiveHistoryTransition A) (previousPairLaw A)
        (fun q => (q.2.2.2.1, q.2.2.2.2)) rfl
        (fun p => G (adaptiveExteriorSummary ι τ p.1) * F' p.2)).symm
    _ = Coupling.expect (PMF.uniformOfFintype (Coloring M))
          (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (PMF.uniformOfFintype (Coloring N)) F' :=
      adaptiveHistoryTransition_expect_exteriorSummary_mul A hτ hυ G F'
    _ = _ := by rw [previousPairLaw_fst A hτ hυ, previousPairLaw_snd A hυ]

/-- The actual subsequent state law: use the correlated paired output of the
first transition as the predecessor of the next. -/
noncomputable def subsequentHistoryTransition [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (B A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    PMF (AdaptiveHistoryState M N H I) :=
  nestedHistoryTransition B (previousPairLaw A)

/-- Concrete downstream second-iteration consumer: both finite marginals and
exterior/second factorization hold after the correlated predecessor step. -/
theorem subsequentHistoryTransition_law [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (B A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ ) (hυ : AdaptiveObservationRule κ υ) :
    (subsequentHistoryTransition B A).map (fun q => q.2.2.2.1) =
      PMF.uniformOfFintype (Coloring M) ∧
    (subsequentHistoryTransition B A).map (fun q => q.2.2.2.2) =
      PMF.uniformOfFintype (Coloring N) ∧
    (∀ (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ) (F : Coloring N → ℝ),
      Coupling.expect (subsequentHistoryTransition B A)
        (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
      Coupling.expect (PMF.uniformOfFintype (Coloring M))
        (fun c => G (adaptiveExteriorSummary ι τ c)) *
          Coupling.expect (PMF.uniformOfFintype (Coloring N)) F) := by
  refine ⟨nestedHistoryTransition_fst B hτ hυ (previousPairLaw A)
      (previousPairLaw_fst A hτ hυ),
    nestedHistoryTransition_snd B hυ (previousPairLaw A) (previousPairLaw_snd A hυ), ?_⟩
  intro G F
  exact nestedHistoryTransition_expect_exteriorSummary_mul B hτ hυ (previousPairLaw A)
    (previousPairLaw_fst A hτ hυ) (previousPairLaw_snd A hυ) G
    (previousPairLaw_factorization A hτ hυ G) F

end
end SquareIce.RaySpinka.AdaptiveHistoryTransition.Nested
