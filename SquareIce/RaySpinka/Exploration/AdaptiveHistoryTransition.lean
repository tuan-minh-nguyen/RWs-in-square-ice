import SquareIce.RaySpinka.Geometry.OuterBeforeInnerCommonCircuit
import SquareIce.RaySpinka.Exploration.AdaptiveDomainMarkov

/-!
# One transition between genuinely adaptive exterior histories

A common circuit is selected from the two stopped exterior histories. Its
interior lies in the still unexplored part of each colouring. Two literal
adaptive extension-fibre resampling kernels supply the current state. The
common-circuit exchange is performed separately on every history fibre.

Exterior invariance proves that the selected branch is unchanged by the
exchange. Thus the history-dependent exchange is itself an involution. The
flagged output retains both histories and has exact original marginals,
exact first-exterior/second-colouring factorization, and whole-interior
disagreement exactly on the failure event.

This is one finite transition. It does not supply a common-zero return,
absolute-height domination, loop probabilities, a scale tail, or recursion.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveHistoryTransition

open FiniteColoringModel
open SquareIce.RaySpinka
noncomputable section

local instance adaptiveHistoryPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V W K L J H I : Type*}
  [Fintype V] [Fintype W] [Fintype K] [Fintype L] [Fintype J]
  [Fintype H] [Fintype I]

/-- Finite exterior history data selecting a candidate circuit. The last two
fields say precisely that the selected common interior is contained in the
current unexplored region on each side. -/
structure ExteriorCircuitSelection
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I) where
  intoLeft : H → I → J → V
  intoRight : H → I → J → W
  circuit : H → I → Finset J
  spliceSpec : ∀ h i, CommonCircuitSpliceSpec M N
    (intoLeft h i) (intoRight h i) (circuit h i)
  left_unexplored : ∀ h i j, intoLeft h i j ∉ Set.range (ι h)
  right_unexplored : ∀ h i j, intoRight h i j ∉ Set.range (κ i)

/-- The output state retains the exterior histories, the exact success flag,
and both complete finite colourings. -/
abbrev AdaptiveHistoryState (M : FiniteColoringModel V)
    (N : FiniteColoringModel W) (H I : Type*) :=
  H × I × (Bool × (Coloring M × Coloring N))

/-- The candidate specification selected at an input pair. -/
abbrev selectedSpec {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) :=
  A.spliceSpec (τ p.1) (υ p.2)

/-- Exchange the selected interiors on its common-circuit event and do
nothing off that event. -/
def adaptiveCircuitSwap [Nonempty J] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) : Coloring M × Coloring N :=
  commonCircuitSwap (selectedSpec A p) p

/-- The native flagged transition, including the history needed by the next
stop-or-loop operation. -/
def adaptiveHistoryOutput [Nonempty J] {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) : AdaptiveHistoryState M N H I :=
  (τ p.1, υ p.2, outerBeforeInnerOutput (selectedSpec A p) p)

/-- Whole-interior agreement in the selected branch recorded by a state. -/
def StateInteriorAgreement {M : FiniteColoringModel V}
    {N : FiniteColoringModel W} {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (q : AdaptiveHistoryState M N H I) : Prop :=
  CommonInteriorAgreement (A.intoLeft q.1 q.2.1)
    (A.intoRight q.1 q.2.1) q.2.2.2.1 q.2.2.2.2

/-- The success flag of a retained state. -/
def StateSuccess {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    (q : AdaptiveHistoryState M N H I) : Bool := q.2.2.1

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- Values outside the currently selected left interior are unchanged. -/
theorem adaptiveCircuitSwap_fst_apply_of_not_mem [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) {z : V}
    (hz : z ∉ Set.range (A.intoLeft (τ p.1) (υ p.2))) :
    (adaptiveCircuitSwap A p).1.1 z = p.1.1 z := by
  simpa [adaptiveCircuitSwap, outerBeforeInnerOutput] using
    (outerBeforeInnerOutput_first_exterior (selectedSpec A p) p hz)

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The second coordinate of a common-circuit exchange is the first coordinate
of the exchange with the two sides reversed. -/
lemma commonCircuitSwap_snd_eq_reverse_fst [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : J → V} {κ : J → W} {C : Finset J}
    (s : CommonCircuitSpliceSpec M N ι κ C)
    (p : Coloring M × Coloring N) :
    (commonCircuitSwap s p).2 = (commonCircuitSwap s.symm (p.2, p.1)).1 := by
  classical
  by_cases hs : CommonCircuit ι κ C p.1 p.2
  · simp only [commonCircuitSwap, dif_pos hs, dif_pos hs.symm]
  · have hs' : ¬ CommonCircuit κ ι C p.2 p.1 := fun h => hs h.symm
    simp [commonCircuitSwap, hs, hs']

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- Values outside the currently selected right interior are unchanged. -/
theorem adaptiveCircuitSwap_snd_apply_of_not_mem [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) {z : W}
    (hz : z ∉ Set.range (A.intoRight (τ p.1) (υ p.2))) :
    (adaptiveCircuitSwap A p).2.1 z = p.2.1 z := by
  change (commonCircuitSwap (selectedSpec A p) p).2.1 z = p.2.1 z
  rw [commonCircuitSwap_snd_eq_reverse_fst]
  exact outerBeforeInnerOutput_first_exterior (selectedSpec A p).symm
    (p.2, p.1) hz

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The whole revealed left exterior, not merely one vertex, is invariant. -/
theorem adaptiveCircuitSwap_left_restrict [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) :
    restrict (ι (τ p.1)) (adaptiveCircuitSwap A p).1.1 =
      restrict (ι (τ p.1)) p.1.1 := by
  funext k
  apply adaptiveCircuitSwap_fst_apply_of_not_mem
  rintro ⟨j, hj⟩
  exact A.left_unexplored (τ p.1) (υ p.2) j ⟨k, hj.symm⟩

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The whole revealed right exterior is invariant. -/
theorem adaptiveCircuitSwap_right_restrict [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) :
    restrict (κ (υ p.2)) (adaptiveCircuitSwap A p).2.1 =
      restrict (κ (υ p.2)) p.2.1 := by
  funext l
  apply adaptiveCircuitSwap_snd_apply_of_not_mem
  rintro ⟨j, hj⟩
  exact A.right_unexplored (τ p.1) (υ p.2) j ⟨l, hj.symm⟩

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- Stopping compatibility turns exterior invariance into exact branch
stability on the left. -/
theorem adaptiveCircuitSwap_left_history [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (p : Coloring M × Coloring N) :
    τ (adaptiveCircuitSwap A p).1 = τ p.1 := by
  symm
  apply hτ p.1 (adaptiveCircuitSwap A p).1
  exact (adaptiveCircuitSwap_left_restrict A p).symm

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The selected right history is stable for the same reason. -/
theorem adaptiveCircuitSwap_right_history [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hυ : AdaptiveObservationRule κ υ) (p : Coloring M × Coloring N) :
    υ (adaptiveCircuitSwap A p).2 = υ p.2 := by
  symm
  apply hυ p.2 (adaptiveCircuitSwap A p).2
  exact (adaptiveCircuitSwap_right_restrict A p).symm

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The history-dependent exchange is involutive; no fixed-circuit substitute
or separate branch-stability premise is needed. -/
theorem adaptiveCircuitSwap_involutive [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (p : Coloring M × Coloring N) :
    adaptiveCircuitSwap A (adaptiveCircuitSwap A p) = p := by
  have hleft := adaptiveCircuitSwap_left_history A hτ p
  have hright := adaptiveCircuitSwap_right_history A hυ p
  change commonCircuitSwap (selectedSpec A (adaptiveCircuitSwap A p))
    (adaptiveCircuitSwap A p) = p
  simp only [hleft, hright]
  exact commonCircuitSwap_involutive (selectedSpec A p) p

/-- The history-selected exchange as a self-equivalence. -/
def adaptiveCircuitSwapEquiv [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    Coloring M × Coloring N ≃ Coloring M × Coloring N where
  toFun := adaptiveCircuitSwap A
  invFun := adaptiveCircuitSwap A
  left_inv := adaptiveCircuitSwap_involutive A hτ hυ
  right_inv := adaptiveCircuitSwap_involutive A hτ hυ

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
private lemma uniform_map_adaptiveCircuitSwapEquiv [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (PMF.uniformOfFintype (Coloring M × Coloring N)).map
      (adaptiveCircuitSwapEquiv A hτ hυ) =
        PMF.uniformOfFintype (Coloring M × Coloring N) := by
  classical
  apply PMF.ext
  intro p
  rw [PMF.map_apply, tsum_eq_single ((adaptiveCircuitSwapEquiv A hτ hυ).symm p)]
  · simp [PMF.uniformOfFintype_apply]
  · intro q hq
    have hne : p ≠ adaptiveCircuitSwapEquiv A hτ hυ q := by
      intro heq
      apply hq
      apply (adaptiveCircuitSwapEquiv A hτ hυ).injective
      simpa using heq.symm
    simp [hne]

/-- The actual current law: each side is obtained by its own adaptive reveal
and uniform extension-fibre resampling, with independence across the two
sides at the start of this transition. -/
noncomputable def historyResamplingInput
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    PMF (Coloring M × Coloring N) :=
  independentColoringCoupling
    (adaptiveExplorationResamplingLaw M ι τ)
    (adaptiveExplorationResamplingLaw N κ υ)

omit [Fintype H] [Fintype I] in
/-- Adaptive domain--Markov disintegration identifies the input with the
product of the two original finite uniform laws. -/
theorem historyResamplingInput_eq_independent
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H)
    (κ : I → L → W) (υ : Coloring N → I)
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    historyResamplingInput M N ι τ κ υ =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
        (PMF.uniformOfFintype (Coloring N)) := by
  rw [historyResamplingInput,
    adaptiveExplorationResamplingLaw_eq_uniform M ι τ hτ,
    adaptiveExplorationResamplingLaw_eq_uniform N κ υ hυ]

/-- The actual one-iteration state law. -/
noncomputable def adaptiveHistoryTransition [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    PMF (AdaptiveHistoryState M N H I) :=
  (historyResamplingInput M N ι τ κ υ).map (adaptiveHistoryOutput A)

omit [Fintype H] [Fintype I] in
private lemma historyResamplingInput_map_swap [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    (historyResamplingInput M N ι τ κ υ).map (adaptiveCircuitSwap A) =
      independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
        (PMF.uniformOfFintype (Coloring N)) := by
  rw [historyResamplingInput_eq_independent M N ι τ κ υ hτ hυ,
    independentColoringCoupling_uniform]
  exact uniform_map_adaptiveCircuitSwapEquiv A hτ hυ

omit [Fintype H] [Fintype I] in
/-- Exact original first finite marginal after the adaptive transition. -/
@[simp] theorem adaptiveHistoryTransition_fst [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    (adaptiveHistoryTransition A).map (fun q => q.2.2.2.1) =
      PMF.uniformOfFintype (Coloring M) := by
  classical
  rw [adaptiveHistoryTransition, PMF.map_comp]
  have hfun : (fun q : AdaptiveHistoryState M N H I => q.2.2.2.1) ∘
      adaptiveHistoryOutput A = Prod.fst ∘ adaptiveCircuitSwap A := by
    funext p
    simp [adaptiveHistoryOutput, adaptiveCircuitSwap, outerBeforeInnerOutput]
  rw [hfun, ← PMF.map_comp, historyResamplingInput_map_swap A hτ hυ,
    independentColoringCoupling_fst]

omit [Fintype H] [Fintype I] in
/-- Exact original second finite marginal after the adaptive transition. -/
@[simp] theorem adaptiveHistoryTransition_snd [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hυ : AdaptiveObservationRule κ υ) :
    (adaptiveHistoryTransition A).map (fun q => q.2.2.2.2) =
      PMF.uniformOfFintype (Coloring N) := by
  classical
  rw [adaptiveHistoryTransition, PMF.map_comp]
  have hfun : (fun q : AdaptiveHistoryState M N H I => q.2.2.2.2) ∘
      adaptiveHistoryOutput A = Prod.snd := by
    funext p
    simp [adaptiveHistoryOutput, outerBeforeInnerOutput]
  rw [hfun, historyResamplingInput, independentColoringCoupling_snd,
    adaptiveExplorationResamplingLaw_eq_uniform N κ υ hυ]

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- Success and whole-interior agreement agree pointwise in the retained
history. -/
theorem adaptiveHistoryOutput_agreement_iff [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) :
    StateInteriorAgreement A (adaptiveHistoryOutput A p) ↔
      StateSuccess (adaptiveHistoryOutput A p) = true := by
  simpa [StateInteriorAgreement, StateSuccess, adaptiveHistoryOutput] using
    (outerBeforeInnerOutput_agreement_iff (selectedSpec A p) p)

omit [Fintype H] [Fintype K] in
/-- Equal history indices and equality of the two revealed restrictions give
heterogeneous equality of the dependent observed patterns. -/
lemma observedPattern_heq_of_history_eq
    {M : FiniteColoringModel V} {ι : H → K → V} {h h' : H} (hh : h = h')
    (c d : Coloring M)
    (hre : restrict (ι h) c.1 = restrict (ι h) d.1) :
    observedPattern M (ι h) c ≍ observedPattern M (ι h') d := by
  cases hh
  apply heq_of_eq
  apply Subtype.ext
  exact hre

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The retained first exterior/whole-second pair is literally unchanged. -/
theorem adaptiveHistoryOutput_exteriorSummary_second [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (hτ : AdaptiveObservationRule ι τ) (p : Coloring M × Coloring N) :
    (adaptiveExteriorSummary ι τ (adaptiveHistoryOutput A p).2.2.2.1,
      (adaptiveHistoryOutput A p).2.2.2.2) =
    (adaptiveExteriorSummary ι τ p.1, p.2) := by
  apply Prod.ext
  · change adaptiveExteriorSummary ι τ (adaptiveCircuitSwap A p).1 =
      adaptiveExteriorSummary ι τ p.1
    have hbranch := adaptiveCircuitSwap_left_history A hτ p
    apply Sigma.ext hbranch
    apply observedPattern_heq_of_history_eq hbranch
    rw [hbranch]
    exact adaptiveCircuitSwap_left_restrict A p
  · change (adaptiveHistoryOutput A p).2.2.2.2 = p.2
    rfl

omit [Fintype H] [Fintype I] in
/-- The joint law of the retained first exterior and whole second sample is
exactly the original independent joint law. -/
theorem adaptiveHistoryTransition_map_exteriorSummary_second [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ) :
    (adaptiveHistoryTransition A).map
      (fun q => (adaptiveExteriorSummary ι τ q.2.2.2.1, q.2.2.2.2)) =
    (independentColoringCoupling (PMF.uniformOfFintype (Coloring M))
      (PMF.uniformOfFintype (Coloring N))).map
        (fun p => (adaptiveExteriorSummary ι τ p.1, p.2)) := by
  classical
  rw [adaptiveHistoryTransition, PMF.map_comp,
    historyResamplingInput_eq_independent M N ι τ κ υ hτ hυ]
  congr 1
  funext p
  exact adaptiveHistoryOutput_exteriorSummary_second A hτ p

/-- Arbitrary observables of the actual retained first exterior factor
against arbitrary observables of the whole second colouring. -/
theorem adaptiveHistoryTransition_expect_exteriorSummary_mul [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)]
    (hτ : AdaptiveObservationRule ι τ) (hυ : AdaptiveObservationRule κ υ)
    (G : (Σ h : H, FeasiblePattern M (ι h)) → ℝ) (F : Coloring N → ℝ) :
    Coupling.expect (adaptiveHistoryTransition A)
      (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
    Coupling.expect (PMF.uniformOfFintype (Coloring M))
      (fun c => G (adaptiveExteriorSummary ι τ c)) *
        Coupling.expect (PMF.uniformOfFintype (Coloring N)) F := by
  classical
  rw [adaptiveHistoryTransition]
  calc
    Coupling.expect ((historyResamplingInput M N ι τ κ υ).map
        (adaptiveHistoryOutput A))
        (fun q => G (adaptiveExteriorSummary ι τ q.2.2.2.1) * F q.2.2.2.2) =
      Coupling.expect (historyResamplingInput M N ι τ κ υ)
        (fun p => G (adaptiveExteriorSummary ι τ
          (adaptiveHistoryOutput A p).2.2.2.1) *
            F (adaptiveHistoryOutput A p).2.2.2.2) := by
      exact (Coupling.expect_comp_of_map (historyResamplingInput M N ι τ κ υ)
        ((historyResamplingInput M N ι τ κ υ).map (adaptiveHistoryOutput A))
        (adaptiveHistoryOutput A) rfl _).symm
    _ = Coupling.expect (historyResamplingInput M N ι τ κ υ)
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
    _ = _ := by
      rw [historyResamplingInput_eq_independent M N ι τ κ υ hτ hυ]
      exact independentColoringCoupling_expect_mul
        (PMF.uniformOfFintype (Coloring M)) (PMF.uniformOfFintype (Coloring N))
        (fun c => G (adaptiveExteriorSummary ι τ c)) F

omit [Fintype H] [Fintype I] in
/-- Whole-interior disagreement has exactly the failure probability. -/
theorem adaptiveHistoryTransition_disagreement_eq_failure [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (adaptiveHistoryTransition A).toOuterMeasure
      {q | ¬ StateInteriorAgreement A q} =
    (adaptiveHistoryTransition A).toOuterMeasure
      {q | StateSuccess q = false} := by
  classical
  rw [adaptiveHistoryTransition, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply]
  congr 1
  ext p
  change (¬ StateInteriorAgreement A (adaptiveHistoryOutput A p)) ↔
    StateSuccess (adaptiveHistoryOutput A p) = false
  rw [adaptiveHistoryOutput_agreement_iff]
  cases hflag : StateSuccess (adaptiveHistoryOutput A p) <;> simp

omit [Fintype H] [Fintype I] in
/-- A successful state cannot disagree anywhere in the selected interior. -/
theorem adaptiveHistoryTransition_success_disagreement_eq_zero [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    [Nonempty (Coloring M)] [Nonempty (Coloring N)] :
    (adaptiveHistoryTransition A).toOuterMeasure
      {q | StateSuccess q = true ∧ ¬ StateInteriorAgreement A q} = 0 := by
  classical
  rw [adaptiveHistoryTransition, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply_eq_zero_iff]
  apply Set.disjoint_left.mpr
  intro p hp hbad
  exact hbad.2 ((adaptiveHistoryOutput_agreement_iff A p).mpr hbad.1)

omit [Fintype H] [Fintype I] in
/-- The actual stop/loop operation after the transition. `inl` stops with a
successful common-interior pair. `inr` returns the unsuccessful pair for the
next exterior exploration; off success the exchange was the identity, so this
is literally the input pair rather than an artificial fresh sample. -/
def adaptiveStopOrLoop [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N) :
    (Coloring M × Coloring N) ⊕ (Coloring M × Coloring N) :=
  if _hs : CommonCircuit (A.intoLeft (τ p.1) (υ p.2))
      (A.intoRight (τ p.1) (υ p.2)) (A.circuit (τ p.1) (υ p.2)) p.1 p.2 then
    Sum.inl ((adaptiveHistoryOutput A p).2.2.2.1, p.2)
  else Sum.inr p

omit [Fintype H] [Fintype I] [Fintype K] [Fintype L] in
/-- The next stop operation has the required common-interior agreement. -/
theorem adaptiveStopOrLoop_agreement [Nonempty J]
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    {ι : H → K → V} {τ : Coloring M → H}
    {κ : I → L → W} {υ : Coloring N → I}
    (A : ExteriorCircuitSelection M N ι τ κ υ (J := J))
    (p : Coloring M × Coloring N)
    (hs : CommonCircuit (A.intoLeft (τ p.1) (υ p.2))
      (A.intoRight (τ p.1) (υ p.2)) (A.circuit (τ p.1) (υ p.2)) p.1 p.2) :
    ∃ q, adaptiveStopOrLoop A p = Sum.inl q ∧
      CommonInteriorAgreement (A.intoLeft (τ p.1) (υ p.2))
        (A.intoRight (τ p.1) (υ p.2)) q.1 q.2 := by
  refine ⟨((adaptiveHistoryOutput A p).2.2.2.1, p.2), ?_, ?_⟩
  · simp [adaptiveStopOrLoop, hs]
  · simpa [adaptiveHistoryOutput, outerBeforeInnerOutput] using
      (outerBeforeInnerOutput_agree_of_success (selectedSpec A p) p hs)

end
end SquareIce.RaySpinka.AdaptiveHistoryTransition
