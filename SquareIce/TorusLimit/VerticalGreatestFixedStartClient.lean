import SquareIce.TorusLimit.VerticalGreatestFixedStart

set_option warningAsError true

/-!
# Interlaced actual-height client for fixed-start greatest envelopes

At the common start `(4,0)`, `interlacedPathA` is strictly above
`interlacedPathB` in column five and strictly below it in column seven. Both
are genuine self-avoiding positive crossings of a normalized finite-spin
square-ice height and lie strictly below one actual negative crossing. The
fixed-start greatest-envelope theorem therefore dominates two genuinely
incomparable paths, rather than merely selecting among comparable ones.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart.Client

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMPolarExplored

/-- The two interlaced positive branches and their three shared vertices. -/
def interlacedPositiveVertices : Finset Lattice :=
  {(4, 0), (5, 1), (5, -1), (6, 0), (7, 1), (7, -1), (8, 0)}

/-- A negative east crossing strictly above both positive branches. -/
def interlacedNegative : List Lattice :=
  [(4, 20), (5, 21), (6, 20), (7, 21), (8, 20)]

/-- Upper on the first diamond and lower on the second. -/
def interlacedPathA : List Lattice :=
  [(4, 0), (5, 1), (6, 0), (7, -1), (8, 0)]

/-- Lower on the first diamond and upper on the second. -/
def interlacedPathB : List Lattice :=
  [(4, 0), (5, -1), (6, 0), (7, 1), (8, 0)]

/-- Zero-normalized one-Lipschitz height with exactly the displayed positive faces. -/
noncomputable def interlacedHeight : Lattice → ℤ :=
  finiteEvenSpinHeight (insert 0 interlacedPositiveVertices)

lemma interlacedHeight_oneLipschitz : OneLipschitz interlacedHeight :=
  finiteEvenSpinHeight_oneLipschitz _

lemma interlacedHeight_zero : interlacedHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_insert_self _ _

/-- The underlying full-plane square-ice arrow environment. -/
noncomputable def interlacedState : Environment :=
  arrowOfHeight interlacedHeight interlacedHeight_oneLipschitz

lemma normalizedHeight_interlacedState :
    normalizedHeight interlacedState = interlacedHeight := by
  exact (normalizedHeight_unique interlacedHeight_zero
    (arrowOfHeight_rep interlacedHeight interlacedHeight_oneLipschitz)).symm

lemma evenFace_of_mem_interlacedPositiveVertices {v : Lattice}
    (hv : v ∈ interlacedPositiveVertices) : EvenFace v := by
  norm_num [interlacedPositiveVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

lemma evenSpin_interlacedHeight_eq_one_of_mem {v : Lattice}
    (hv : v ∈ interlacedPositiveVertices) : evenSpin interlacedHeight v = 1 := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_of_mem_interlacedPositiveVertices hv)).mpr
  exact Finset.mem_insert_of_mem hv

lemma interlacedNegative_even : ∀ v ∈ interlacedNegative, EvenFace v := by
  intro v hv
  norm_num [interlacedNegative] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma evenSpin_interlacedNegative_eq_neg_one {v : Lattice}
    (hv : v ∈ interlacedNegative) : evenSpin interlacedHeight v = -1 := by
  change evenSpin (finiteEvenSpinHeight (insert 0 interlacedPositiveVertices)) v = -1
  rw [evenSpin_finiteEvenSpinHeight (interlacedNegative_even v hv)]
  have hn : v ∉ insert 0 interlacedPositiveVertices := by
    norm_num [interlacedNegative] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [interlacedPositiveVertices]
  simp only [hn, if_false]

/-- Constructor for a constant-spin signed path in the actual finite-spin model. -/
lemma interlaced_signed_of_chain {path : List Lattice} {sign : ℤ}
    (heven : ∀ v ∈ path, EvenFace v)
    (hspin : ∀ v ∈ path, evenSpin interlacedHeight v = sign)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath interlacedHeight sign path := by
  refine ⟨List.forall_iff_forall_mem.mpr fun v hv => ⟨heven v hv, hspin v hv⟩, ?_⟩
  apply hchain.imp_of_mem_imp
  intro u v hu hv huv
  exact ⟨huv, heven u hu, (hspin u hu).trans (hspin v hv).symm⟩

lemma interlacedPathA_signed : SignedAgreementPath interlacedHeight 1 interlacedPathA := by
  apply interlaced_signed_of_chain
  · intro v hv
    apply evenFace_of_mem_interlacedPositiveVertices
    norm_num [interlacedPathA, interlacedPositiveVertices] at hv ⊢
    tauto
  · intro v hv
    apply evenSpin_interlacedHeight_eq_one_of_mem
    norm_num [interlacedPathA, interlacedPositiveVertices] at hv ⊢
    tauto
  · norm_num [interlacedPathA, List.isChain_cons_cons, DiagonalAdjacent]

lemma interlacedPathB_signed : SignedAgreementPath interlacedHeight 1 interlacedPathB := by
  apply interlaced_signed_of_chain
  · intro v hv
    apply evenFace_of_mem_interlacedPositiveVertices
    norm_num [interlacedPathB, interlacedPositiveVertices] at hv ⊢
    tauto
  · intro v hv
    apply evenSpin_interlacedHeight_eq_one_of_mem
    norm_num [interlacedPathB, interlacedPositiveVertices] at hv ⊢
    tauto
  · norm_num [interlacedPathB, List.isChain_cons_cons, DiagonalAdjacent]

lemma interlacedNegative_signed : SignedAgreementPath interlacedHeight (-1) interlacedNegative := by
  apply interlaced_signed_of_chain
  · exact interlacedNegative_even
  · intro v hv
    exact evenSpin_interlacedNegative_eq_neg_one hv
  · norm_num [interlacedNegative, List.isChain_cons_cons, DiagonalAdjacent]

/-- Both inputs themselves are self-avoiding; self-avoidance is discarded only
by the greatest-envelope merge. -/
theorem interlacedPathA_nodup : interlacedPathA.Nodup := by decide

theorem interlacedPathB_nodup : interlacedPathB.Nodup := by decide

lemma mem_crossingRectangle_of_mem_interlacedPositiveVertices {v : Lattice}
    (hv : v ∈ interlacedPositiveVertices) :
    integerToPlane v ∈ crossingRectangle 0 4 0 := by
  norm_num [interlacedPositiveVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma interlacedPathA_crossesFromOnPath :
    CrossesFromOnPath interlacedHeight 0 4 0 1 (4, 0) interlacedPathA := by
  refine ⟨(8, 0), by decide, by decide, ?_, ?_, ?_, interlacedPathA_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    apply mem_crossingRectangle_of_mem_interlacedPositiveVertices
    norm_num [interlacedPathA, interlacedPositiveVertices] at hv ⊢
    tauto

lemma interlacedPathB_crossesFromOnPath :
    CrossesFromOnPath interlacedHeight 0 4 0 1 (4, 0) interlacedPathB := by
  refine ⟨(8, 0), by decide, by decide, ?_, ?_, ?_, interlacedPathB_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    apply mem_crossingRectangle_of_mem_interlacedPositiveVertices
    norm_num [interlacedPathB, interlacedPositiveVertices] at hv ⊢
    tauto

lemma strictlyBelow_interlacedNegative_of_mem {γ : List Lattice}
    (hγ : ∀ v ∈ γ, v ∈ interlacedPositiveVertices) :
    StrictlyBelow γ interlacedNegative := by
  intro v hv w hw hvw
  have hv' := hγ v hv
  have hvy : v.2 ≤ 1 := by
    norm_num [interlacedPositiveVertices] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hwy : 20 ≤ w.2 := by
    norm_num [interlacedNegative] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> norm_num
  omega

lemma interlacedPathA_positiveCrossingBelowFrom :
    PositiveCrossingBelowFrom interlacedHeight 0 (4, 0) 4
      interlacedNegative interlacedPathA := by
  refine ⟨interlacedPathA_crossesFromOnPath, strictlyBelow_interlacedNegative_of_mem ?_⟩
  intro v hv
  norm_num [interlacedPathA, interlacedPositiveVertices] at hv ⊢
  tauto

lemma interlacedPathB_positiveCrossingBelowFrom :
    PositiveCrossingBelowFrom interlacedHeight 0 (4, 0) 4
      interlacedNegative interlacedPathB := by
  refine ⟨interlacedPathB_crossesFromOnPath, strictlyBelow_interlacedNegative_of_mem ?_⟩
  intro v hv
  norm_num [interlacedPathB, interlacedPositiveVertices] at hv ⊢
  tauto

/-- Neither interlaced input vertically dominates the other. -/
theorem not_verticalDominated_A_B : ¬ VerticalDominated interlacedPathA interlacedPathB := by
  intro hdom
  obtain ⟨w, hw, hfst, hle⟩ := hdom (5, 1) (by decide)
  norm_num [interlacedPathB] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem not_verticalDominated_B_A : ¬ VerticalDominated interlacedPathB interlacedPathA := by
  intro hdom
  obtain ⟨w, hw, hfst, hle⟩ := hdom (7, 1) (by decide)
  norm_num [interlacedPathA] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp_all

lemma interlacedNegative_crossesFromOnPath :
    CrossesFromOnPath interlacedHeight 0 4 0 (-1) (4, 20) interlacedNegative := by
  refine ⟨(8, 20), by decide, by decide, ?_, ?_, ?_, interlacedNegative_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [interlacedNegative] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma interlacedNegative_crossesFromOnPath_normalized :
    CrossesFromOnPath (normalizedHeight interlacedState) 0 4 0 (-1) (4, 20)
      interlacedNegative := by
  rw [normalizedHeight_interlacedState]
  exact interlacedNegative_crossesFromOnPath

lemma interlacedPathA_positiveCrossingBelowFrom_normalized :
    PositiveCrossingBelowFrom (normalizedHeight interlacedState) 0 (4, 0) 4
      interlacedNegative interlacedPathA := by
  rw [normalizedHeight_interlacedState]
  exact interlacedPathA_positiveCrossingBelowFrom

lemma interlacedPathB_positiveCrossingBelowFrom_normalized :
    PositiveCrossingBelowFrom (normalizedHeight interlacedState) 0 (4, 0) 4
      interlacedNegative interlacedPathB := by
  rw [normalizedHeight_interlacedState]
  exact interlacedPathB_positiveCrossingBelowFrom

/-- A greatest path for the complete fixed-start class on the actual normalized height. -/
noncomputable def interlacedGreatest : List Lattice :=
  Classical.choose (exists_greatest_positiveCrossingBelowFrom
    (normalizedHeight interlacedState) 0 (4, 0) 4 interlacedNegative
    ⟨interlacedPathA, interlacedPathA_positiveCrossingBelowFrom_normalized⟩)

theorem interlacedGreatest_spec :
    PositiveCrossingBelowFrom (normalizedHeight interlacedState) 0 (4, 0) 4
      interlacedNegative interlacedGreatest ∧
    ∀ δ, PositiveCrossingBelowFrom (normalizedHeight interlacedState) 0 (4, 0) 4
      interlacedNegative δ → VerticalDominated δ interlacedGreatest := by
  exact Classical.choose_spec (exists_greatest_positiveCrossingBelowFrom
    (normalizedHeight interlacedState) 0 (4, 0) 4 interlacedNegative
    ⟨interlacedPathA, interlacedPathA_positiveCrossingBelowFrom_normalized⟩)

/-- Actual-model conclusion: one genuine positive path below the negative
history dominates both incomparable interlaced branches. -/
theorem interlacedGreatest_dominates_both :
    PositiveCrossingBelowFrom (normalizedHeight interlacedState) 0 (4, 0) 4
      interlacedNegative interlacedGreatest ∧
    VerticalDominated interlacedPathA interlacedGreatest ∧
    VerticalDominated interlacedPathB interlacedGreatest := by
  exact ⟨interlacedGreatest_spec.1,
    interlacedGreatest_spec.2 _ interlacedPathA_positiveCrossingBelowFrom_normalized,
    interlacedGreatest_spec.2 _ interlacedPathB_positiveCrossingBelowFrom_normalized⟩

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.GreatestFixedStart.Client
