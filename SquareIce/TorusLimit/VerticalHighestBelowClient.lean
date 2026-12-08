import SquareIce.TorusLimit.VerticalHighestBelow

set_option warningAsError true

/-!
# Actual normalized-height client for vertical-maximal selection

The finite-spin configuration below has an actual negative east crossing at
height twenty and two positive crossings below it.  `clientHigh` backtracks
horizontally and repeats vertices, so it is outside every self-avoiding or
progress-monotone catalogue.  Every positive crossing in this configuration is
vertically dominated by `clientHigh`.  Consequently the genuine maximal-path
selector is vertically equivalent to that actual backtracking witness.

Only the deterministic finite selection is illustrated.  Compatibility of an
entire successive adaptive path history with exterior conditioning remains a
separate gate; no probability estimate is asserted here.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope

/-- Positive selected even faces in the explicit model. -/
def clientPositiveVertices : Finset Lattice :=
  {(2, 0), (3, 1), (2, 2), (3, 3), (2, 4), (3, 5), (4, 4), (4, 0)}

/-- The upper negative crossing. -/
def clientNegative : List Lattice := [(2, 20), (3, 21), (4, 20)]

/-- A lower positive crossing with a repeated vertex and horizontal backtrack. -/
def clientLow : List Lattice := [(2, 0), (3, 1), (2, 2), (3, 1), (4, 0)]

/-- A higher positive crossing with two repetitions and horizontal backtracks. -/
def clientHigh : List Lattice :=
  [(2, 2), (3, 3), (2, 4), (3, 3), (2, 4), (3, 5), (4, 4)]

/-- The zero-normalized finite-spin height. -/
noncomputable def clientHeight : Lattice → ℤ :=
  finiteEvenSpinHeight (insert 0 clientPositiveVertices)

lemma clientHeight_oneLipschitz : OneLipschitz clientHeight :=
  finiteEvenSpinHeight_oneLipschitz _

lemma clientHeight_zero : clientHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_insert_self _ _

/-- An actual full-plane square-ice arrow environment. -/
noncomputable def clientState : Environment :=
  arrowOfHeight clientHeight clientHeight_oneLipschitz

lemma normalizedHeight_clientState : normalizedHeight clientState = clientHeight := by
  exact (normalizedHeight_unique clientHeight_zero
    (arrowOfHeight_rep clientHeight clientHeight_oneLipschitz)).symm

lemma evenFace_of_mem_clientPositiveVertices {v : Lattice}
    (hv : v ∈ clientPositiveVertices) : EvenFace v := by
  norm_num [clientPositiveVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

lemma evenSpin_clientHeight_eq_one_of_mem {v : Lattice}
    (hv : v ∈ clientPositiveVertices) : evenSpin clientHeight v = 1 := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_of_mem_clientPositiveVertices hv)).mpr
  exact Finset.mem_insert_of_mem hv

lemma clientNegative_even : ∀ v ∈ clientNegative, EvenFace v := by
  intro v hv
  norm_num [clientNegative] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma evenSpin_clientNegative_eq_neg_one {v : Lattice} (hv : v ∈ clientNegative) :
    evenSpin clientHeight v = -1 := by
  change evenSpin (finiteEvenSpinHeight (insert 0 clientPositiveVertices)) v = -1
  rw [evenSpin_finiteEvenSpinHeight (clientNegative_even v hv)]
  have hn : v ∉ insert 0 clientPositiveVertices := by
    norm_num [clientNegative] at hv
    rcases hv with rfl | rfl | rfl <;> norm_num [clientPositiveVertices]
  simp only [hn, if_false]

/-- Constructor for an actual signed path with constant selected spin. -/
lemma client_signed_of_chain {path : List Lattice} {sign : ℤ}
    (heven : ∀ v ∈ path, EvenFace v)
    (hspin : ∀ v ∈ path, evenSpin clientHeight v = sign)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath clientHeight sign path := by
  refine ⟨List.forall_iff_forall_mem.mpr fun v hv =>
    ⟨heven v hv, hspin v hv⟩, ?_⟩
  apply hchain.imp_of_mem_imp
  intro u v hu hv huv
  exact ⟨huv, heven u hu, (hspin u hu).trans (hspin v hv).symm⟩

lemma clientLow_signed : SignedAgreementPath clientHeight 1 clientLow := by
  apply client_signed_of_chain
  · intro v hv
    apply evenFace_of_mem_clientPositiveVertices
    norm_num [clientLow, clientPositiveVertices] at hv ⊢
    tauto
  · intro v hv
    apply evenSpin_clientHeight_eq_one_of_mem
    norm_num [clientLow, clientPositiveVertices] at hv ⊢
    tauto
  · norm_num [clientLow, List.isChain_cons_cons, DiagonalAdjacent]

lemma clientHigh_signed : SignedAgreementPath clientHeight 1 clientHigh := by
  apply client_signed_of_chain
  · intro v hv
    apply evenFace_of_mem_clientPositiveVertices
    norm_num [clientHigh, clientPositiveVertices] at hv ⊢
    tauto
  · intro v hv
    apply evenSpin_clientHeight_eq_one_of_mem
    norm_num [clientHigh, clientPositiveVertices] at hv ⊢
    tauto
  · norm_num [clientHigh, List.isChain_cons_cons, DiagonalAdjacent]

lemma clientNegative_signed : SignedAgreementPath clientHeight (-1) clientNegative := by
  apply client_signed_of_chain
  · exact clientNegative_even
  · intro v hv
    exact evenSpin_clientNegative_eq_neg_one hv
  · norm_num [clientNegative, List.isChain_cons_cons, DiagonalAdjacent]

/-- The repeated high path is not self-avoiding. -/
theorem clientHigh_not_nodup : ¬ clientHigh.Nodup := by decide

lemma mem_crossingRectangle_clientPositive {v : Lattice}
    (hv : v ∈ clientPositiveVertices) :
    integerToPlane v ∈ crossingRectangle 0 2 0 := by
  norm_num [clientPositiveVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma clientLow_crossesFromOnPath :
    CrossesFromOnPath clientHeight 0 2 0 1 (2, 0) clientLow := by
  refine ⟨(4, 0), by decide, by decide, ?_, ?_, ?_, clientLow_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    apply mem_crossingRectangle_clientPositive
    norm_num [clientLow, clientPositiveVertices] at hv ⊢
    tauto

lemma clientHigh_crossesFromOnPath :
    CrossesFromOnPath clientHeight 0 2 0 1 (2, 2) clientHigh := by
  refine ⟨(4, 4), by decide, by decide, ?_, ?_, ?_, clientHigh_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    apply mem_crossingRectangle_clientPositive
    norm_num [clientHigh, clientPositiveVertices] at hv ⊢
    tauto

lemma clientNegative_crossesFromOnPath :
    CrossesFromOnPath clientHeight 0 2 0 (-1) (2, 20) clientNegative := by
  refine ⟨(4, 20), by decide, by decide, ?_, ?_, ?_, clientNegative_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [clientNegative] at hv
    rcases hv with rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma strictlyBelow_clientNegative_of_mem {γ : List Lattice}
    (hγ : ∀ v ∈ γ, v ∈ clientPositiveVertices) : StrictlyBelow γ clientNegative := by
  intro v hv w hw hvw
  have hv' := hγ v hv
  have hvy : v.2 ≤ 5 := by
    norm_num [clientPositiveVertices] at hv'
    rcases hv' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hwy : 20 ≤ w.2 := by
    norm_num [clientNegative] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num
  omega

lemma clientLow_positiveCrossingBelow :
    PositiveCrossingBelow clientHeight 0 2 clientNegative clientLow := by
  refine ⟨(2, 0), clientLow_crossesFromOnPath, strictlyBelow_clientNegative_of_mem ?_⟩
  intro v hv
  norm_num [clientLow, clientPositiveVertices] at hv ⊢
  tauto

lemma clientHigh_positiveCrossingBelow :
    PositiveCrossingBelow clientHeight 0 2 clientNegative clientHigh := by
  refine ⟨(2, 2), clientHigh_crossesFromOnPath, strictlyBelow_clientNegative_of_mem ?_⟩
  intro v hv
  norm_num [clientHigh, clientPositiveVertices] at hv ⊢
  tauto

/-- Every positive model path lies in the displayed finite graph. -/
lemma mem_clientPositiveVertices_of_positiveCrossing {γ : List Lattice}
    (hγ : PositiveCrossingBelow clientHeight 0 2 clientNegative γ) :
    ∀ v ∈ γ, v ∈ clientPositiveVertices := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hbelow⟩ := hγ
  intro v hv
  have hm := (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_mem_signedAgreementPath hsigned hv)).mp
      (evenSpin_mem_signedAgreementPath hsigned hv)
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exfalso
    have hr := (mem_crossingRectangle_iff 0).mp (hsupp 0 hv)
    norm_num [crossingProgress, crossingStart] at hr
  · exact hm

/-- Every displayed positive vertex is columnwise dominated by the genuine
backtracking high path. -/
lemma dominated_clientHigh_of_mem {v : Lattice} (hv : v ∈ clientPositiveVertices) :
    ∃ w ∈ clientHigh, v.1 = w.1 ∧ v.2 ≤ w.2 := by
  norm_num [clientPositiveVertices] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(2, 2), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(3, 3), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(2, 2), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(3, 3), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(2, 4), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(3, 5), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(4, 4), by norm_num [clientHigh], by norm_num⟩
  · exact ⟨(4, 4), by norm_num [clientHigh], by norm_num⟩

/-- In this actual model the backtracking path is a greatest footprint, not
merely one maximal branch of a lexicographic order. -/
theorem verticalDominated_clientHigh {γ : List Lattice}
    (hγ : PositiveCrossingBelow clientHeight 0 2 clientNegative γ) :
    VerticalDominated γ clientHigh := by
  intro v hv
  exact dominated_clientHigh_of_mem (mem_clientPositiveVertices_of_positiveCrossing hγ v hv)

lemma clientHigh_positiveCrossingBelow_normalized :
    PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative clientHigh := by
  rw [normalizedHeight_clientState]
  exact clientHigh_positiveCrossingBelow

/-- The selector applied to the actual normalized height. -/
noncomputable def clientSelected : List Lattice :=
  verticalHighestBelow (normalizedHeight clientState) 0 2 clientNegative clientHigh
    clientHigh_positiveCrossingBelow_normalized

/-- Actual-model conclusion: the selected list is a genuine positive crossing
below the actual negative crossing and is vertically equivalent to the explicit
backtracking greatest path. -/
theorem clientSelected_genuine_and_vertical_eq_high :
    PositiveCrossingBelow (normalizedHeight clientState) 0 2 clientNegative clientSelected ∧
      VerticalDominated clientHigh clientSelected ∧
      VerticalDominated clientSelected clientHigh := by
  have hs := verticalHighestBelow_spec (normalizedHeight clientState) 0 2
    clientNegative clientHigh clientHigh_positiveCrossingBelow_normalized
  have hsel : PositiveCrossingBelow clientHeight 0 2 clientNegative clientSelected := by
    rw [← normalizedHeight_clientState]
    exact hs.1
  have hle : VerticalDominated clientSelected clientHigh :=
    verticalDominated_clientHigh hsel
  have hge : VerticalDominated clientHigh clientSelected :=
    hs.2 clientHigh clientHigh_positiveCrossingBelow_normalized hle
  exact ⟨hs.1, hge, hle⟩

/-- The selected path's exact arbitrary-backtracking lower-envelope region is
nested below the preceding actual negative path in the normalized model. -/
theorem clientSelected_belowRegion_subset :
    belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
        (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) clientSelected ⊆
      belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
        (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) clientNegative := by
  obtain ⟨z, hcross, hbelow⟩ := clientSelected_genuine_and_vertical_eq_high.1
  exact belowBacktrackingPathRegion_subset_of_strictlyBelow hcross hbelow

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client
