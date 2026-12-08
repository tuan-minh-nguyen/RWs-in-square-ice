import SquareIce.TorusLimit.VerticalHighestBelowClient
import SquareIce.TorusLimit.DKKLMAdaptiveSpinRaise

set_option warningAsError true

/-!
# Backtracking lower regions are not determined by vertical-maximal history

This is an actual normalized-height counterexample to the natural universal
stability assertion for greatest vertical positive-path histories.  The old
path is `clientHigh`.  Two even spins strictly below it are raised.  The old
negative and positive paths, and also the old path's *greatestness*, survive.
A new genuine backtracking path contains the whole old path and then descends
through the raised vertices.  It is greatest too, but its strict lower region
is a strict subset of the old lower region.

Consequently `positiveCrossingBelow_congr`, vertical maximality, and even a
pointwise greatest footprint do not determine the resampling region.  This is
not an argument about how `Classical.choose` picks a representative.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.HistoryObstruction

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.DKKLMPolarExplored
open SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.MonotoneSignedTrace.AdaptiveSpinRaise
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SmallWidthGeometry
open SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.Client
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.BacktrackingLowerEnvelope

/-- The two faces raised below the old greatest positive path. -/
def addedVertices : Finset Lattice := {(3, -1), (4, -2)}

/-- The actual one-Lipschitz finite-spin height after the below-path change. -/
noncomputable def changedHeight : Lattice → ℤ :=
  finiteEvenSpinHeight ((insert 0 clientPositiveVertices) ∪ addedVertices)

lemma changedHeight_oneLipschitz : OneLipschitz changedHeight :=
  finiteEvenSpinHeight_oneLipschitz _

lemma changedHeight_zero : changedHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

/-- An actual full-plane square-ice state after the change. -/
noncomputable def changedState : Environment :=
  arrowOfHeight changedHeight changedHeight_oneLipschitz

lemma normalizedHeight_changedState : normalizedHeight changedState = changedHeight := by
  exact (normalizedHeight_unique changedHeight_zero
    (arrowOfHeight_rep changedHeight changedHeight_oneLipschitz)).symm

lemma changedHeight_eq_old_of_not_mem {v : Lattice} (hv : v ∉ addedVertices) :
    changedHeight v = clientHeight v := by
  exact finiteEvenSpinHeight_union_eq_of_not_mem_right _ _ hv

/-- The literal strict lower-envelope region of the old positive path. -/
noncomputable def oldBelow : Finset Lattice :=
  belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
    (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) clientHigh

lemma added_mem_oldBelow {v : Lattice} (hv : v ∈ addedVertices) : v ∈ oldBelow := by
  norm_num [addedVertices] at hv
  rcases hv with rfl | rfl <;>
    norm_num [oldBelow, mem_belowBacktrackingPathRegion, mem_closedStrip,
      clientHigh, EvenFace, Int.even_iff]

/-- Heights agree everywhere outside the old resampling region. -/
theorem changedHeight_eq_old_outside_oldBelow {v : Lattice} (hv : v ∉ oldBelow) :
    changedHeight v = clientHeight v := by
  apply changedHeight_eq_old_of_not_mem
  intro hmem
  exact hv (added_mem_oldBelow hmem)

/-- Every old or added face is even. -/
lemma evenFace_of_mem_old_or_added {v : Lattice}
    (hv : v ∈ clientPositiveVertices ∪ addedVertices) : EvenFace v := by
  rcases Finset.mem_union.mp hv with hv | hv
  · exact evenFace_of_mem_clientPositiveVertices hv
  · norm_num [addedVertices] at hv
    rcases hv with rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma evenSpin_changedHeight_eq_one_of_mem {v : Lattice}
    (hv : v ∈ clientPositiveVertices ∪ addedVertices) : evenSpin changedHeight v = 1 := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff (evenFace_of_mem_old_or_added hv)).mpr
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hv)
  · exact Finset.mem_union_right _ hv

/-- Constructor for positive signed paths in the changed actual height. -/
lemma changed_signed_of_chain {path : List Lattice}
    (hsupp : ∀ v ∈ path, v ∈ clientPositiveVertices ∪ addedVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath changedHeight 1 path := by
  refine ⟨List.forall_iff_forall_mem.mpr fun v hv =>
    ⟨evenFace_of_mem_old_or_added (hsupp v hv),
      evenSpin_changedHeight_eq_one_of_mem (hsupp v hv)⟩, ?_⟩
  apply hchain.imp_of_mem_imp
  intro u v hu hv huv
  exact ⟨huv, evenFace_of_mem_old_or_added (hsupp u hu),
    (evenSpin_changedHeight_eq_one_of_mem (hsupp u hu)).trans
      (evenSpin_changedHeight_eq_one_of_mem (hsupp v hv)).symm⟩

lemma mem_crossingRectangle_added {v : Lattice} (hv : v ∈ addedVertices) :
    integerToPlane v ∈ crossingRectangle 0 2 0 := by
  norm_num [addedVertices] at hv
  rcases hv with rfl | rfl <;>
    norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma mem_crossingRectangle_old_or_added {v : Lattice}
    (hv : v ∈ clientPositiveVertices ∪ addedVertices) :
    integerToPlane v ∈ crossingRectangle 0 2 0 := by
  rcases Finset.mem_union.mp hv with hv | hv
  · exact mem_crossingRectangle_clientPositive hv
  · exact mem_crossingRectangle_added hv

/-- The old positive path remains an actual positive crossing after the change. -/
theorem changedHigh_crossesFromOnPath :
    CrossesFromOnPath changedHeight 0 2 0 1 (2, 2) clientHigh := by
  refine ⟨(4, 4), by decide, by decide, ?_, ?_, ?_, ?_⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    apply mem_crossingRectangle_clientPositive
    norm_num [clientHigh, clientPositiveVertices] at hv ⊢
    tauto
  · apply changed_signed_of_chain
    · intro v hv
      apply Finset.mem_union_left
      norm_num [clientHigh, clientPositiveVertices] at hv ⊢
      tauto
    · norm_num [clientHigh, List.isChain_cons_cons, DiagonalAdjacent]

theorem changedHigh_positiveCrossingBelow :
    PositiveCrossingBelow changedHeight 0 2 clientNegative clientHigh := by
  refine ⟨(2, 2), changedHigh_crossesFromOnPath, ?_⟩
  apply strictlyBelow_clientNegative_of_mem
  intro v hv
  norm_num [clientHigh, clientPositiveVertices] at hv ⊢
  tauto

/-- The additional backtracking path.  It starts with all of `clientHigh`, then
backtracks through the old lower branch and the two newly positive faces. -/
def changedBacktracking : List Lattice :=
  clientHigh ++ [(3, 5), (2, 4), (3, 3), (2, 2), (3, 1), (4, 0), (3, -1), (4, -2)]

lemma mem_old_or_added_of_mem_changedBacktracking {v : Lattice}
    (hv : v ∈ changedBacktracking) : v ∈ clientPositiveVertices ∪ addedVertices := by
  norm_num [changedBacktracking, clientHigh, clientPositiveVertices, addedVertices] at hv ⊢
  tauto

lemma changedBacktracking_crossesFromOnPath :
    CrossesFromOnPath changedHeight 0 2 0 1 (2, 2) changedBacktracking := by
  refine ⟨(4, -2), by decide, by decide, ?_, ?_, ?_, ?_⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    exact mem_crossingRectangle_old_or_added (mem_old_or_added_of_mem_changedBacktracking hv)
  · apply changed_signed_of_chain
    · intro v hv
      exact mem_old_or_added_of_mem_changedBacktracking hv
    · norm_num [changedBacktracking, clientHigh, List.isChain_cons_cons, DiagonalAdjacent]

lemma strictlyBelow_changedNegative_of_mem_old_or_added {γ : List Lattice}
    (hγ : ∀ v ∈ γ, v ∈ clientPositiveVertices ∪ addedVertices) :
    StrictlyBelow γ clientNegative := by
  intro v hv w hw _hvw
  have hvy : v.2 ≤ 5 := by
    have hm := hγ v hv
    norm_num [clientPositiveVertices, addedVertices] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hwy : 20 ≤ w.2 := by
    norm_num [clientNegative] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num
  omega

lemma changedBacktracking_positiveCrossingBelow :
    PositiveCrossingBelow changedHeight 0 2 clientNegative changedBacktracking := by
  exact ⟨(2, 2), changedBacktracking_crossesFromOnPath,
    strictlyBelow_changedNegative_of_mem_old_or_added
      (fun _ hv => mem_old_or_added_of_mem_changedBacktracking hv)⟩

lemma mem_old_or_added_of_changedPositiveCrossing {γ : List Lattice}
    (hγ : PositiveCrossingBelow changedHeight 0 2 clientNegative γ) :
    ∀ v ∈ γ, v ∈ clientPositiveVertices ∪ addedVertices := by
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hbelow⟩ := hγ
  intro v hv
  have hm := (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_mem_signedAgreementPath hsigned hv)).mp
      (evenSpin_mem_signedAgreementPath hsigned hv)
  rcases Finset.mem_union.mp hm with hm | hm
  · rcases Finset.mem_insert.mp hm with rfl | hm
    · exfalso
      have hr := (mem_crossingRectangle_iff 0).mp (hsupp 0 hv)
      norm_num [crossingProgress, crossingStart] at hr
    · exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ hm

lemma dominated_changedHigh_of_mem {v : Lattice}
    (hv : v ∈ clientPositiveVertices ∪ addedVertices) :
    ∃ w ∈ clientHigh, v.1 = w.1 ∧ v.2 ≤ w.2 := by
  rcases Finset.mem_union.mp hv with hv | hv
  · exact dominated_clientHigh_of_mem hv
  · norm_num [addedVertices] at hv
    rcases hv with rfl | rfl
    · exact ⟨(3, 3), by norm_num [clientHigh], by norm_num⟩
    · exact ⟨(4, 4), by norm_num [clientHigh], by norm_num⟩

/-- The old path remains a greatest footprint after the below-path change. -/
theorem verticalDominated_changedHigh {γ : List Lattice}
    (hγ : PositiveCrossingBelow changedHeight 0 2 clientNegative γ) :
    VerticalDominated γ clientHigh := by
  intro v hv
  exact dominated_changedHigh_of_mem (mem_old_or_added_of_changedPositiveCrossing hγ v hv)

lemma verticalDominated_clientHigh_changedBacktracking :
    VerticalDominated clientHigh changedBacktracking := by
  intro v hv
  exact ⟨v, by simp [changedBacktracking, hv], rfl, le_rfl⟩

/-- A greatest representative, stronger than the merely maximal order used by
`exists_verticalMaximal_positiveCrossingBelow`. -/
def VerticalGreatest (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (negative γ : List Lattice) : Prop :=
  PositiveCrossingBelow h x n negative γ ∧
    ∀ δ, PositiveCrossingBelow h x n negative δ → VerticalDominated δ γ

lemma clientHigh_verticalGreatest :
    VerticalGreatest clientHeight 0 2 clientNegative clientHigh := by
  exact ⟨clientHigh_positiveCrossingBelow, fun δ hδ => verticalDominated_clientHigh hδ⟩

lemma changedHigh_verticalGreatest :
    VerticalGreatest changedHeight 0 2 clientNegative clientHigh := by
  exact ⟨changedHigh_positiveCrossingBelow, fun δ hδ => verticalDominated_changedHigh hδ⟩

/-- The lower-backtracking path is another greatest representative. -/
theorem changedBacktracking_verticalGreatest :
    VerticalGreatest changedHeight 0 2 clientNegative changedBacktracking := by
  refine ⟨changedBacktracking_positiveCrossingBelow, fun δ hδ => ?_⟩
  exact (verticalDominated_changedHigh hδ).trans verticalDominated_clientHigh_changedBacktracking

/-- The strict lower-envelope region of the new backtracking representative. -/
noncomputable def newBelow : Finset Lattice :=
  belowBacktrackingPathRegion ((0 : Lattice).1 + (2 : ℕ),
    (0 : Lattice).2 - 24 * (2 : ℕ)) 2 (48 * 2) changedBacktracking

/-- Backtracking can only remove faces from the strict lower region when the
old path is retained as a prefix. -/
theorem newBelow_subset_oldBelow : newBelow ⊆ oldBelow := by
  intro v hv
  rw [newBelow, mem_belowBacktrackingPathRegion] at hv
  rw [oldBelow, mem_belowBacktrackingPathRegion]
  refine ⟨hv.1, hv.2.1, fun u hu hcol => hv.2.2 u ?_ hcol⟩
  exact by simp [changedBacktracking, hu]

lemma finalVertex_mem_oldBelow : (4, -2) ∈ oldBelow := by
  apply added_mem_oldBelow
  norm_num [addedVertices]

lemma finalVertex_mem_changedBacktracking : (4, -2) ∈ changedBacktracking := by
  norm_num [changedBacktracking]

lemma finalVertex_not_mem_newBelow : (4, -2) ∉ newBelow := by
  apply not_mem_belowBacktrackingPathRegion_of_mem_path
  exact finalVertex_mem_changedBacktracking

/-- The two greatest histories have different strict lower regions. -/
theorem newBelow_ne_oldBelow : newBelow ≠ oldBelow := by
  intro heq
  have hm : (4, -2) ∈ newBelow := heq.symm ▸ finalVertex_mem_oldBelow
  exact finalVertex_not_mem_newBelow hm

/-- **The named false needed assertion.**  It says that whenever two genuine
positive histories are vertical greatest, and all height changes are in the
old strict lower region, their lower regions coincide. -/
def UniversalGreatestHistoryRegionStability : Prop :=
  ∀ {h g : Lattice → ℤ} {x : Lattice} {n : ℕ} {negative γ δ : List Lattice},
    VerticalGreatest h x n negative γ →
    VerticalGreatest g x n negative δ →
    (∀ v, v ∉ belowBacktrackingPathRegion
        (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ)) n (48 * n) γ → h v = g v) →
    belowBacktrackingPathRegion
        (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ)) n (48 * n) γ =
      belowBacktrackingPathRegion
        (x.1 + (n : ℤ), x.2 - 24 * (n : ℤ)) n (48 * n) δ

/-- Actual-counterexample nullification of the proposed universal stability. -/
theorem not_universalGreatestHistoryRegionStability :
    ¬ UniversalGreatestHistoryRegionStability := by
  intro hstable
  have heq : oldBelow = newBelow := by
    apply hstable clientHigh_verticalGreatest changedBacktracking_verticalGreatest
    intro v hv
    exact (changedHeight_eq_old_outside_oldBelow hv).symm
  exact newBelow_ne_oldBelow heq.symm


/-- The previously revealed negative path is also unchanged as a genuine
signed crossing; this is not merely a formal path list above the positive one. -/
theorem changedNegative_crossesFromOnPath :
    CrossesFromOnPath changedHeight 0 2 0 (-1) (2, 20) clientNegative := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ :=
    clientNegative_crossesFromOnPath
  refine ⟨w, hhead, hlast, hstart, hend, hsupp, ?_⟩
  apply highestStart_signedAgreementPath_congr (fun v hv => ?_) hsigned
  symm
  apply changedHeight_eq_old_of_not_mem
  norm_num [clientNegative] at hv
  rcases hv with rfl | rfl | rfl <;> norm_num [addedVertices]

/-- The below-path update is nonvacuous: the final new vertex really changes
from negative to positive even spin. -/
theorem finalVertex_spin_flips :
    evenSpin clientHeight (4, -2) = -1 ∧ evenSpin changedHeight (4, -2) = 1 := by
  constructor
  · change evenSpin (finiteEvenSpinHeight (insert 0 clientPositiveVertices)) (4, -2) = -1
    rw [evenSpin_finiteEvenSpinHeight (by norm_num [EvenFace, Int.even_iff])]
    norm_num [clientPositiveVertices]
  · apply evenSpin_changedHeight_eq_one_of_mem
    norm_num [addedVertices]

/-- Vertical equivalence in both directions is fully realized by the old and
new greatest paths, but their lower regions differ. -/
theorem vertical_equivalence_does_not_determine_belowRegion :
    VerticalDominated clientHigh changedBacktracking ∧
      VerticalDominated changedBacktracking clientHigh ∧ newBelow ≠ oldBelow := by
  exact ⟨verticalDominated_clientHigh_changedBacktracking,
    verticalDominated_changedHigh changedBacktracking_positiveCrossingBelow,
    newBelow_ne_oldBelow⟩

/-- A sufficient repair for representative-independent geometry: the actual
vertex footprints, rather than only their columnwise maxima, must agree. -/
theorem belowBacktrackingPathRegion_eq_of_toFinset_eq {x : Lattice} {w h : ℕ}
    {γ δ : List Lattice} (heq : γ.toFinset = δ.toFinset) :
    belowBacktrackingPathRegion x w h γ = belowBacktrackingPathRegion x w h δ := by
  ext v
  simp only [mem_belowBacktrackingPathRegion]
  constructor <;> rintro ⟨hstrip, heven, hbelow⟩
  · refine ⟨hstrip, heven, fun u hu hcol => hbelow u ?_ hcol⟩
    exact List.mem_toFinset.mp (heq ▸ List.mem_toFinset.mpr hu)
  · refine ⟨hstrip, heven, fun u hu hcol => hbelow u ?_ hcol⟩
    exact List.mem_toFinset.mp (heq.symm ▸ List.mem_toFinset.mpr hu)

lemma changedHigh_verticalGreatest_normalized :
    VerticalGreatest (normalizedHeight changedState) 0 2 clientNegative clientHigh := by
  rw [normalizedHeight_changedState]
  exact changedHigh_verticalGreatest

lemma changedBacktracking_verticalGreatest_normalized :
    VerticalGreatest (normalizedHeight changedState) 0 2 clientNegative changedBacktracking := by
  rw [normalizedHeight_changedState]
  exact changedBacktracking_verticalGreatest

lemma changedNegative_crossesFromOnPath_normalized :
    CrossesFromOnPath (normalizedHeight changedState) 0 2 0 (-1) (2, 20) clientNegative := by
  rw [normalizedHeight_changedState]
  exact changedNegative_crossesFromOnPath

lemma verticalGreatest_old_normalized :
    VerticalGreatest (normalizedHeight clientState) 0 2 clientNegative clientHigh := by
  rw [normalizedHeight_clientState]
  exact clientHigh_verticalGreatest

/-- The false universal assertion already fails on the normalized heights of
two actual full-plane square-ice environments, not only on an abstract height
function. -/
theorem not_universalGreatestHistoryRegionStability_normalized :
    ¬ UniversalGreatestHistoryRegionStability := by
  intro hstable
  have heq : oldBelow = newBelow := by
    apply hstable
      (γ := clientHigh) (δ := changedBacktracking)
      (verticalGreatest_old_normalized) changedBacktracking_verticalGreatest_normalized
    intro v hv
    rw [normalizedHeight_clientState, normalizedHeight_changedState]
    exact (changedHeight_eq_old_outside_oldBelow hv).symm
  exact newBelow_ne_oldBelow heq.symm

end SquareIce.TorusLimit.DKKLMAuxiliary.VerticalHighestBelow.HistoryObstruction
