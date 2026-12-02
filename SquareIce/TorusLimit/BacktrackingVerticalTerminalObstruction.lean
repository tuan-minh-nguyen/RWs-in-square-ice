import SquareIce.TorusLimit.BacktrackingVerticalHighest

set_option warningAsError true

/-!
# Terminal-side obstruction to vertical-rank highest-path selection

The exponential vertical-area rank is a useful termination certificate for
lower-witness upper detours, but its global minimum need not be the geometric
highest crossing. In the explicit finite-spin configuration below, a short
crossing has smaller rank than every crossing ending at the highest possible
right-side contact, height 42. A self-avoiding backtracking path makes that
contact without meeting the right side earlier.

Every diagonal path from height 36 to height 42 visits heights 36, 37, 38 and
39. Hence its rank strictly exceeds that of the short three-vertex path: the
corresponding four distinct weights are a subpermutation of its weight list.
No exhaustive finite path catalogue, progress monotonicity, lexicographic
ordering, or raw shoelace area is used. This is an obstruction to identifying
`verticalHighestCrossing` with the DKKLM highest path, not a counterexample to
DKKLM's geometric highest-path existence assertion.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction

open Components InfiniteVolume OrderedRectangleCrossings AdaptiveStartSideBlocking

noncomputable section

/-- Positive vertices of a finite graph with a short crossing and a higher
backtracking crossing from the same width-two start. -/
def terminalVertices : Finset Lattice :=
  {(2, 36), (3, 35), (3, 37), (4, 36), (4, 38), (2, 38),
    (3, 39), (2, 40), (3, 41), (4, 42)}

/-- The actual zero-normalized finite-spin height. -/
noncomputable def terminalHeight : Lattice → ℤ :=
  finiteEvenSpinHeight (insert 0 terminalVertices)

lemma terminalHeight_oneLipschitz : OneLipschitz terminalHeight :=
  finiteEvenSpinHeight_oneLipschitz _

lemma terminalHeight_zero : terminalHeight 0 = 0 := by
  apply finiteEvenSpinHeight_zero_of_mem
  exact Finset.mem_insert_self _ _

/-- The actual full-plane square-ice environment. -/
noncomputable def terminalState : Environment :=
  arrowOfHeight terminalHeight terminalHeight_oneLipschitz

lemma normalizedHeight_terminalState : normalizedHeight terminalState = terminalHeight := by
  exact (normalizedHeight_unique terminalHeight_zero
    (arrowOfHeight_rep terminalHeight terminalHeight_oneLipschitz)).symm

lemma evenFace_of_mem_terminalVertices {z : Lattice}
    (hz : z ∈ terminalVertices) : EvenFace z := by
  norm_num [terminalVertices] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

/-- Any diagonal chain in the finite graph is an actual positive signed path. -/
lemma signedAgreementPath_terminalHeight_of_chain {path : List Lattice}
    (hsupp : ∀ v ∈ path, v ∈ terminalVertices)
    (hchain : path.IsChain DiagonalAdjacent) :
    SignedAgreementPath terminalHeight 1 path := by
  have hmem : ∀ v ∈ path, v ∈ insert 0 terminalVertices := by
    intro v hv
    exact Finset.mem_insert_of_mem (hsupp v hv)
  constructor
  · apply List.forall_iff_forall_mem.mpr
    intro v hv
    have he := evenFace_of_mem_terminalVertices (hsupp v hv)
    exact ⟨he, (evenSpin_eq_one_finiteEvenSpinHeight_iff he).mpr (hmem v hv)⟩
  · apply hchain.imp_of_mem_imp
    intro u v hu hv huv
    have heu := evenFace_of_mem_terminalVertices (hsupp u hu)
    have hev := evenFace_of_mem_terminalVertices (hsupp v hv)
    refine ⟨huv, heu, ?_⟩
    have hu1 : evenSpin terminalHeight u = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff heu).mpr (hmem u hu)
    have hv1 : evenSpin terminalHeight v = 1 :=
      (evenSpin_eq_one_finiteEvenSpinHeight_iff hev).mpr (hmem v hv)
    exact hu1.trans hv1.symm

/-- Every positive signed path in the rectangle is supported by the displayed
finite graph. -/
lemma mem_terminalVertices_of_positive_path {path : List Lattice}
    (hp : SignedAgreementPath terminalHeight 1 path)
    (hsupp : ∀ v ∈ path, integerToPlane v ∈ crossingRectangle 0 2 0) :
    ∀ v ∈ path, v ∈ terminalVertices := by
  intro v hv
  have hm := (evenSpin_eq_one_finiteEvenSpinHeight_iff
    (evenFace_mem_signedAgreementPath hp hv)).mp (evenSpin_mem_signedAgreementPath hp hv)
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exfalso
    have hr := (mem_crossingRectangle_iff 0).mp (hsupp 0 hv)
    norm_num [crossingProgress, crossingStart] at hr
  · exact hm

/-- The short crossing used only as a rank comparison, not as the claimed
highest path. -/
def shortTerminalPath : List Lattice := [(2, 36), (3, 37), (4, 38)]

/-- The upper path backtracks horizontally twice before its first right-side
contact at height 42. -/
def highTerminalPath : List Lattice :=
  [(2, 36), (3, 37), (2, 38), (3, 39), (2, 40), (3, 41), (4, 42)]

lemma shortTerminalPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex terminalHeight 0 2 0 1 12 shortTerminalPath := by
  refine ⟨⟨(2, 36), ⟨(4, 38), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by decide⟩
  · norm_num [shortTerminalPath]
  · norm_num [shortTerminalPath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [shortTerminalPath] at hv
    rcases hv with rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · apply signedAgreementPath_terminalHeight_of_chain
    · intro v hv
      norm_num [shortTerminalPath, terminalVertices] at hv ⊢
      tauto
    · norm_num [shortTerminalPath, List.isChain_cons_cons, DiagonalAdjacent]
  · norm_num [crossingOrder]

lemma highTerminalPath_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex terminalHeight 0 2 0 1 12 highTerminalPath := by
  refine ⟨⟨(2, 36), ⟨(4, 42), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, by decide⟩
  · norm_num [highTerminalPath]
  · norm_num [highTerminalPath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [highTerminalPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · apply signedAgreementPath_terminalHeight_of_chain
    · intro v hv
      norm_num [highTerminalPath, terminalVertices] at hv ⊢
      tauto
    · norm_num [highTerminalPath, List.isChain_cons_cons, DiagonalAdjacent]
  · norm_num [crossingOrder]

/-- Every proper vertex of the upper path is strictly left of the opposite
side. -/
theorem highTerminalPath_dropLast_left :
    ∀ v ∈ highTerminalPath.dropLast, v.1 < 4 := by
  decide

/-- A unit-step chain visits every integer level between its endpoints. -/
theorem exists_mem_eq_of_unitStep_chain {path : List Lattice}
    (hchain : path.IsChain (fun u v => |u.2 - v.2| = 1))
    (hne : path ≠ []) {y : ℤ}
    (hlo : (path.head hne).2 ≤ y) (hhi : y ≤ (path.getLast hne).2) :
    ∃ v ∈ path, v.2 = y := by
  induction path with
  | nil => exact (hne rfl).elim
  | cons a tail ih =>
    cases tail with
    | nil =>
        refine ⟨a, by simp, ?_⟩
        simp only [List.head_cons, List.getLast_singleton] at hlo hhi
        omega
    | cons b rest =>
        simp only [List.head_cons] at hlo
        by_cases hay : y ≤ a.2
        · exact ⟨a, by simp, by omega⟩
        · have hstep : |a.2 - b.2| = 1 :=
            (List.isChain_cons_cons.mp hchain).1
          have hby : b.2 ≤ y := by
            rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hstep with h | h <;> omega
          obtain ⟨v, hv, hvy⟩ := ih (List.isChain_cons.mp hchain).2 (by simp) hby
            (by simpa only [List.getLast_cons_cons] using hhi)
          exact ⟨v, by simp [hv], hvy⟩

lemma unitStep_chain_of_diagonal {path : List Lattice}
    (hchain : path.IsChain DiagonalAdjacent) :
    path.IsChain (fun u v => |u.2 - v.2| = 1) := by
  apply hchain.imp
  intro u v huv
  rcases huv with h | h | h | h <;> subst v <;> norm_num

/-- Every actual path reaching the highest right-side contact has strictly
larger vertical-area rank than the short three-vertex path. -/
theorem verticalAreaRank_short_lt_of_getLast_eq_high {path : List Lattice}
    (hp : SelfAvoidingPathCrossingAtStartIndex terminalHeight 0 2 0 1 12 path)
    (hend : path.getLast? = some (4, 42)) :
    verticalAreaRank 0 2 shortTerminalPath < verticalAreaRank 0 2 path := by
  obtain ⟨z, hcross, hi⟩ := hp.1
  obtain ⟨w, hhead, hlast, hstart, hend', hsupp, hsigned⟩ := hcross
  have hhw : w = (4, 42) := by
    rw [hend] at hlast
    exact (Option.some.inj hlast).symm
  subst w
  have hne : path ≠ [] := by
    intro hn
    subst path
    simp at hend
  have hlast42 : path.getLast hne = (4, 42) := by
    rw [List.getLast?_eq_some_getLast hne] at hend
    exact Option.some.inj hend
  have hstartz : z = (2, 36) := by
    have hz := eq_rectangleStartVertex_of_crossesFrom
      (show CrossesFrom (SignedAgreementPath terminalHeight) 0 2 0 1 z from
        ⟨path, (4, 42), hhead, hlast, hstart, hend', hsupp, hsigned⟩) hi
    norm_num [rectangleStartVertex] at hz
    exact hz
  subst z
  have hhead36 : (path.head hne).2 = 36 := by
    rw [List.head?_eq_some_head hne] at hhead
    exact congrArg Prod.snd (Option.some.inj hhead)
  have hlevels (y : ℤ) (hy0 : 36 ≤ y) (hy1 : y ≤ 42) :
      ∃ v ∈ path, v.2 = y := by
    apply exists_mem_eq_of_unitStep_chain
      (unitStep_chain_of_diagonal (hsigned.2.imp fun _ _ h => h.1)) hne
    · rw [hhead36]
      exact hy0
    · rw [hlast42]
      exact hy1
  obtain ⟨v36, hv36, hy36⟩ := hlevels 36 (by norm_num) (by norm_num)
  obtain ⟨v37, hv37, hy37⟩ := hlevels 37 (by norm_num) (by norm_num)
  obtain ⟨v38, hv38, hy38⟩ := hlevels 38 (by norm_num) (by norm_num)
  obtain ⟨v39, hv39, hy39⟩ := hlevels 39 (by norm_num) (by norm_num)
  let W : Lattice → ℕ := verticalVertexWeight 0 2
  let required : List ℕ := [W (2, 36), W (3, 37), W (4, 38), W (2, 39)]
  have hrequired_nodup : required.Nodup := by
    norm_num [required, W, verticalVertexWeight, verticalRankBase,
      verticalRankCeiling, centeredFaceBox]
    decide
  have hrequired_subset : required ⊆ path.map W := by
    intro a ha
    simp only [required, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha | ha | ha
    · subst a
      have heq : W v36 = W (2, 36) := by
        unfold W verticalVertexWeight
        rw [hy36]
      rw [← heq]
      exact List.mem_map_of_mem (f := W) hv36
    · subst a
      have heq : W v37 = W (3, 37) := by
        unfold W verticalVertexWeight
        rw [hy37]
      rw [← heq]
      exact List.mem_map_of_mem (f := W) hv37
    · subst a
      have heq : W v38 = W (4, 38) := by
        unfold W verticalVertexWeight
        rw [hy38]
      rw [← heq]
      exact List.mem_map_of_mem (f := W) hv38
    · subst a
      have heq : W v39 = W (2, 39) := by
        unfold W verticalVertexWeight
        rw [hy39]
      rw [← heq]
      exact List.mem_map_of_mem (f := W) hv39
  obtain ⟨l, hperm, hsublist⟩ := hrequired_nodup.subperm hrequired_subset
  have hsum : l.sum ≤ (path.map W).sum :=
    List.Sublist.sum_le_sum hsublist (fun a _ => Nat.zero_le a)
  have hpos : 0 < W (2, 39) := by
    exact Nat.pow_pos (verticalRankBase_pos 0 2)
  change verticalAreaRank 0 2 shortTerminalPath < (path.map W).sum
  calc
    verticalAreaRank 0 2 shortTerminalPath =
        [W (2, 36), W (3, 37), W (4, 38)].sum := rfl
    _ < required.sum := by
      simp only [required, List.sum_cons, List.sum_nil]
      omega
    _ = l.sum := hperm.sum_eq.symm
    _ ≤ (path.map W).sum := hsum

/-- Highest possible contact on the right side of this explicit finite-spin
rectangle. This is a necessary geometric property of a highest horizontal
crossing, not a proposed replacement path score. -/
def IsHighestRightContact (h : Lattice → ℤ) (path : List Lattice) (w : Lattice) : Prop :=
  SelfAvoidingPathCrossingAtStartIndex h 0 2 0 1 12 path ∧
    path.getLast? = some w ∧
    ∀ q : List Lattice,
      SelfAvoidingPathCrossingAtStartIndex h 0 2 0 1 12 q →
      ∀ v : Lattice, q.getLast? = some v → v.2 ≤ w.2

/-- The backtracking path is a highest right-contact crossing. -/
theorem highTerminalPath_isHighestRightContact :
    IsHighestRightContact terminalHeight highTerminalPath (4, 42) := by
  refine ⟨highTerminalPath_selfAvoiding, by norm_num [highTerminalPath], ?_⟩
  intro q hq v hv
  obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hq.1
  have hvw : v = w := by rw [hv] at hlast; exact Option.some.inj hlast
  subst v
  have hwmem : w ∈ q := List.mem_of_getLast? hlast
  have hwS := mem_terminalVertices_of_positive_path hsigned hsupp w hwmem
  have hwx : w.1 = 4 := by
    norm_num [crossingProgress, crossingStart] at hend
    exact hend
  norm_num [terminalVertices] at hwS
  rcases hwS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- **The vertical-rank selector misses the geometric terminal maximum.** Its
output cannot be a highest right-contact crossing, no matter which minimum the
choice operator returns. -/
theorem verticalHighestCrossing_not_isHighestRightContact
    (hne : (eligibleSelfAvoidingBoxPaths terminalHeight 0 2 0 1 12).Nonempty)
    {w : Lattice} :
    ¬ IsHighestRightContact terminalHeight
      (verticalHighestCrossing terminalHeight 0 2 0 1 12 hne) w := by
  intro hhigh
  rcases hhigh with ⟨hspec, hend, hmax⟩
  have hnot42 : (verticalHighestCrossing terminalHeight 0 2 0 1 12 hne).getLast? ≠
      some (4, 42) := by
    intro hend42
    have hgt := verticalAreaRank_short_lt_of_getLast_eq_high hspec hend42
    have hmin := verticalHighestCrossing_min terminalHeight 0 2 0 1 12 hne
      shortTerminalPath_selfAvoiding
    exact (not_le_of_gt hgt) hmin
  have h42 := hmax highTerminalPath highTerminalPath_selfAvoiding (4, 42)
    (by norm_num [highTerminalPath])
  have hwx : w.1 = 4 := by
    obtain ⟨z, ⟨u, hhead, hlast, hstart, hend', hsupp, hsigned⟩, hi⟩ := hspec.1
    have hvw : w = u := by rw [hend] at hlast; exact Option.some.inj hlast
    subst u
    norm_num [crossingProgress, crossingStart] at hend'
    exact hend'
  have hwS : w ∈ terminalVertices := by
    obtain ⟨z, ⟨u, hhead, hlast, hstart, hend', hsupp, hsigned⟩, hi⟩ := hspec.1
    have hvw : w = u := by rw [hend] at hlast; exact Option.some.inj hlast
    subst u
    exact mem_terminalVertices_of_positive_path hsigned hsupp w
      (List.mem_of_getLast? hend)
  have hwle : w.2 ≤ 42 := by
    norm_num [terminalVertices] at hwS
    rcases hwS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have hw : w = (4, 42) := by
    apply Prod.ext hwx
    omega
  subst w
  exact hnot42 hend

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.VerticalTerminalObstruction
