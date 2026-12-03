import SquareIce.Probability.RaySpinkaAdaptiveHistoryTransitionClient

/-!
# A genuinely nonconstant exterior-selected circuit branch

On `diamond 6 ⊃ diamond 3`, the complete revealed exterior of the smaller
box determines which of two translated five-point interiors is exchanged.
Both interiors are strictly inside the smaller box. Their common circuits
are the four noncentral labels. Two actual proper colourings, obtained by
translating the established plus/minus colourings to `(4,0)`, realize opposite
branches without changing the frozen boundary of `diamond 6`.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient

open FiniteColoringModel
open SquareIce.RaySpinka
open SquareIce.RaySpinka.AdaptiveHistoryTransition
noncomputable section

set_option maxHeartbeats 800000
set_option maxRecDepth 4000

local instance diamondOneNonempty : Nonempty (diamond 1) :=
  ⟨⟨(0, 0), by norm_num [mem_diamond]⟩⟩

/-- Vertices of the larger domain outside the smaller sampled domain. -/
abbrev BranchOuterVertex := {z : diamond 6 // z.1 ∉ diamond 3}

/-- The whole revealed exterior pattern is the finite history. -/
abbrev BranchHistory := BranchOuterVertex → ZMod 3

/-- Inclusion of an observed exterior vertex in the larger domain. -/
def branchObservationAt : BranchOuterVertex → diamond 6 := fun z => z.1

/-- The adaptive observation ignores its history index, while the stopping
rule retains the complete revealed exterior pattern. -/
def branchObservation : BranchHistory → BranchOuterVertex → diamond 6 :=
  fun _ z => branchObservationAt z

/-- Retain exactly the exterior pattern, including its feasible extension. -/
def branchStop : Coloring (squareLatticeModel (diamond 6) 0 1) → BranchHistory :=
  fun c => restrict branchObservationAt c.1

lemma branchStop_adaptive : AdaptiveObservationRule branchObservation branchStop := by
  intro c d hcd
  exact hcd

/-- The revealed exterior point `(4,0)` controls the branch. -/
def branchObservationPoint : BranchOuterVertex :=
  ⟨⟨(4, 0), by norm_num [mem_diamond]⟩, by norm_num [mem_diamond]⟩

/-- `false` chooses the unshifted interior; `true` chooses its east translate. -/
def branchSelector (h : BranchHistory) : Bool := decide (h branchObservationPoint = 1)

/-- Coordinates of the two candidate interiors. -/
def candidateCoordinates (b : Bool) (z : diamond 1) : ℤ × ℤ :=
  z.1 + if b then (1, 0) else (0, 0)

/-- The centre and four arm labels of a five-point interior. -/
def candidateCentre : diamond 1 := ⟨(0, 0), by norm_num [mem_diamond]⟩
def candidateEast : diamond 1 := ⟨(1, 0), by norm_num [mem_diamond]⟩
def candidateWest : diamond 1 := ⟨(-1, 0), by norm_num [mem_diamond]⟩
def candidateNorth : diamond 1 := ⟨(0, 1), by norm_num [mem_diamond]⟩
def candidateSouth : diamond 1 := ⟨(0, -1), by norm_num [mem_diamond]⟩

/-- Candidate coordinates embedded in the larger proper-colouring domain. -/
def candidateToSix (b : Bool) (z : diamond 1) : diamond 6 :=
  ⟨candidateCoordinates b z, by
    rcases z with ⟨⟨x, y⟩, hz⟩
    cases b <;>
      simp [candidateCoordinates, mem_diamond] at hz ⊢ <;> omega⟩

/-- The same candidate coordinates embedded in the smaller domain. -/
def candidateToThree (b : Bool) (z : diamond 1) : diamond 3 :=
  ⟨candidateCoordinates b z, by
    rcases z with ⟨⟨x, y⟩, hz⟩
    cases b <;>
      simp [candidateCoordinates, mem_diamond] at hz ⊢ <;> omega⟩

/-- The four arms of either translated five-point interior form its separating
circuit. -/
def candidateCircuit : Finset (diamond 1) :=
  Finset.univ.filter fun z => z.1 ≠ (0, 0)

lemma candidateCoordinates_injective (b : Bool) :
    Function.Injective (candidateCoordinates b) := by
  intro z w h
  apply Subtype.ext
  exact add_right_cancel h

/-- Every adjacency leaving a translated five-point interior starts at a
noncentral label. -/
lemma mem_candidateCircuit_of_adj_not_mem (b : Bool) (k : diamond 1) {z : ℤ × ℤ}
    (hadj : ColoringAdjacent (candidateCoordinates b k) z)
    (hz : z ∉ Set.range (candidateCoordinates b)) : k ∈ candidateCircuit := by
  by_cases hk : k.1 = (0, 0)
  · have hk0 : k = candidateCentre := Subtype.ext hk
    subst k
    exfalso
    apply hz
    rcases hadj with hadj | hadj | hadj | hadj
    · refine ⟨candidateEast, ?_⟩
      apply Prod.ext <;> cases b <;> simp [candidateCoordinates, candidateCentre, candidateEast, east, Prod.ext_iff] at hadj ⊢ <;> omega
    · refine ⟨candidateWest, ?_⟩
      apply Prod.ext <;> cases b <;> simp [candidateCoordinates, candidateCentre, candidateWest, east, Prod.ext_iff] at hadj ⊢ <;> omega
    · refine ⟨candidateNorth, ?_⟩
      apply Prod.ext <;> cases b <;> simp [candidateCoordinates, candidateCentre, candidateNorth, north, Prod.ext_iff] at hadj ⊢ <;> omega
    · refine ⟨candidateSouth, ?_⟩
      apply Prod.ext <;> cases b <;> simp [candidateCoordinates, candidateCentre, candidateSouth, north, Prod.ext_iff] at hadj ⊢ <;> omega
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩

lemma candidateToSix_not_internalBoundary (b : Bool) (k : diamond 1) :
    candidateToSix b k ∉ internalBoundary (diamond 6) := by
  rw [mem_internalBoundary]
  push Not
  rcases k with ⟨⟨x, y⟩, hk⟩
  rw [mem_diamond] at hk
  rcases hk with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  cases b <;> interval_cases x <;> interval_cases y <;>
    norm_num [candidateToSix, candidateCoordinates, east, north, west, south,
      mem_diamond] at *

lemma candidateToThree_not_internalBoundary (b : Bool) (k : diamond 1) :
    candidateToThree b k ∉ internalBoundary (diamond 3) := by
  rw [mem_internalBoundary]
  push Not
  rcases k with ⟨⟨x, y⟩, hk⟩
  rw [mem_diamond] at hk
  rcases hk with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  cases b <;> interval_cases x <;> interval_cases y <;>
    norm_num [candidateToThree, candidateCoordinates, east, north, west, south,
      mem_diamond] at *

/-- Both selected labelled interiors and circuits satisfy the exact splice
specification on the actual square-lattice models. -/
theorem candidateSpec (b : Bool) :
    CommonCircuitSpliceSpec (squareLatticeModel (diamond 6) 0 1)
      (squareLatticeModel (diamond 3) 0 1)
      (candidateToSix b) (candidateToThree b) candidateCircuit where
  injective_left := by
    intro z w h
    apply candidateCoordinates_injective b
    exact congrArg (fun q : diamond 6 => q.1) h
  injective_right := by
    intro z w h
    apply candidateCoordinates_injective b
    exact congrArg (fun q : diamond 3 => q.1) h
  adj_iff := fun _ _ => Iff.rfl
  mem_circuit_of_left_adj_inside_outside := by
    intro k z hadj hz
    apply mem_candidateCircuit_of_adj_not_mem b k hadj
    rintro ⟨j, hj⟩
    apply hz
    exact ⟨j, Subtype.ext hj⟩
  mem_circuit_of_left_adj_outside_inside := by
    intro k z hadj hz
    apply mem_candidateCircuit_of_adj_not_mem b k
      (coloringAdjacent_symm hadj)
    rintro ⟨j, hj⟩
    apply hz
    exact ⟨j, Subtype.ext hj⟩
  mem_circuit_of_right_adj_inside_outside := by
    intro k z hadj hz
    apply mem_candidateCircuit_of_adj_not_mem b k hadj
    rintro ⟨j, hj⟩
    apply hz
    exact ⟨j, Subtype.ext hj⟩
  mem_circuit_of_right_adj_outside_inside := by
    intro k z hadj hz
    apply mem_candidateCircuit_of_adj_not_mem b k
      (coloringAdjacent_symm hadj)
    rintro ⟨j, hj⟩
    apply hz
    exact ⟨j, Subtype.ext hj⟩
  mem_circuit_of_frozen_left := fun k hk => (candidateToSix_not_internalBoundary b k hk).elim
  mem_circuit_of_frozen_right := fun k hk => (candidateToThree_not_internalBoundary b k hk).elim

/-- The second side has no additional revealed sites in this one-iteration
client. -/
def branchRightObservation : Unit → Empty → diamond 3 := fun _ e => e.elim

def branchRightStop : Coloring (squareLatticeModel (diamond 3) 0 1) → Unit :=
  fun _ => ()

lemma branchRightStop_adaptive : AdaptiveObservationRule branchRightObservation branchRightStop := by
  intro c d hcd
  rfl

/-- A nonconstant circuit selection determined solely by the revealed exterior. -/
def nonconstantExteriorSelection :
    ExteriorCircuitSelection (squareLatticeModel (diamond 6) 0 1)
      (squareLatticeModel (diamond 3) 0 1)
      branchObservation branchStop branchRightObservation branchRightStop
      (J := diamond 1) where
  intoLeft := fun h _ => candidateToSix (branchSelector h)
  intoRight := fun h _ => candidateToThree (branchSelector h)
  circuit := fun _ _ => candidateCircuit
  spliceSpec := fun h _ => candidateSpec (branchSelector h)
  left_unexplored := by
    intro h i j hj
    rcases hj with ⟨k, hk⟩
    apply k.2
    have heq := congrArg (fun z : diamond 6 => z.1) hk
    change (branchObservation h k).1 ∈ diamond 3
    rw [hk]
    simpa [candidateToSix, candidateToThree] using (candidateToThree (branchSelector h) j).2
  right_unexplored := by
    intro h i j hj
    rcases hj with ⟨k, hk⟩
    exact k.elim

/-- Additive translation preserves square-lattice adjacency. -/
private lemma branchColoringAdjacent_add {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) (c : ℤ × ℤ) : ColoringAdjacent (z + c) (w + c) := by
  rcases h with h | h | h | h
  · subst w
    exact Or.inl (by apply Prod.ext <;> simp [east, add_comm, add_left_comm, add_assoc])
  · subst z
    exact Or.inr (Or.inl (by
      apply Prod.ext <;> simp [east, add_comm, add_left_comm, add_assoc]))
  · subst w
    exact Or.inr (Or.inr (Or.inl (by
      apply Prod.ext <;> simp [north, add_comm, add_left_comm, add_assoc])))
  · subst z
    exact Or.inr (Or.inr (Or.inr (by
      apply Prod.ext <;> simp [north, add_comm, add_left_comm, add_assoc])))

private lemma branchColoringAdjacent_sub {z w : ℤ × ℤ}
    (h : ColoringAdjacent z w) (c : ℤ × ℤ) : ColoringAdjacent (z - c) (w - c) := by
  have h' := branchColoringAdjacent_add h (-c)
  have hz : z + -c = z - c := by abel
  have hw : w + -c = w - c := by abel
  rwa [hz, hw] at h'

/-- The exterior point at which the two genuine colourings differ. -/
def realizationCentre : ℤ × ℤ := (4, 0)

lemma branchEvenVertex_sub_iff {z : ℤ × ℤ} :
    EvenVertex (z - realizationCentre) ↔ EvenVertex z := by
  have hc : EvenVertex realizationCentre := ⟨2, by norm_num [realizationCentre]⟩
  change Even (realizationCentre.1 + realizationCentre.2) at hc
  constructor
  · intro h
    change Even (z.1 - realizationCentre.1 + (z.2 - realizationCentre.2)) at h
    change Even (z.1 + z.2)
    rw [show z.1 - realizationCentre.1 + (z.2 - realizationCentre.2) =
      (z.1 + z.2) - (realizationCentre.1 + realizationCentre.2) by omega] at h
    simpa only [sub_add_cancel] using h.add hc
  · intro h
    change Even (z.1 - realizationCentre.1 + (z.2 - realizationCentre.2))
    change Even (z.1 + z.2) at h
    rw [show z.1 - realizationCentre.1 + (z.2 - realizationCentre.2) =
      (z.1 + z.2) - (realizationCentre.1 + realizationCentre.2) by omega]
    exact h.sub hc

lemma alternatingColor_sub_realizationCentre (z : ℤ × ℤ) :
    alternatingColor 0 1 (z - realizationCentre) = alternatingColor 0 1 z := by
  by_cases hz : EvenVertex z
  · have hz' := branchEvenVertex_sub_iff.mpr hz
    simp [alternatingColor, hz, hz']
  · have hz' : ¬ EvenVertex (z - realizationCentre) := by
      intro h
      exact hz (branchEvenVertex_sub_iff.mp h)
    simp [alternatingColor, hz, hz']

/-- Plus colouring translated so that its special centre lies at `(4,0)`. -/
noncomputable def translatedPlusColor : ℤ × ℤ → ZMod 3 :=
  fun z => diamondPlusColor (z - realizationCentre)

/-- Minus colouring translated to the same revealed exterior centre. -/
noncomputable def translatedMinusColor : ℤ × ℤ → ZMod 3 :=
  fun z => diamondMinusColor (z - realizationCentre)

lemma translatedPlusColor_proper : IsProperColoring translatedPlusColor :=
  (isProperColoring_iff_adjacent _).mpr fun _ _ h =>
    diamondPlus_ne_of_adjacent (branchColoringAdjacent_sub h realizationCentre)

lemma translatedMinusColor_proper : IsProperColoring translatedMinusColor :=
  (isProperColoring_iff_adjacent _).mpr fun _ _ h =>
    diamondMinus_ne_of_adjacent (branchColoringAdjacent_sub h realizationCentre)

/-- Addition by the even realization centre undoes subtraction coordinatewise. -/
private lemma eq_add_realizationCentre_of_sub_eq {z p : ℤ × ℤ}
    (h : z - realizationCentre = p) : z = realizationCentre + p := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  apply Prod.ext <;> simp [realizationCentre] at hx hy ⊢ <;> omega

/-- None of the modified centre/cross points belongs to the frozen boundary of
`diamond 6`. -/
lemma translated_support_not_internalBoundary (z : diamond 6)
    (hz : z ∈ internalBoundary (diamond 6)) :
    z.1 - realizationCentre ∉ insert (0 : ℤ × ℤ) unitCross := by
  rw [mem_internalBoundary] at hz
  simp only [Finset.mem_insert] at hz ⊢
  intro hm
  rcases hm with hzero | hcross
  · have hzcoord := eq_add_realizationCentre_of_sub_eq hzero
    rw [hzcoord] at hz
    norm_num [realizationCentre, east, north, west, south, mem_diamond] at hz
  · simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hcross
    rcases hcross with hcross | hcross | hcross | hcross
    · have hzcoord := eq_add_realizationCentre_of_sub_eq hcross
      rw [hzcoord] at hz
      norm_num [realizationCentre, east, north, west, south, mem_diamond] at hz
    · have hzcoord := eq_add_realizationCentre_of_sub_eq hcross
      rw [hzcoord] at hz
      norm_num [realizationCentre, east, north, west, south, mem_diamond] at hz
    · have hzcoord := eq_add_realizationCentre_of_sub_eq hcross
      rw [hzcoord] at hz
      norm_num [realizationCentre, east, north, west, south, mem_diamond] at hz
    · have hzcoord := eq_add_realizationCentre_of_sub_eq hcross
      rw [hzcoord] at hz
      norm_num [realizationCentre, east, north, west, south, mem_diamond] at hz

/-- The translated plus colouring on the actual larger finite model. -/
noncomputable def translatedPlusColoring :
    Coloring (squareLatticeModel (diamond 6) 0 1) where
  val z := translatedPlusColor z.1
  property := by
    constructor
    · intro z w hzw
      exact diamondPlus_ne_of_adjacent (branchColoringAdjacent_sub hzw realizationCentre)
    · intro z hz
      change z ∈ internalBoundary (diamond 6) at hz
      change translatedPlusColor z.1 = alternatingColor 0 1 z.1
      by_cases hzero : z.1 - realizationCentre = 0
      · exact (translated_support_not_internalBoundary z hz (by simp [hzero])).elim
      · simp [translatedPlusColor, diamondPlusColor, hzero, diamondOutside,
        alternatingColor_sub_realizationCentre]

/-- The translated minus colouring has the same frozen boundary law. -/
noncomputable def translatedMinusColoring :
    Coloring (squareLatticeModel (diamond 6) 0 1) where
  val z := translatedMinusColor z.1
  property := by
    constructor
    · intro z w hzw
      exact diamondMinus_ne_of_adjacent (branchColoringAdjacent_sub hzw realizationCentre)
    · intro z hz
      change z ∈ internalBoundary (diamond 6) at hz
      change translatedMinusColor z.1 = alternatingColor 0 1 z.1
      by_cases hzero : z.1 - realizationCentre = 0
      · exact (translated_support_not_internalBoundary z hz (by simp [hzero])).elim
      · by_cases hcross : z.1 - realizationCentre ∈ unitCross
        · exact (translated_support_not_internalBoundary z hz (by simp [hzero, hcross])).elim
        · simp [translatedMinusColor, diamondMinusColor, hzero, hcross, diamondOutside,
          alternatingColor_sub_realizationCentre]

/-- The exterior observation really takes opposite values on the two actual
finite proper colourings. -/
theorem branchSelector_translatedPlus : branchSelector (branchStop translatedPlusColoring) = false := by
  norm_num [branchSelector, branchStop, branchObservationAt, branchObservationPoint,
    translatedPlusColoring, translatedPlusColor, realizationCentre, restrict]; decide

theorem branchSelector_translatedMinus : branchSelector (branchStop translatedMinusColoring) = true := by
  norm_num [branchSelector, branchStop, branchObservationAt, branchObservationPoint,
    translatedMinusColoring, translatedMinusColor, realizationCentre, restrict]

/-- In particular the deterministic choice is nonconstant on realized histories. -/
theorem branchSelector_nonconstant_realized :
    branchSelector (branchStop translatedPlusColoring) ≠
      branchSelector (branchStop translatedMinusColoring) := by
  rw [branchSelector_translatedPlus, branchSelector_translatedMinus]
  decide

/-- The two selected circuits have different centre positions on the two
realized histories, not merely different auxiliary Boolean names. -/
theorem selected_centre_plus_and_minus :
    (nonconstantExteriorSelection.intoLeft (branchStop translatedPlusColoring)
      Unit.unit candidateCentre).1 = (0, 0) ∧
    (nonconstantExteriorSelection.intoLeft (branchStop translatedMinusColoring)
      Unit.unit candidateCentre).1 = (1, 0) := by
  constructor <;>
    norm_num [nonconstantExteriorSelection, branchSelector_translatedPlus,
      branchSelector_translatedMinus, candidateToSix, candidateCoordinates, candidateCentre]

private noncomputable instance branchSixColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 6) 0 1)) :=
  squareLatticeColoringNonempty (diamond 6) (by decide : (0 : ZMod 3) ≠ 1)

private noncomputable instance branchThreeColoringNonempty :
    Nonempty (Coloring (squareLatticeModel (diamond 3) 0 1)) :=
  squareLatticeColoringNonempty (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)

/-- The actual nonconstant-branch state law. -/
noncomputable def nonconstantHistoryTransition :=
  adaptiveHistoryTransition nonconstantExteriorSelection

/-- Both original finite laws survive the exterior-selected nonconstant swap. -/
theorem nonconstantHistoryTransition_marginals_client :
    nonconstantHistoryTransition.map (fun q => q.2.2.2.1) =
      squareLatticeUniformLaw (diamond 6) (by decide : (0 : ZMod 3) ≠ 1) ∧
    nonconstantHistoryTransition.map (fun q => q.2.2.2.2) =
      squareLatticeUniformLaw (diamond 3) (by decide : (0 : ZMod 3) ≠ 1) := by
  exact ⟨adaptiveHistoryTransition_fst nonconstantExteriorSelection
      branchStop_adaptive branchRightStop_adaptive,
    adaptiveHistoryTransition_snd nonconstantExteriorSelection branchRightStop_adaptive⟩

/-- The nonconstant transition's deterministic branch and involution are
stable on every input pair. -/
theorem nonconstantHistoryTransition_stability_client
    (p : Coloring (squareLatticeModel (diamond 6) 0 1) ×
      Coloring (squareLatticeModel (diamond 3) 0 1)) :
    branchStop (adaptiveCircuitSwap nonconstantExteriorSelection p).1 = branchStop p.1 ∧
    adaptiveCircuitSwap nonconstantExteriorSelection
      (adaptiveCircuitSwap nonconstantExteriorSelection p) = p := by
  exact ⟨adaptiveCircuitSwap_left_history nonconstantExteriorSelection branchStop_adaptive p,
    adaptiveCircuitSwap_involutive nonconstantExteriorSelection
      branchStop_adaptive branchRightStop_adaptive p⟩

/-- The next statistical estimate must bound exactly this failure event. -/
theorem nonconstantHistoryTransition_disagreement_client :
    nonconstantHistoryTransition.toOuterMeasure
      {q | ¬ StateInteriorAgreement nonconstantExteriorSelection q} =
    nonconstantHistoryTransition.toOuterMeasure {q | StateSuccess q = false} := by
  exact adaptiveHistoryTransition_disagreement_eq_failure nonconstantExteriorSelection

end
end SquareIce.RaySpinka.AdaptiveHistoryNonconstantClient
