import SquareIce.TorusLimit.BacktrackingLowerWitnessHighest
import SquareIce.TorusLimit.SourceJordanArm

set_option warningAsError true

/-!
# An interlaced backtracking detour outside the old separation theorem

Two positive flat-odd crossings form a simple signed circuit.  Their vertical
ranges interlace: no level satisfies `UpperContactDetour.SeparatedBelow`, but a
lower witness bounds the whole upper path from below.  The relaxed rank theorem
therefore applies to an actual backtracking contact detour which the old
sufficient hypotheses do not cover.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient

open Components InfiniteVolume OrderedRectangleCrossings

noncomputable section

/-- The outer arc starts above the other arc at their common left endpoint. -/
def interlacedUpper : List Lattice :=
  [(0,0), (1,1), (0,2), (1,3), (2,4), (3,5), (4,4), (5,3), (6,2), (5,1), (6,0)]

/-- The other arc has an interior vertex at height one. -/
def interlacedLower : List Lattice :=
  [(0,0), (1,-1), (2,0), (3,1), (4,0), (5,-1), (6,0)]

/-- Concatenating the second arc backwards closes the Jordan loop. -/
def interlacedLoop : List Lattice :=
  interlacedUpper ++ interlacedLower.reverse.tail

lemma signedAgreementPath_flatOdd_of_chain {path : List Lattice}
    (hchain : path.IsChain DiagonalAdjacent)
    (heven : ∀ v ∈ path, EvenFace v) :
    SignedAgreementPath flatOddHeight 1 path := by
  have hspin (v : Lattice) (hv : EvenFace v) : evenSpin flatOddHeight v = 1 := by
    rw [evenSpin, flatOddHeight_apply, if_pos hv]
    norm_num [signPow]
  refine ⟨List.forall_iff_forall_mem.mpr fun v hv => ⟨heven v hv, hspin v (heven v hv)⟩,
    hchain.imp_of_mem_imp ?_⟩
  intro u v hu hv huv
  exact ⟨huv, heven u hu, (hspin u (heven u hu)).trans (hspin v (heven v hv)).symm⟩

lemma interlacedUpper_even : ∀ v ∈ interlacedUpper, EvenFace v := by
  intro v hv
  norm_num [interlacedUpper] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [EvenFace, Int.even_iff]

lemma interlacedLower_even : ∀ v ∈ interlacedLower, EvenFace v := by
  intro v hv
  norm_num [interlacedLower] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma interlacedUpper_chain : interlacedUpper.IsChain DiagonalAdjacent := by
  norm_num [interlacedUpper, List.isChain_cons_cons, DiagonalAdjacent]

lemma interlacedLower_chain : interlacedLower.IsChain DiagonalAdjacent := by
  norm_num [interlacedLower, List.isChain_cons_cons, DiagonalAdjacent]

lemma interlacedLoop_even : ∀ v ∈ interlacedLoop, EvenFace v := by
  intro v hv
  norm_num [interlacedLoop, interlacedUpper, interlacedLower] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num [EvenFace, Int.even_iff]

lemma interlacedLoop_chain : interlacedLoop.IsChain DiagonalAdjacent := by
  norm_num [interlacedLoop, interlacedUpper, interlacedLower,
    List.isChain_cons_cons, DiagonalAdjacent]

/-- The loop is an actual signed agreement circuit on the flat-odd height. -/
theorem interlacedLoop_signedAgreementCircuit :
    SignedAgreementCircuit flatOddHeight 1 interlacedLoop := by
  refine ⟨signedAgreementPath_flatOdd_of_chain interlacedLoop_chain interlacedLoop_even,
    ?_, ?_, ?_⟩
  · decide
  · decide
  · norm_num [interlacedLoop, interlacedUpper, interlacedLower]

/-- Its embedded polygon is a genuine simple Jordan polygon. -/
theorem interlacedLoop_isSimple :
    (agreementCircuitPolygon interlacedLoop_signedAgreementCircuit).IsSimple :=
  agreementCircuitPolygon_isSimple _

/-- The same circuit with a numerical cyclic index, for exact area evaluation. -/
def interlacedPolygon : Pick.LatticePolygon where
  n := 16
  pos := by norm_num
  vert := fun i : ZMod 16 => interlacedLoop.dropLast.get
    ⟨i.val, by simpa [interlacedLoop, interlacedUpper, interlacedLower] using i.val_lt⟩

lemma interlacedPolygon_eq_circuit :
    interlacedPolygon =
      agreementCircuitPolygon interlacedLoop_signedAgreementCircuit := by
  have hlen : interlacedLoop.dropLast.length = 16 := by
    norm_num [interlacedLoop, interlacedUpper, interlacedLower]
  unfold interlacedPolygon agreementCircuitPolygon closedListPolygon
  cases hlen
  rfl

lemma sum_zmod_eq_sum_fin (n : ℕ) [NeZero n] (f : ZMod n → ℤ) :
    (∑ j, f j) = ∑ i : Fin n, f (ZMod.finEquiv n i) :=
  (Equiv.sum_comp (ZMod.finEquiv n).toEquiv f).symm

/-- The integer cross-sum is computed, not approximated. -/
lemma interlacedPolygon_twice_shoelace_integer :
    (∑ i, ((interlacedPolygon.vert i).1 * (interlacedPolygon.vert (i + 1)).2 -
      (interlacedPolygon.vert i).2 * (interlacedPolygon.vert (i + 1)).1) : ℤ) = -40 := by
  rw [sum_zmod_eq_sum_fin]
  unfold interlacedPolygon
  dsimp only
  decide

/-- The oriented loop has signed area minus twenty. -/
theorem interlacedLoop_shoelace :
    (agreementCircuitPolygon interlacedLoop_signedAgreementCircuit).shoelace = -20 := by
  rw [← interlacedPolygon_eq_circuit]
  have h := Pick.two_shoelace_int interlacedPolygon
  rw [interlacedPolygon_twice_shoelace_integer] at h
  norm_num at h ⊢
  linarith

lemma interlaced_crossing_of_support {path : List Lattice}
    (hhead : path.head? = some 0) (hlast : path.getLast? = some (6,0))
    (hsupp : ∀ v ∈ path, integerToPlane v ∈ crossingRectangle (-6,0) 6 0)
    (hchain : path.IsChain DiagonalAdjacent)
    (heven : ∀ v ∈ path, EvenFace v) (hnodup : path.Nodup) :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight (-6,0) 6 0 1 144 path := by
  refine ⟨⟨0, ⟨(6,0), hhead, hlast, ?_, ?_, hsupp,
    signedAgreementPath_flatOdd_of_chain hchain heven⟩, ?_⟩, hnodup⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · decide

lemma interlacedUpper_support : ∀ v ∈ interlacedUpper,
    integerToPlane v ∈ crossingRectangle (-6,0) 6 0 := by
  intro v hv
  norm_num [interlacedUpper] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

lemma interlacedLower_support : ∀ v ∈ interlacedLower,
    integerToPlane v ∈ crossingRectangle (-6,0) 6 0 := by
  intro v hv
  norm_num [interlacedLower] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]

/-- The outer arc is an actual fixed-start self-avoiding crossing. -/
theorem interlacedUpper_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight (-6,0) 6 0 1 144
      interlacedUpper := by
  apply interlaced_crossing_of_support (by decide) (by decide)
    interlacedUpper_support interlacedUpper_chain interlacedUpper_even
  decide

/-- The second arc is an actual crossing at the same start index. -/
theorem interlacedLower_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight (-6,0) 6 0 1 144
      interlacedLower := by
  apply interlaced_crossing_of_support (by decide) (by decide)
    interlacedLower_support interlacedLower_chain interlacedLower_even
  decide

/-- The two arcs share exactly their endpoints and are both full contact arcs. -/
def interlacedDetour : UpperContactDetour interlacedUpper interlacedLower where
  commonPrefix := []
  left := (0,0)
  right := (6,0)
  upperPrefix := [(1,1), (0,2), (1,3), (2,4), (3,5), (4,4), (5,3), (6,2), (5,1)]
  lowerPrefix := [(1,-1), (2,0), (3,1), (4,0), (5,-1)]
  upperSuffix := []
  lowerSuffix := []
  upper_eq := rfl
  lower_eq := rfl
  fresh := by simp

@[simp] theorem interlacedDetour_replacement :
    interlacedDetour.replacement = interlacedUpper := rfl

/-- No horizontal level satisfies the old separation certificate: the upper
arc contains height zero and the lower arc contains height one. -/
theorem not_separatedBelow_interlacedDetour :
    ¬ ∃ y : ℤ, interlacedDetour.SeparatedBelow y := by
  rintro ⟨y, hs⟩
  have hup : y ≤ (0 : Lattice).2 :=
    List.forall_iff_forall_mem.mp hs.1 0 (by
      norm_num [interlacedDetour]
      exact Or.inl rfl)
  have hdown : ((3,1) : Lattice).2 ≤ y :=
    List.forall_iff_forall_mem.mp hs.2.1 (3,1) (by norm_num [interlacedDetour])
  norm_num at hup hdown
  omega

/-- The weaker certificate holds at zero. -/
theorem hasLowerWitness_interlacedDetour :
    interlacedDetour.HasLowerWitness 0 := by
  constructor
  · decide
  · exact ⟨(1,-1), by decide, by norm_num⟩

/-- The strict rank decrease now applies, although the old separation
hypotheses are impossible. -/
theorem verticalAreaRank_interlacedUpper_lt_lower :
    verticalAreaRank (-6,0) 6 interlacedUpper <
      verticalAreaRank (-6,0) 6 interlacedLower := by
  simpa only [interlacedDetour_replacement] using
    interlacedDetour.verticalAreaRank_replacement_lt_of_lowerWitness
      interlacedUpper_selfAvoiding interlacedLower_selfAvoiding
      hasLowerWitness_interlacedDetour

/-- The explicit interlaced detour is a member of the enlarged improvement
class consumed by the global terminal-crossing theorem. -/
theorem interlaced_lowerWitnessUpperDetour :
    LowerWitnessUpperDetour flatOddHeight (-6,0) 6 0 1 144
      interlacedLower interlacedUpper := by
  exact ⟨interlacedUpper, interlacedDetour, 0, rfl,
    hasLowerWitness_interlacedDetour, interlacedUpper_selfAvoiding⟩

/-- The actual catalogue at this fixed start is nonempty. -/
lemma interlaced_eligible_nonempty :
    (eligibleSelfAvoidingBoxPaths flatOddHeight (-6,0) 6 0 1 144).Nonempty :=
  eligibleSelfAvoidingBoxPaths_nonempty interlacedUpper_selfAvoiding

/-- Direct native consumption by the global terminal-crossing endpoint. -/
theorem not_lowerWitnessUpperDetour_interlaced_verticalHighest
    {raised : List Lattice}
    (hr : LowerWitnessUpperDetour flatOddHeight (-6,0) 6 0 1 144
      (verticalHighestCrossing flatOddHeight (-6,0) 6 0 1 144
        interlaced_eligible_nonempty) raised) : False :=
  not_lowerWitnessUpperDetour_verticalHighestCrossing
    flatOddHeight (-6,0) 6 0 1 144 interlaced_eligible_nonempty hr

end

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope.LowerWitnessClient
