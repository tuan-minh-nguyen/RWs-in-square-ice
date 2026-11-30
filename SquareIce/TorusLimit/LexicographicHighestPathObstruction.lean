import SquareIce.TorusLimit.CanonicalBelowPathStability

/-!
# Oriented lexicographic order is not geometric highest-path order

The late canonical path rule minimizes `(progress, side-order)` codes
lexicographically.  The two explicit crossings below show that this is not the
geometric highest-path rule for arbitrary DKKLM paths.  They have the same
start, are self-avoiding positive paths for the flat height, and share an
eight-vertex prefix.  At the split, the upper branch stays at level `39` or
above, while the lower suffix stays strictly below level `39`.  Their right
endpoints have respective heights `40` and `38`.  Nevertheless, the lower
backtracking branch has strictly smaller oriented lexicographic code.

Consequently, whenever both paths are signed self-avoiding crossings, the
canonical code minimum cannot be the displayed geometric upper branch.  The
same statement is proved on the scarred `exposedHeight`, which agrees with the
flat height on every vertex of both paths.  Thus the defect is not a scar-free
flat-path artifact.

This is a finite counterexample to identifying path-code order with geometric
highest/below order, not a counterexample to DKKLM's highest-path assertion
itself or to the partial-circuit estimate.
-/

open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMPolarExplored

open Components InfiniteVolume DKKLMAuxiliary OrderedRectangleCrossings
open AdaptiveStartSideBlocking ExposedStartFibreObstruction

noncomputable section

/-- The geometric upper branch, ending at `(4,40)`. -/
def lexGeometricUpperPath : List Lattice :=
  [(2,46), (3,45), (2,44), (3,43), (2,42), (3,41),
    (2,40), (3,39), (4,40)]

/-- A lower backtracking branch, ending at `(4,38)`, whose path code is
nevertheless lexicographically smaller than that of the upper branch. -/
def lexGeometricLowerPath : List Lattice :=
  [(2,46), (3,45), (2,44), (3,43), (2,42), (3,41),
    (2,40), (3,39), (2,38), (3,37), (4,38)]

/-- A sufficient geometric below-branch certificate: a shared prefix, an
upper remainder on or above a horizontal level, and a lower suffix strictly
below that level. -/
def StrictlyBelowSeparatedBranch (upper lower : List Lattice) (k : ℕ) (y : ℤ) :
    Prop := 0 < k ∧ upper.take k = lower.take k ∧
  (upper.drop (k - 1)).Forall (fun v => y ≤ v.2) ∧
  (lower.drop k).Forall (fun v => v.2 < y)

/-- The displayed branches have an explicit horizontal separation at `y=39`.
The shared vertex `(3,39)` is included in the upper remainder, while the lower
suffix begins with `(2,38)`. -/
theorem strictlyBelowSeparatedBranch_lexPaths :
    StrictlyBelowSeparatedBranch lexGeometricUpperPath lexGeometricLowerPath 8 39 := by
  unfold StrictlyBelowSeparatedBranch
  decide

/-- The lower backtracking path has strictly smaller oriented path code. -/
theorem lexGeometricLowerPath_code_lt_upper :
    PathCodeLT (crossingPathCode 0 0 lexGeometricLowerPath)
      (crossingPathCode 0 0 lexGeometricUpperPath) := by
  simp only [crossingPathCode, crossingVertexCode, lexGeometricLowerPath,
    lexGeometricUpperPath, crossingProgress, crossingOrder,
    List.map_cons, List.map_nil]
  repeat apply List.Lex.cons
  apply List.Lex.rel
  decide

/-- Transport a self-avoiding crossing using height equality only on its
vertices. -/
theorem selfAvoidingPathCrossingAtStartIndex_congr_on_path
    {h g : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ}
    {i : ℕ} {path : List Lattice} (heq : ∀ v ∈ path, h v = g v) :
    SelfAvoidingPathCrossingAtStartIndex h x n d sign i path ↔
      SelfAvoidingPathCrossingAtStartIndex g x n d sign i path := by
  have transfer {h g : Lattice → ℤ} (heq : ∀ v ∈ path, h v = g v)
      (hp : SelfAvoidingPathCrossingAtStartIndex h x n d sign i path) :
      SelfAvoidingPathCrossingAtStartIndex g x n d sign i path := by
    refine ⟨?_, hp.2⟩
    obtain ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩, hi⟩ := hp.1
    exact ⟨z, ⟨w, hhead, hlast, hstart, hend, hsupp,
      highestStart_signedAgreementPath_congr heq hsigned⟩, hi⟩
  exact ⟨transfer heq, transfer (fun v hv => (heq v hv).symm)⟩

lemma lexGeometricUpperPath_flat_signed :
    SignedAgreementPath flatOddHeight 1 lexGeometricUpperPath := by
  norm_num [lexGeometricUpperPath, SignedAgreementPath, AgreementDiagonal,
    flatOddHeight_apply, evenSpin, signPow, DiagonalAdjacent, EvenFace]

lemma lexGeometricLowerPath_flat_signed :
    SignedAgreementPath flatOddHeight 1 lexGeometricLowerPath := by
  norm_num [lexGeometricLowerPath, SignedAgreementPath, AgreementDiagonal,
    flatOddHeight_apply, evenSpin, signPow, DiagonalAdjacent, EvenFace]

/-- The upper branch is a genuine width-two positive crossing at start index
`2`, not just a sequence with ordered coordinates. -/
lemma lexGeometricUpperPath_flat_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 2 0 1 2
      lexGeometricUpperPath := by
  refine ⟨⟨(2,46), ⟨(4,40), ?_, ?_, ?_, ?_, ?_,
      lexGeometricUpperPath_flat_signed⟩, ?_⟩, by decide⟩
  · norm_num [lexGeometricUpperPath]
  · norm_num [lexGeometricUpperPath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [lexGeometricUpperPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]
  · norm_num [crossingOrder]

/-- The lower backtracking branch is a genuine width-two positive crossing at
the same start. -/
lemma lexGeometricLowerPath_flat_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex flatOddHeight 0 2 0 1 2
      lexGeometricLowerPath := by
  refine ⟨⟨(2,46), ⟨(4,38), ?_, ?_, ?_, ?_, ?_,
      lexGeometricLowerPath_flat_signed⟩, ?_⟩, by decide⟩
  · norm_num [lexGeometricLowerPath]
  · norm_num [lexGeometricLowerPath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [lexGeometricLowerPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]
  · norm_num [crossingOrder]

/-- **The precise lex-order obstruction.**  If both branches are signed
self-avoiding crossings, the canonical lexicographic representative is not the
geometric upper branch.  This theorem needs no assumption about which of the
infinitely many remaining paths is minimal. -/
theorem canonicalSelfAvoidingPath_ne_lexGeometricUpper
    {h : Lattice → ℤ}
    (hupper : SelfAvoidingPathCrossingAtStartIndex h 0 2 0 1 2
      lexGeometricUpperPath)
    (hlower : SelfAvoidingPathCrossingAtStartIndex h 0 2 0 1 2
      lexGeometricLowerPath) :
    canonicalSelfAvoidingPathAtStartIndex h 0 2 0 1 2
      (eligibleSelfAvoidingBoxPaths_nonempty hupper) ≠ lexGeometricUpperPath := by
  intro hcanonical
  have hle := canonicalSelfAvoidingPathAtStartIndex_min
    (eligibleSelfAvoidingBoxPaths_nonempty hupper) hlower
  rw [hcanonical] at hle
  exact (not_le_of_gt lexGeometricLowerPath_code_lt_upper) hle

/-- The flat positive height supplies the counterexample directly. -/
theorem flatOdd_canonicalPath_ne_lexGeometricUpper :
    canonicalSelfAvoidingPathAtStartIndex flatOddHeight 0 2 0 1 2
      (eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_flat_selfAvoiding) ≠
      lexGeometricUpperPath :=
  canonicalSelfAvoidingPath_ne_lexGeometricUpper
    lexGeometricUpperPath_flat_selfAvoiding lexGeometricLowerPath_flat_selfAvoiding

/-- None of the branch vertices is the exposed scar. -/
lemma exposedHeight_eq_flatOdd_of_mem_lexPaths {v : Lattice}
    (hv : v ∈ lexGeometricUpperPath ∨ v ∈ lexGeometricLowerPath) :
    exposedHeight v = flatOddHeight v := by
  apply exposedHeight_eq_flatOdd_of_mod_ne
  rcases hv with hv | hv
  · norm_num [lexGeometricUpperPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [vertexMod, exposedStart, rectangleStartVertex] <;> decide
  · norm_num [lexGeometricLowerPath] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [vertexMod, exposedStart, rectangleStartVertex] <;> decide

lemma lexGeometricUpperPath_exposed_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex exposedHeight 0 2 0 1 2
      lexGeometricUpperPath := by
  apply (selfAvoidingPathCrossingAtStartIndex_congr_on_path
    (h := flatOddHeight) (g := exposedHeight) ?_).mp
    lexGeometricUpperPath_flat_selfAvoiding
  intro v hv
  exact (exposedHeight_eq_flatOdd_of_mem_lexPaths (Or.inl hv)).symm

lemma lexGeometricLowerPath_exposed_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex exposedHeight 0 2 0 1 2
      lexGeometricLowerPath := by
  apply (selfAvoidingPathCrossingAtStartIndex_congr_on_path
    (h := flatOddHeight) (g := exposedHeight) ?_).mp
    lexGeometricLowerPath_flat_selfAvoiding
  intro v hv
  exact (exposedHeight_eq_flatOdd_of_mem_lexPaths (Or.inr hv)).symm

/-- The same lex-order failure occurs on the scarred height, so it is not
specific to the flat or scar-free branch. -/
theorem exposed_canonicalPath_ne_lexGeometricUpper :
    canonicalSelfAvoidingPathAtStartIndex exposedHeight 0 2 0 1 2
      (eligibleSelfAvoidingBoxPaths_nonempty lexGeometricUpperPath_exposed_selfAvoiding) ≠
      lexGeometricUpperPath :=
  canonicalSelfAvoidingPath_ne_lexGeometricUpper
    lexGeometricUpperPath_exposed_selfAvoiding lexGeometricLowerPath_exposed_selfAvoiding

end

end SquareIce.TorusLimit.DKKLMPolarExplored
