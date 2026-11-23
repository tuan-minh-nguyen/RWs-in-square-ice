import SquareIce.TorusLimit.WiredAdaptivePivotalFamily
import SquareIce.TorusLimit.RadiusTailStrictCalibration
import SquareIce.TorusLimit.WiredRadiusSignProjectivity

/-!
# A concrete obstruction to full wired pivotal cut-arm covers

On every positive even torus, the flat odd profile has scaled cut-arm counter
exactly one.  On the other hand, the new branch of every `PivotalFibre` has
centre height two: its centre is positive and its graph neighbours have height
one.  Since the flat odd profile takes only values zero and one, it cannot be
that new branch.  If the old branch is below level one, it cannot be the old
branch either.  Hence the flat odd profile is an explicit uncovered witness at
stage zero, and the current all-level `AdaptiveCutArmCover` type is empty.

This is a no-go theorem for the existing event/fibre interface, not a radius
tail estimate or a replacement geometric cover.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance pivotalObstructionPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

namespace PivotalFibre

variable {n : ℕ} [NeZero n] {B : Set (Vertex n)}

/-- The inserted centre of an actual neighbour-one pivotal fibre is exactly
height two, not merely positive. -/
lemma new_site_eq_two (f : PivotalFibre n B) :
    torusHeightAt f.new.1 f.site = 2 := by
  obtain ⟨u, hu⟩ := f.neighbourExists
  have hu1 : torusHeightAt f.new.1 u = 1 := by
    rw [f.insertion.eq_of_ne u hu.ne]
    exact f.neighboursOne u hu
  have hstep := abs_torusHeightAt_adj f.new.1 hu
  rw [hu1] at hstep
  have hpos := f.insertion.new_pos
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hstep with h | h <;> omega

end PivotalFibre

/-- The flat odd profile is never the inserted branch of a pivotal fibre. -/
lemma flatOdd_ne_pivotalFibre_new {m : ℕ} [NeZero (2 * m)]
    {B : Set (Vertex (2 * m))} (f : PivotalFibre (2 * m) B) :
    f.new ≠ flatOddProfile m := by
  intro hnew
  have htwo := f.new_site_eq_two
  rw [hnew] at htwo
  change torusHeightAt (flatOddTorusHeight m) f.site = 2 at htwo
  rw [flatOdd_torusHeightAt] at htwo
  split_ifs at htwo <;> norm_num at htwo

/-- The flat odd profile satisfies the first cut-arm defect event at every
real pair of scales. -/
lemma flatOdd_absoluteCutArmTail_one {m : ℕ} [NeZero (2 * m)]
    (seed : Lattice) (R r : ℝ) :
    AbsoluteCutArmTail seed R r 1 (flatOddProfile m) := by
  change 1 ≤ scaledCutArmCounter (flatOddProfile m).1.1.1 seed R r
  rw [flatOdd_scaledCutArmCounter]

/-- If all old branches are below level one, the flat odd profile belongs to
no fibre and is therefore an explicit uncovered next-level profile. -/
lemma flatOdd_pivotalUncovered_one {m : ℕ} [NeZero (2 * m)]
    {B : Set (Vertex (2 * m))} {ι : Type*} (f : ι → PivotalFibre (2 * m) B)
    (seed : Lattice) (R r : ℝ)
    (hold : ∀ i, ¬ AbsoluteCutArmTail seed R r 1 (f i).old) :
    PivotalUncovered f (AbsoluteCutArmTail seed R r 1) (flatOddProfile m) := by
  refine ⟨flatOdd_absoluteCutArmTail_one seed R r, ?_⟩
  rintro ⟨i, hi⟩
  rcases ((f i).mem_iff (flatOddProfile m)).1 hi with h | h
  · exact hold i (h ▸ flatOdd_absoluteCutArmTail_one seed R r)
  · exact flatOdd_ne_pivotalFibre_new (f i) h.symm

/-- Stage zero of the current all-level cover structure always leaves the
same concrete profile uncovered. -/
lemma flatOdd_pivotalUncovered_adaptiveCover {m : ℕ} [NeZero (2 * m)]
    {B : Set (Vertex (2 * m))} (C : AdaptiveCutArmCover (2 * m) B seed R r) :
    PivotalUncovered (C.fibre 0) (AbsoluteCutArmTail seed R r 1)
      (flatOddProfile m) := by
  apply flatOdd_pivotalUncovered_one
  intro i
  simpa only [zero_add] using C.oldNotNext 0 i

/-- An actual zero-winding, positively wired environment in the flat odd
absolute-profile fibre, with every free component sign chosen false. -/
noncomputable def flatOddEnvironment (m : ℕ) [NeZero (2 * m)] :
    PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m))) :=
  (wiredSignedProfileEquiv (2 * m) (∅ : Set (Vertex (2 * m)))).symm
    ⟨flatOddBoundaryProfileEmpty m, fun _ => false⟩

/-- The chosen actual environment indeed has the flat odd absolute profile. -/
lemma flatOddEnvironment_absoluteHeight (m : ℕ) [NeZero (2 * m)] :
    positiveBoundaryAbsoluteHeight (flatOddEnvironment m) = flatOddProfile m := by
  have h := wiredSignedProfileEquiv_abs (n := 2 * m)
    (B := (∅ : Set (Vertex (2 * m)))) (flatOddEnvironment m)
  unfold flatOddEnvironment at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The positive-boundary zero-winding sector with empty boundary is nonempty
on every positive even torus. -/
lemma nonempty_flatOddEnvironmentSector (m : ℕ) [NeZero (2 * m)] :
    Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m)))) :=
  ⟨flatOddEnvironment m⟩

/-- The uncovered next-level event has strictly positive unnormalized count in
the actual empty-boundary wired zero-winding sector. -/
lemma finiteEventCount_flatOdd_pivotalUncovered_pos {m : ℕ} [NeZero (2 * m)]
    {ι : Type*} [Fintype ι]
    (f : ι → PivotalFibre (2 * m) (∅ : Set (Vertex (2 * m))))
    (seed : Lattice) (R r : ℝ)
    (hold : ∀ i, ¬ AbsoluteCutArmTail seed R r 1 (f i).old) :
    0 < finiteEventCount (fun ω : PositiveBoundaryZeroWindingEnvironment
      (2 * m) (∅ : Set (Vertex (2 * m))) =>
      PivotalUncovered f (AbsoluteCutArmTail seed R r 1)
        (positiveBoundaryAbsoluteHeight ω)) := by
  unfold finiteEventCount
  apply Finset.sum_pos'
  · intro ω _hω
    split_ifs <;> norm_num
  · refine ⟨flatOddEnvironment m, Finset.mem_univ _, ?_⟩
    have hu : PivotalUncovered f (AbsoluteCutArmTail seed R r 1)
        (positiveBoundaryAbsoluteHeight (flatOddEnvironment m)) := by
      rw [flatOddEnvironment_absoluteHeight]
      exact flatOdd_pivotalUncovered_one f seed R r hold
    simp [hu]

local instance emptyBoundaryFlatOddNonempty (m : ℕ) [NeZero (2 * m)] :
    Nonempty (PositiveBoundaryZeroWindingEnvironment (2 * m)
      (∅ : Set (Vertex (2 * m)))) := nonempty_flatOddEnvironmentSector m

/-- Consequently, with empty boundary the literal normalized probability of
the stage-zero uncovered event is strictly positive.  No full-cover assumption
is used in this statement. -/
theorem integral_flatOdd_pivotalUncovered_pos {m : ℕ} [NeZero (2 * m)]
    {ι : Type*} [Fintype ι]
    (f : ι → PivotalFibre (2 * m) (∅ : Set (Vertex (2 * m))))
    (seed : Lattice) (R r : ℝ)
    (hold : ∀ i, ¬ AbsoluteCutArmTail seed R r 1 (f i).old) :
    0 < ∫ ω, (if PivotalUncovered f (AbsoluteCutArmTail seed R r 1)
        (positiveBoundaryAbsoluteHeight ω) then (1 : ℝ) else 0)
      ∂positiveBoundaryZeroWindingMeasure (2 * m)
        (∅ : Set (Vertex (2 * m))) := by
  rw [integral_wired_indicator_eq_count_div_card]
  apply div_pos
  · exact finiteEventCount_flatOdd_pivotalUncovered_pos f seed R r hold
  · exact_mod_cast (Fintype.card_pos : 0 < Fintype.card
      (PositiveBoundaryZeroWindingEnvironment (2 * m)
        (∅ : Set (Vertex (2 * m)))))

/-- **No full all-level cover exists for the present cut-arm event and
neighbour-one insertion fibres**, on any positive even torus and at any real
scales.  In particular, the structural coverage field cannot be discharged by
an exploration without changing the event or fibre interface. -/
theorem adaptiveCutArmCover_isEmpty {m : ℕ} [NeZero (2 * m)]
    (B : Set (Vertex (2 * m))) (seed : Lattice) (R r : ℝ) :
    IsEmpty (AdaptiveCutArmCover (2 * m) B seed R r) := by
  refine ⟨fun C => ?_⟩
  have hu := flatOdd_pivotalUncovered_adaptiveCover C
  exact hu.2 (C.covers 0 (flatOddProfile m) hu.1)

end
end SquareIce.TorusLimit
