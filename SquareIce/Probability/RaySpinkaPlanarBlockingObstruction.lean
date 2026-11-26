import SquareIce.Probability.RaySpinkaPlanarDualityM2
import SquareIce.Probability.RaySpinkaSymmetricQuadRSWClient

/-!
# A parity obstruction to the level-(1,0) planar `hdual`

DCHLRR, arXiv:1911.00092v2, page 8, Lemma 2.4(i), gives the crossing
alternative for `h > m` versus ordinary `h ≤ m`.  Figure 2 and the symmetric
RSW application use `m = 1`, hence levels `h ≥ 2` and `h ≤ 1`.  The integrated
quad API instead asks for `horizontalGe 1 = (verticalLe 0)ᶜ`, which is the
`m = 0` version.

That level-zero statement is not true on arbitrary genuine source quads.  We
use the thirteen-vertex, three-vertices-per-side simple diagonal diamond from
`RaySpinkaPlanarDualityM2`, not a degenerate abstract quad.  The checkerboard
height is zero on every even vertex and one on every odd vertex.  It belongs to
the actual boundary-frozen `height01HomModel`, with its existing finite uniform
law.  Diagonal edges preserve parity and ordinary edges reverse it.  Therefore
there is no diagonal `0 < h` crossing from `[ab]` to `[cd]`, and no ordinary
`h ≤ 0` crossing from `[bc]` to `[da]`.

This is an obstruction to the exact level-(1,0) premise, not a counterexample
to the source's level-(2,1) symmetric RSW argument.  The corrected geometric
obligation for that application is the level-(2,1) equality, whose global
planar proof is not claimed here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.PlanarDuality.BlockingObstruction

open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SymmetricQuad
open SquareIce.RaySpinka.PlanarDuality

/-- A crossing with a strict lower threshold cannot start on an arc where all
heights satisfy the reverse inequality. -/
theorem not_crossingIn_gt_of_source_le {V : Type*}
    (D A B : Set V) (r : V → V → Prop) (h : V → ℤ) (m : ℤ)
    (hA : ∀ z ∈ A, h z ≤ m) :
    ¬ CrossingIn D A B r h {t : ℤ | m < t} := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  have hz := hmem (γ.head hne) (List.head_mem hne)
  exact (not_lt_of_ge (hA (γ.head hne) hhead)) hz.2

/-- If the low-level relation has no edges at all, then no low-level path can
join two disjoint arcs. -/
theorem not_crossingIn_le_of_isolated {V : Type*}
    {D A B : Set V} {r : V → V → Prop} (h : V → ℤ) (m : ℤ)
    (hAB : Disjoint A B)
    (hisolated : ∀ u v, h u ≤ m → h v ≤ m → ¬ r u v) :
    ¬ CrossingIn D A B r h {t : ℤ | t ≤ m} := by
  rintro ⟨γ, hne, hhead, hlast, hmem, hchain⟩
  cases γ with
  | nil => exact hne rfl
  | cons u tail =>
      cases tail with
      | nil =>
          have huA : u ∈ A := by simpa using hhead
          have huB : u ∈ B := by simpa using hlast
          exact Set.disjoint_left.mp hAB huA huB
      | cons v tail =>
          have hu := (hmem u (by simp)).2
          have hv := (hmem v (by simp)).2
          exact hisolated u v hu hv (List.isChain_cons_cons.mp hchain).1

/-- The existing thirteen-vertex diagonal-diamond vertex type. -/
abbrev CheckerVertex := {v // v ∈ diamondDomain}

/-- Put a diamond point into its finite subtype. -/
def cv (v : Vertex) (h : v ∈ diamondDomain := by decide) : CheckerVertex := ⟨v, h⟩

/-- The source's ordinary nearest-neighbour relation on the diamond. -/
def CheckerOrdinary (v w : CheckerVertex) : Prop := OrdinaryAdjacent v.1 w.1

/-- The source's diagonal (`×`) relation on the diamond. -/
def CheckerCross (v w : CheckerVertex) : Prop := CrossAdjacent v.1 w.1

instance checkerOrdinaryDecidable (v w : CheckerVertex) :
    Decidable (CheckerOrdinary v w) := by
  unfold CheckerOrdinary
  infer_instance

instance checkerCrossDecidable (v w : CheckerVertex) :
    Decidable (CheckerCross v w) := by
  unfold CheckerCross
  infer_instance

/-- The actual finite Ray--Spinka uniform-Hom model with the alternating 0/1
internal-boundary condition. -/
noncomputable abbrev checkerModel : FiniteHomModel CheckerVertex :=
  SymmetricQuad.Client.height01HomModel diamondDomain

/-- The checkerboard height, exactly `height01`: zero on even vertices and one
on odd vertices. -/
noncomputable def checkerHeight (v : Vertex) : ℤ := FiniteHeight.height01 v

/-- The displayed checkerboard configuration in the actual uniform Hom space. -/
noncomputable def checkerHom : Hom checkerModel where
  val v := checkerHeight v.1
  property := by
    constructor
    · intro v w hvw
      exact (SquareIce.isHeight_iff_adjacent FiniteHeight.height01).mp
        FiniteHeight.height01_isHeight v.1 w.1 hvw
    · intro v hv
      rfl

/-- The alternating nonzero-vertex source point is outside the diamond. -/
theorem outsideFive_not_mem_diamond : (5, 0) ∉ diamondDomain := by decide

/-- Finiteness of the actual Hom space; this is the existing source-law proof,
not a bounded substitute for it. -/
noncomputable instance checkerHomFinite : Finite (Hom checkerModel) :=
  SymmetricQuad.Client.height01HomFinite diamondDomain (5, 0) outsideFive_not_mem_diamond

instance checkerHomNonempty : Nonempty (Hom checkerModel) := ⟨checkerHom⟩

/-- On this diamond the graph-theoretic internal boundary frozen by the actual
uniform law is exactly the old eight-vertex diagonal circuit. -/
theorem checker_frozen_iff_boundaryList (v : CheckerVertex) :
    v ∈ checkerModel.frozen ↔ v.1 ∈ boundaryList := by
  change v ∈ internalBoundary diamondDomain ↔ v.1 ∈ boundaryList
  simp only [mem_internalBoundary]
  fin_cases v <;> decide

/-- The four marked points and all side-interior points are on the old genuine
simple diagonal circuit.  Each side arc has three vertices. -/
def checkerQuad : Quad CheckerVertex where
  D := Set.univ
  ab := {cv (0, 0), cv (1, 1), cv (2, 2)}
  cd := {cv (4, 0), cv (3, -1), cv (2, -2)}
  bc := {cv (2, 2), cv (3, 1), cv (4, 0)}
  da := {cv (2, -2), cv (1, -1), cv (0, 0)}
  horizontalRel := CheckerCross
  verticalRel := CheckerOrdinary

lemma evenFace_of_mem_checker_ab (v : CheckerVertex) (hv : v ∈ checkerQuad.ab) :
    SquareIce.EvenFace v.1 := by
  fin_cases v <;> simp_all [checkerQuad, cv, SquareIce.EvenFace] ; norm_num

lemma evenFace_of_mem_checker_cd (v : CheckerVertex) (hv : v ∈ checkerQuad.cd) :
    SquareIce.EvenFace v.1 := by
  fin_cases v <;> simp_all [checkerQuad, cv, SquareIce.EvenFace] ; norm_num

lemma evenFace_of_mem_checker_bc (v : CheckerVertex) (hv : v ∈ checkerQuad.bc) :
    SquareIce.EvenFace v.1 := by
  fin_cases v <;> simp_all [checkerQuad, cv, SquareIce.EvenFace] <;> norm_num

lemma evenFace_of_mem_checker_da (v : CheckerVertex) (hv : v ∈ checkerQuad.da) :
    SquareIce.EvenFace v.1 := by
  fin_cases v <;> simp_all [checkerQuad, cv, SquareIce.EvenFace]

lemma checkerHeight_eq_zero_of_even {v : Vertex} (hv : SquareIce.EvenFace v) :
    checkerHeight v = 0 := by
  change Even (v.1 + v.2) at hv
  simp [checkerHeight, FiniteHeight.height01, EvenVertex, hv]

lemma checkerHeight_eq_one_of_not_even {v : Vertex} (hv : ¬ SquareIce.EvenFace v) :
    checkerHeight v = 1 := by
  change ¬ Even (v.1 + v.2) at hv
  simp [checkerHeight, FiniteHeight.height01, EvenVertex, hv]

lemma checkerHeight_le_zero_iff_even (v : Vertex) :
    checkerHeight v ≤ 0 ↔ SquareIce.EvenFace v := by
  by_cases hv : SquareIce.EvenFace v
  · simp [checkerHeight_eq_zero_of_even hv, hv]
  · simp [checkerHeight_eq_one_of_not_even hv, hv]

/-- The source boundary inequalities at `k = 0` hold on all four arcs. -/
theorem checker_boundarySeparated_zero :
    BoundarySeparated checkerQuad checkerHom.1 0 := by
  constructor
  · intro v hv
    rcases hv with hv | hv
    · change 0 ≤ checkerHeight v.1
      rw [checkerHeight_eq_zero_of_even (evenFace_of_mem_checker_ab v hv)]
    · change 0 ≤ checkerHeight v.1
      rw [checkerHeight_eq_zero_of_even (evenFace_of_mem_checker_cd v hv)]
  · intro v hv
    rcases hv with hv | hv
    · change checkerHeight v.1 ≤ 0
      rw [checkerHeight_eq_zero_of_even (evenFace_of_mem_checker_bc v hv)]
    · change checkerHeight v.1 ≤ 0
      rw [checkerHeight_eq_zero_of_even (evenFace_of_mem_checker_da v hv)]

/-- No diagonal strictly positive crossing starts on the all-zero `[ab]` arc. -/
theorem checker_not_diagonal_gt_zero_crossing :
    ¬ CrossingIn checkerQuad.D checkerQuad.ab checkerQuad.cd CheckerCross
      checkerHom.1 {t : ℤ | 0 < t} := by
  apply not_crossingIn_gt_of_source_le
  intro v hv
  exact (checkerHeight_eq_zero_of_even (evenFace_of_mem_checker_ab v hv)).le

/-- The two dual arcs are disjoint. -/
theorem checkerDualArcs_disjoint : Disjoint checkerQuad.bc checkerQuad.da := by
  rw [Set.disjoint_left]
  intro v hvbc hvda
  fin_cases v <;> simp_all [checkerQuad, cv]

/-- Ordinary steps reverse checkerboard parity. -/
theorem not_even_of_checkerOrdinary_even {v w : CheckerVertex}
    (hvw : CheckerOrdinary v w) (hv : SquareIce.EvenFace v.1) :
    ¬ SquareIce.EvenFace w.1 := by
  have hadj : SquareIce.Adjacent v.1 w.1 :=
    (SquareIce.coloringAdjacent_iff_adjacent v.1 w.1).mp hvw
  exact SquareIce.not_evenFace_of_oddFace
    (SquareIce.oddFace_of_even_adjacent hadj hv)

/-- The zero class has no ordinary edges in the checkerboard configuration. -/
theorem checkerOrdinary_isolated_at_zero (u v : CheckerVertex)
    (hu : checkerHom.1 u ≤ 0) (hv : checkerHom.1 v ≤ 0) :
    ¬ CheckerOrdinary u v := by
  intro huv
  have hue : SquareIce.EvenFace u.1 := (checkerHeight_le_zero_iff_even u.1).mp hu
  have hve : SquareIce.EvenFace v.1 := (checkerHeight_le_zero_iff_even v.1).mp hv
  exact not_even_of_checkerOrdinary_even huv hue hve

/-- There is no ordinary nonpositive crossing between the dual arcs. -/
theorem checker_not_ordinary_le_zero_crossing :
    ¬ CrossingIn checkerQuad.D checkerQuad.bc checkerQuad.da CheckerOrdinary
      checkerHom.1 {t : ℤ | t ≤ 0} :=
  not_crossingIn_le_of_isolated checkerHom.1 0 checkerDualArcs_disjoint
    checkerOrdinary_isolated_at_zero

theorem checker_not_horizontalGe_one :
    checkerHom ∉ horizontalGe (M := checkerModel) checkerQuad 1 := by
  intro hh
  exact checker_not_diagonal_gt_zero_crossing
    ((horizontalGe_one_mem_iff checkerQuad checkerHom).mp hh)

theorem checker_not_verticalLe_zero :
    checkerHom ∉ verticalLe (M := checkerModel) checkerQuad 0 := by
  exact checker_not_ordinary_le_zero_crossing

/-- **Obstruction to the integrated `hdual`.**  On a genuine nondegenerate
simple diagonal source quad, at the actual finite uniform-Hom configuration,
`horizontalGe 1 = (verticalLe 0)ᶜ` is false. -/
theorem checker_hdual_ne :
    horizontalGe (M := checkerModel) checkerQuad 1 ≠
      (verticalLe (M := checkerModel) checkerQuad 0)ᶜ := by
  intro heq
  have hcomp : checkerHom ∈ (verticalLe (M := checkerModel) checkerQuad 0)ᶜ := by
    simp only [Set.mem_compl_iff]
    exact checker_not_verticalLe_zero
  rw [← heq] at hcomp
  exact checker_not_horizontalGe_one hcomp

/-- All source certificates in one statement: the same old simple diagonal
circuit, an admissible actual Hom law, zero-separated boundary values, and the
failure of the exact level-(1,0) planar equality. -/
theorem source_quad_levelZero_obstruction :
    diamondCircuitPolygon.IsSimple ∧
      Finite (Hom checkerModel) ∧ Nonempty (Hom checkerModel) ∧
      BoundarySeparated checkerQuad checkerHom.1 0 ∧
      horizontalGe (M := checkerModel) checkerQuad 1 ≠
        (verticalLe (M := checkerModel) checkerQuad 0)ᶜ :=
  ⟨diamondCircuitPolygon_isSimple, checkerHomFinite, checkerHomNonempty,
    checker_boundarySeparated_zero, checker_hdual_ne⟩

/-- Every checkerboard value is at most one. -/
theorem checkerHeight_le_one (v : Vertex) : checkerHeight v ≤ 1 := by
  by_cases hv : SquareIce.EvenFace v
  · rw [checkerHeight_eq_zero_of_even hv]
    norm_num
  · rw [checkerHeight_eq_one_of_not_even hv]

/-- At the source's level `m = 1`, the same zero `[ab]` arc also rules out a
horizontal `h ≥ 2` crossing. -/
theorem checker_not_diagonal_gt_one_crossing :
    ¬ CrossingIn checkerQuad.D checkerQuad.ab checkerQuad.cd CheckerCross
      checkerHom.1 {t : ℤ | 1 < t} := by
  apply not_crossingIn_gt_of_source_le
  intro v hv
  exact (checkerHeight_le_one v.1)

theorem checker_not_horizontalGe_two :
    checkerHom ∉ horizontalGe (M := checkerModel) checkerQuad 2 := by
  intro hh
  change CrossingIn checkerQuad.D checkerQuad.ab checkerQuad.cd CheckerCross
    checkerHom.1 {t : ℤ | 2 ≤ t} at hh
  have hc : CrossingIn checkerQuad.D checkerQuad.ab checkerQuad.cd CheckerCross
      checkerHom.1 {t : ℤ | 1 < t} := by
    exact (crossingIn_congr (fun t : ℤ => by simp only [Set.mem_ofPred_eq]; omega)).mpr hh
  exact checker_not_diagonal_gt_one_crossing hc

/-- The explicit five-vertex central ordinary path has all heights at most
one, so the corrected dual event is inhabited in the same configuration. -/
theorem checker_verticalLe_one :
    checkerHom ∈ verticalLe (M := checkerModel) checkerQuad 1 := by
  let γ : List CheckerVertex :=
    [cv (2, 2), cv (2, 1), cv (2, 0), cv (2, -1), cv (2, -2)]
  change Crossing checkerQuad.D checkerQuad.bc checkerQuad.da CheckerOrdinary
    (fun z => checkerHom.1 z ≤ 1)
  refine ⟨γ, by simp [γ], ?_, ?_, ?_, ?_⟩
  · simp [γ, checkerQuad, cv]
  · simp [γ, checkerQuad, cv]
  · intro z hz
    exact ⟨Set.mem_univ _, checkerHeight_le_one z.1⟩
  · norm_num [γ, List.isChain_cons_cons, CheckerOrdinary,
      OrdinaryAdjacent, SquareIce.ColoringAdjacent, SquareIce.east,
      SquareIce.north, cv]

end SquareIce.RaySpinka.PlanarDuality.BlockingObstruction
