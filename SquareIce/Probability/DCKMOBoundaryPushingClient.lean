import SquareIce.Probability.DCKMOBoundaryPushing

set_option warningAsError true

/-!
# A frozen one-face client for exact boundary pushing

The exact boundary `ξ = 2` on an isolated even face has DCKMO-compatible
parity.  Its admissibility is proved directly from a singleton configuration
space, both singleton crossing probabilities are computed, and the least
signed extension is evaluated.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing.Client

open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- One isolated even square-lattice face. -/
def evenPoint : Set Lattice := {(0, 0)}

/-- Its unique inhabitant as an element of the domain subtype. -/
def even : evenPoint := ⟨(0, 0), rfl⟩

noncomputable instance evenPointFintype : Fintype evenPoint := by
  classical
  unfold evenPoint
  infer_instance

lemma all_eq_even (v : evenPoint) : v = even := by
  apply Subtype.ext
  simpa [evenPoint, even] using v.2

private lemma no_even_adjacent {u v : evenPoint} : ¬ ColoringAdjacent u.1 v.1 := by
  intro huv
  have heq : u = v := (all_eq_even u).trans (all_eq_even v).symm
  subst v
  exact (SimpleGraph.Adj.ne (G := RaySpinkaGeneralHeight.latticeGraph) huv) rfl

/-- A constant source height of the correct parity on the isolated even face. -/
def evenHeight (z : ℤ) (hz : Even z) : PlanarHeight evenPoint where
  val := fun _ => z
  property := by
    constructor
    · intro u v huv
      exact False.elim (no_even_adjacent huv)
    · intro _ _
      exact hz

/-- Exact nonnegative boundary `ξ = 2` on the isolated even face. -/
def exactTwo : NonnegativeExactBoundary evenPoint where
  B := Set.univ
  ξ _ := 2
  nonneg _ _ := by norm_num

/-- The unique frozen configuration, with the source-compatible even height. -/
def frozenTwo : SignedHom exactTwo.data :=
  ⟨evenHeight 2 (by decide), (exactTwo.signedCondition_data_iff _).mpr (fun _ _ => rfl)⟩

/-- Exact freezing makes the configuration space a singleton. -/
instance frozenTwo_subsingleton : Subsingleton (SignedHom exactTwo.data) where
  allEq h g := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    have hv := (exactTwo.signedCondition_data_iff h.1).mp h.2 v (Set.mem_univ _)
    have gv := (exactTwo.signedCondition_data_iff g.1).mp g.2 v (Set.mem_univ _)
    dsimp only [exactTwo] at hv gv
    omega

/-- Genuine finite nonempty admissibility, with no interval-geometry premise. -/
local instance exactTwoAdmissible : Admissible exactTwo.data where
  finite := Finite.of_injective (fun _ : SignedHom exactTwo.data => ())
    (fun _ _ _ => Subsingleton.elim _ _)
  nonempty := ⟨frozenTwo⟩

/-- The trivial relation on the singleton domain; singleton paths are genuine. -/
def pointRelation : evenPoint → evenPoint → Prop := fun _ _ => False

/-- The unique positive singleton path has probability one in the frozen model. -/
lemma small_positive_probability :
    (planarSignedUniformMeasure exactTwo.data).real
      (posCrossingEvent Set.univ Set.univ Set.univ pointRelation
        (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1) = 1 := by
  have hevent : posCrossingEvent Set.univ Set.univ Set.univ pointRelation
      (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1 = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro h
    refine ⟨[even], by simp, by simp, by simp, ?_, by simp⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    refine ⟨Set.mem_univ _, ?_⟩
    have hv := (exactTwo.signedCondition_data_iff h.1).mp h.2 even (Set.mem_univ _)
    dsimp only [exactTwo] at hv
    change 1 ≤ h.1.1 even
    rw [hv]
    norm_num
  rw [hevent]
  simp

/-- The corresponding absolute singleton path also has probability one. -/
lemma small_absolute_probability :
    (planarSignedUniformMeasure exactTwo.data).real
      (absCrossingEvent Set.univ Set.univ Set.univ pointRelation
        (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1) = 1 := by
  have hevent : absCrossingEvent Set.univ Set.univ Set.univ pointRelation
      (fun (h : SignedHom exactTwo.data) (v : evenPoint) => h.1.1 v) 1 = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro h
    refine ⟨[even], by simp, by simp, by simp, ?_, by simp⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst z
    refine ⟨Set.mem_univ _, ?_⟩
    have hv := (exactTwo.signedCondition_data_iff h.1).mp h.2 even (Set.mem_univ _)
    dsimp only [exactTwo] at hv
    simp [hv]
  rw [hevent]
  simp

/-- The general inequality specializes to the computed frozen values. -/
lemma small_comparison : (1 : ℝ) ≤ 2 * 1 := by
  have h := signedAbsCrossing_measureReal_le_two_mul_pos_of_nonneg_exact
    exactTwo Set.univ Set.univ Set.univ pointRelation 1 (by norm_num)
    (fun _ _ _ huv => False.elim huv)
  rw [small_absolute_probability, small_positive_probability] at h
  exact h

/-- The least admissible signed extension is the unique frozen height. -/
lemma small_minimum_value : (signedHomMinimum exactTwo.data).1.1 even = 2 := by
  exact signedHomMinimum_exact_boundary exactTwo even (Set.mem_univ _)

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing.Client
