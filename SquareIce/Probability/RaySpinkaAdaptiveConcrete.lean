import SquareIce.Probability.RaySpinkaGenuineTrace
import SquareIce.Probability.RaySpinkaLevelFiber

set_option maxHeartbeats 400000

/-! # A concrete adaptive uniform increment on a finite square-lattice fibre

The radius-two diamond has a level-zero outer circuit.  Conditioned on
compatibility and a nonzero centre colour, its finite square-lattice colourings
form a nonempty reflection-invariant fibre.  Every centre-to-circuit height
increment has absolute value two.  The global anchored lifts realize the same
reflection by `reflectHeightWithin`, and the singleton centre is an eligible
essential child. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel
open SquareIce

noncomputable section

local instance adaptiveConcretePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Lattice points of Manhattan radius at most `n`. -/
def diamond (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ
    (Finset.Icc (-(n : ℤ)) (n : ℤ))).filter fun z =>
      z.1.natAbs + z.2.natAbs ≤ n

lemma mem_diamond {n : ℕ} {z : ℤ × ℤ} :
    z ∈ diamond n ↔
      (-(n : ℤ) ≤ z.1 ∧ z.1 ≤ n ∧ -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n) ∧
        z.1.natAbs + z.2.natAbs ≤ n := by
  simp [diamond, and_assoc]

lemma diamond_mono {m n : ℕ} (hmn : m ≤ n) : diamond m ⊆ diamond n := by
  intro z hz
  rw [mem_diamond] at hz ⊢
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, hz.2.trans (by omega)⟩

/-- The alternating outside colouring. -/
noncomputable def diamondOutside : ℤ × ℤ → ZMod 3 := alternatingColor 0 1

lemma diamondOutside_proper : IsProperColoring diamondOutside :=
  isProperColoring_alternatingColor (by decide)

lemma diamondOutside_ne_of_adjacent {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    diamondOutside v ≠ diamondOutside w :=
  alternatingColor_ne_of_adjacent (by decide) h

/-- The four lattice neighbours of the origin. -/
def unitCross : Finset (ℤ × ℤ) := {((1, 0) : ℤ × ℤ), ((-1, 0) : ℤ × ℤ),
  ((0, 1) : ℤ × ℤ), ((0, -1) : ℤ × ℤ)}

lemma not_evenVertex_of_mem_unitCross {z : ℤ × ℤ} (hz : z ∈ unitCross) :
    ¬ EvenVertex z := by
  simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    norm_num [EvenVertex, parity_simps]

lemma mem_unitCross_of_adjacent_zero {w : ℤ × ℤ}
    (h : ColoringAdjacent 0 w) : w ∈ unitCross := by
  rcases h with h | h | h | h
  · subst w
    norm_num [unitCross, east]
  · have hw : w = ((-1, 0) : ℤ × ℤ) := by
      apply Prod.ext <;> simp [east, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    norm_num [unitCross]
  · subst w
    norm_num [unitCross, north]
  · have hw : w = ((0, -1) : ℤ × ℤ) := by
      apply Prod.ext <;> simp [north, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    norm_num [unitCross]

lemma mem_unitCross_of_adjacent_zero' {v : ℤ × ℤ}
    (h : ColoringAdjacent v 0) : v ∈ unitCross := by
  exact mem_unitCross_of_adjacent_zero (coloringAdjacent_symm h)

lemma diamondOutside_eq_one_of_adjacent_zero {w : ℤ × ℤ}
    (h : ColoringAdjacent 0 w) : diamondOutside w = 1 := by
  have hp := evenVertex_iff_not_of_adjacent h
  have hn : ¬ EvenVertex w := hp.mp (by norm_num [EvenVertex])
  simp [diamondOutside, alternatingColor, hn]

lemma diamondOutside_eq_one_of_adjacent_zero' {v : ℤ × ℤ}
    (h : ColoringAdjacent v 0) : diamondOutside v = 1 := by
  exact diamondOutside_eq_one_of_adjacent_zero (coloringAdjacent_symm h)

/-- One of the two explicit full-plane proper colourings. -/
noncomputable def diamondPlusColor : ℤ × ℤ → ZMod 3 := fun z =>
  if z = 0 then 2 else diamondOutside z

/-- Its negation in the radius-two diamond; outside it agrees with the
alternating colouring. -/
noncomputable def diamondMinusColor : ℤ × ℤ → ZMod 3 := fun z =>
  if z = 0 then 1 else if z ∈ unitCross then 2 else diamondOutside z

lemma diamondPlus_ne_of_adjacent {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    diamondPlusColor v ≠ diamondPlusColor w := by
  by_cases hv : v = 0
  · subst v
    have hw : w ≠ 0 := by
      intro hw
      subst w
      exact (diamondOutside_ne_of_adjacent h) rfl
    have hwc : diamondOutside w = 1 := diamondOutside_eq_one_of_adjacent_zero h
    simp [diamondPlusColor, hw, hwc] <;> decide
  · by_cases hw : w = 0
    · subst w
      have hvc : diamondOutside v = 1 := diamondOutside_eq_one_of_adjacent_zero' h
      simp [diamondPlusColor, hv, hvc] <;> decide
    · simpa [diamondPlusColor, hv, hw] using diamondOutside_ne_of_adjacent h

lemma diamondPlusColor_proper : IsProperColoring diamondPlusColor :=
  (isProperColoring_iff_adjacent _).mpr fun _ _ => diamondPlus_ne_of_adjacent

lemma evenVertex_of_adjacent_mem_unitCross {v w : ℤ × ℤ}
    (h : ColoringAdjacent v w) (hv : v ∈ unitCross) : EvenVertex w := by
  have hn : ¬ EvenVertex v := not_evenVertex_of_mem_unitCross hv
  have hp := evenVertex_iff_not_of_adjacent h
  by_contra hnw
  exact hn (hp.mpr hnw)

lemma diamondOutside_eq_zero_of_adjacent_mem_unitCross {v w : ℤ × ℤ}
    (h : ColoringAdjacent v w) (hv : v ∈ unitCross) : diamondOutside w = 0 := by
  simp [diamondOutside, alternatingColor, evenVertex_of_adjacent_mem_unitCross h hv]

lemma diamondMinus_ne_of_adjacent {v w : ℤ × ℤ} (h : ColoringAdjacent v w) :
    diamondMinusColor v ≠ diamondMinusColor w := by
  by_cases hv : v = 0
  · subst v
    have hw0 : w ≠ 0 := by
      intro hw
      subst w
      exact (diamondOutside_ne_of_adjacent h) rfl
    have hw : w ∈ unitCross := mem_unitCross_of_adjacent_zero h
    simp [diamondMinusColor, hw0, hw] <;> decide
  · by_cases hw : w = 0
    · subst w
      have hv' : v ∈ unitCross := mem_unitCross_of_adjacent_zero' h
      simp [diamondMinusColor, hv, hv'] <;> decide
    · by_cases hvc : v ∈ unitCross
      · have hwc : w ∉ unitCross := by
          intro hwc
          have hev := evenVertex_of_adjacent_mem_unitCross h hvc
          exact not_evenVertex_of_mem_unitCross hwc hev
        have hw0c : diamondOutside w = 0 :=
          diamondOutside_eq_zero_of_adjacent_mem_unitCross h hvc
        simp [diamondMinusColor, hv, hw, hvc, hwc, hw0c] <;> decide
      · by_cases hwc : w ∈ unitCross
        · have hvc0 : diamondOutside v = 0 := by
            apply diamondOutside_eq_zero_of_adjacent_mem_unitCross
              (coloringAdjacent_symm h) hwc
          simp [diamondMinusColor, hv, hw, hvc, hwc, hvc0] <;> decide
        · simpa [diamondMinusColor, hv, hw, hvc, hwc] using
            diamondOutside_ne_of_adjacent h

lemma diamondMinusColor_proper : IsProperColoring diamondMinusColor :=
  (isProperColoring_iff_adjacent _).mpr fun _ _ => diamondMinus_ne_of_adjacent

lemma mem_unitCross_diamond_two {z : ℤ × ℤ} (hz : z ∈ unitCross) :
    z ∈ diamond 2 := by
  simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> norm_num [mem_diamond]

lemma diamondPlusColor_neg_two :
    regionLevelReflect (diamond 2) 0 diamondPlusColor = diamondMinusColor := by
  funext z
  by_cases hz : z ∈ diamond 2
  · rw [regionLevelReflect_of_mem hz]
    rcases z with ⟨x, y⟩
    rw [mem_diamond] at hz
    rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
    interval_cases x <;> interval_cases y <;>
      norm_num [diamondPlusColor, diamondMinusColor, unitCross,
        diamondOutside, alternatingColor, EvenVertex, parity_simps] at * <;> decide
  · rw [regionLevelReflect_of_not_mem hz]
    have hz0 : z ≠ 0 := by
      intro hzero
      subst z
      exact hz (by norm_num [mem_diamond])
    have hzc : z ∉ unitCross := fun hmem => hz (mem_unitCross_diamond_two hmem)
    simp [diamondPlusColor, diamondMinusColor, hz0, hzc]

@[simp] lemma diamondPlusColor_zero : diamondPlusColor 0 = 2 := by
  simp [diamondPlusColor]

@[simp] lemma diamondMinusColor_zero : diamondMinusColor 0 = 1 := by
  simp [diamondMinusColor]

lemma diamondPlusColor_path :
    pathHeightFrom diamondPlusColor 0 [(1, 0), (2, 0)] = -2 := by
  norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
    EvenVertex, colorIncrement, parity_simps] <;> decide

lemma diamondMinusColor_path :
    pathHeightFrom diamondMinusColor 0 [(1, 0), (2, 0)] = 2 := by
  have hc : (1, 0) ∈ unitCross := by norm_num [unitCross]
  norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
    EvenVertex, colorIncrement, parity_simps, hc] <;> decide

/-- Undirected lattice adjacency along a list of vertices. -/
def LatticeAdjacentFrom (v : ℤ × ℤ) : List (ℤ × ℤ) → Prop
  | [] => True
  | w :: q => ColoringAdjacent v w ∧ LatticeAdjacentFrom w q

lemma colorIncrement_reverse {a b : ZMod 3} (hab : a ≠ b) :
    colorIncrement b a = -colorIncrement a b := by
  revert a b
  decide

lemma lift_step_of_adjacent (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ : ℤ) {v w : ℤ × ℤ} (hvw : ColoringAdjacent v w) :
    lift c h₀ w - lift c h₀ v = colorIncrement (c v) (c w) := by
  have hne : c v ≠ c w := (isProperColoring_iff_adjacent c).mp hc v w hvw
  rcases hvw with h | h | h | h
  · subst w
    exact lift_east c hc h₀ v
  · have hs := lift_east c hc h₀ w
    change lift c h₀ (east w) - lift c h₀ w =
      colorIncrement (c w) (c (east w)) at hs
    rw [h] at hs
    have hr := colorIncrement_reverse hne
    omega
  · subst w
    exact lift_north c h₀ v
  · have hs := lift_north c h₀ w
    change lift c h₀ (north w) - lift c h₀ w =
      colorIncrement (c w) (c (north w)) at hs
    rw [h] at hs
    have hr := colorIncrement_reverse hne
    omega

/-- An anchored lift evaluates exactly to the sum of colour increments along
any nearest-neighbour path. -/
theorem lift_pathHeightFrom (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (h₀ : ℤ) (v : ℤ × ℤ) (q : List (ℤ × ℤ))
    (hp : LatticeAdjacentFrom v q) :
    lift c h₀ (pathEnd v q) - lift c h₀ v = pathHeightFrom c v q := by
  induction q generalizing v with
  | nil => simp [pathEnd, pathHeightFrom]
  | cons w q ih =>
      have hstep := lift_step_of_adjacent c hc h₀ hp.1
      have htail := ih w hp.2
      simp only [pathEnd, pathHeightFrom]
      change lift c h₀ (pathEnd w q) - lift c h₀ v =
        colorIncrement (c v) (c w) + pathHeightFrom c w q
      omega

/-- The eight vertices of the radius-two diamond circuit, cyclically ordered. -/
def diamondCircuit : List (ℤ × ℤ) :=
  [(0, -2), (1, -1), (2, 0), (1, 1), (0, 2), (-1, 1), (-2, 0), (-1, -1)]

lemma mem_circuit_of_mem_unitCross_add {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    z ∈ diamond 2 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [mem_diamond]

/-- Every diamond-circuit vertex is the end of a centre path with exactly two
negative (respectively positive) unit height increments. -/
lemma exists_diamond_paths (z : ℤ × ℤ) (hz : z ∈ diamondCircuit) :
    ∃ q : List (ℤ × ℤ), LatticeAdjacentFrom 0 q ∧ pathEnd 0 q = z ∧
      pathHeightFrom diamondPlusColor 0 q = -2 ∧
      pathHeightFrom diamondMinusColor 0 q = 2 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[(0, -1), (0, -2)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(1, 0), (1, -1)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(1, 0), (2, 0)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(1, 0), (1, 1)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(0, 1), (0, 2)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(-1, 0), (-1, 1)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(-1, 0), (-2, 0)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩
  · exact ⟨[(-1, 0), (-1, -1)],
      by norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north, Prod.ext_iff],
      rfl,
      by norm_num [pathHeightFrom, diamondPlusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps] <;> decide,
      by norm_num [pathHeightFrom, diamondMinusColor, diamondOutside, alternatingColor,
        EvenVertex, colorIncrement, parity_simps, unitCross] <;> decide⟩

/-- Exact integer lifts of the two explicit proper colourings. -/
noncomputable def diamondPlusHeight : ℤ × ℤ → ℤ :=
  lift diamondPlusColor 2

noncomputable def diamondMinusHeight : ℤ × ℤ → ℤ :=
  lift diamondMinusColor (-2)

lemma diamondPlusHeight_isHeight : IsHeight diamondPlusHeight :=
  lift_isHeight _ diamondPlusColor_proper _

lemma diamondMinusHeight_isHeight : IsHeight diamondMinusHeight :=
  lift_isHeight _ diamondMinusColor_proper _

lemma diamondPlusHeight_circuit {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    diamondPlusHeight z = 0 := by
  obtain ⟨q, hp, hend, hplus, _⟩ := exists_diamond_paths z hz
  have h := lift_pathHeightFrom diamondPlusColor diamondPlusColor_proper 2 0 q hp
  rw [hend, hplus] at h
  change diamondPlusHeight z - diamondPlusHeight 0 = -2 at h
  have h0 : diamondPlusHeight 0 = 2 := lift_origin _ _
  omega

lemma diamondMinusHeight_circuit {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    diamondMinusHeight z = 0 := by
  obtain ⟨q, hp, hend, _, hminus⟩ := exists_diamond_paths z hz
  have h := lift_pathHeightFrom diamondMinusColor diamondMinusColor_proper (-2) 0 q hp
  rw [hend, hminus] at h
  change diamondMinusHeight z - diamondMinusHeight 0 = 2 at h
  have h0 : diamondMinusHeight 0 = -2 := lift_origin _ _
  omega

@[simp] lemma diamondPlusHeight_zero : diamondPlusHeight 0 = 2 := lift_origin _ _
@[simp] lemma diamondMinusHeight_zero : diamondMinusHeight 0 = -2 := lift_origin _ _

/-- The finite square-lattice domain containing a one-site buffer around the
parent circuit. -/
abbrev DiamondDomain := diamond 3

noncomputable def diamondModel : FiniteColoringModel DiamondDomain :=
  squareLatticeModel (diamond 3) 0 1

abbrev DiamondRegion := {z : DiamondDomain // z.1 ∈ diamond 2}

/-- The reflection region as a finset of vertices of the finite model. -/
def diamondRegion : Finset DiamondDomain :=
  Finset.univ.filter fun v : DiamondDomain => v.1 ∈ diamond 2

@[simp] lemma mem_diamondRegion {v : DiamondDomain} :
    v ∈ diamondRegion ↔ v.1 ∈ diamond 2 := by
  simp [diamondRegion]

/-- Three canonical vertices of the finite model. -/
def diamondOrigin : DiamondDomain := ⟨(0, 0), by norm_num [mem_diamond]⟩
def diamondEast : DiamondDomain := ⟨(1, 0), by norm_num [mem_diamond]⟩
def diamondOuterEast : DiamondDomain := ⟨(2, 0), by norm_num [mem_diamond]⟩
def diamondExteriorEast : DiamondDomain := ⟨(3, 0), by norm_num [mem_diamond]⟩

lemma diamondOrigin_mem : diamondOrigin ∈ diamondRegion := by
  norm_num [mem_diamondRegion, diamondOrigin, mem_diamond]
lemma diamondEast_mem : diamondEast ∈ diamondRegion := by
  norm_num [mem_diamondRegion, diamondEast, mem_diamond]
lemma diamondOuterEast_mem : diamondOuterEast ∈ diamondRegion := by
  norm_num [mem_diamondRegion, diamondOuterEast, mem_diamond]
lemma diamondExteriorEast_not_mem : diamondExteriorEast ∉ diamondRegion := by
  norm_num [mem_diamondRegion, diamondExteriorEast, mem_diamond]

lemma diamond_adj_origin_east : diamondModel.Adj diamondOrigin diamondEast := by
  exact Or.inl rfl
lemma diamond_adj_east_outer : diamondModel.Adj diamondEast diamondOuterEast := by
  exact Or.inl rfl
lemma diamond_adj_outer_exterior :
    diamondModel.Adj diamondOuterEast diamondExteriorEast := by
  exact Or.inl rfl

/-- A point in the inner diamond cannot belong to the frozen internal boundary
of the larger radius-three domain. -/
lemma not_mem_internalBoundary_of_mem_diamond_two {v : DiamondDomain}
    (hv : v ∈ diamondRegion) : v ∉ (squareLatticeModel (diamond 3) 0 1).frozen := by
  rw [mem_diamondRegion] at hv
  change v ∉ internalBoundary (diamond 3)
  rw [mem_internalBoundary]
  push_neg
  rcases v with ⟨⟨x, y⟩, hd⟩
  change (x, y) ∈ diamond 2 at hv
  rw [mem_diamond] at hv
  rcases hv with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  interval_cases x <;> interval_cases y <;>
    norm_num [east, north, west, south, mem_diamond] at *

/-- Convert a global proper colouring into a finite model colouring when it
has the prescribed alternating values at the frozen boundary. -/
def diamondColoringOfGlobal (c : ℤ × ℤ → ZMod 3) (hc : IsProperColoring c)
    (hb : ∀ v : DiamondDomain, v ∈ internalBoundary (diamond 3) →
      c v.1 = alternatingColor 0 1 v.1) : Coloring diamondModel where
  val v := c v.1
  property := by
    constructor
    · intro v w hvw
      exact proper_on_squareLattice_of_fullPlane hc v w hvw
    · exact hb

noncomputable def diamondPlus_finite : Coloring diamondModel := by
  apply diamondColoringOfGlobal diamondPlusColor diamondPlusColor_proper
  intro v hv
  by_cases hz : v.1 = 0
  · have hinner : v.1 ∈ diamond 2 := by norm_num [hz, mem_diamond]
    exact (not_mem_internalBoundary_of_mem_diamond_two
      (v := v) (mem_diamondRegion.mpr hinner) hv).elim
  · simp [diamondPlusColor, hz, diamondOutside]

noncomputable def diamondMinus_finite : Coloring diamondModel := by
  apply diamondColoringOfGlobal diamondMinusColor diamondMinusColor_proper
  intro v hv
  by_cases hz : v.1 = 0
  · have hinner : v.1 ∈ diamond 2 := by norm_num [hz, mem_diamond]
    exact (not_mem_internalBoundary_of_mem_diamond_two
      (v := v) (mem_diamondRegion.mpr hinner) hv).elim
  · by_cases hc : v.1 ∈ unitCross
    · have hinner : v.1 ∈ diamond 2 := mem_unitCross_diamond_two hc
      exact (not_mem_internalBoundary_of_mem_diamond_two
        (v := v) (mem_diamondRegion.mpr hinner) hv).elim
    · simp [diamondMinusColor, hz, hc, diamondOutside]

@[simp] lemma diamondPlus_finite_apply (v : DiamondDomain) :
    diamondPlus_finite.1 v = diamondPlusColor v.1 := rfl
@[simp] lemma diamondMinus_finite_apply (v : DiamondDomain) :
    diamondMinus_finite.1 v = diamondMinusColor v.1 := rfl

lemma mem_circuit_of_inside_outside {z w : ℤ × ℤ}
    (hz : z ∈ diamond 2) (hw : w ∉ diamond 2) (hzw : ColoringAdjacent z w) :
    z ∈ diamondCircuit := by
  rcases z with ⟨x, y⟩
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  rcases hzw with h | h | h | h
  · subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [east, diamondCircuit, mem_diamond] at *
  · have hw' : w = (x - 1, y) := by
      apply Prod.ext <;> simp [east, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [east, diamondCircuit, mem_diamond] at *
  · subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [north, diamondCircuit, mem_diamond] at *
  · have hw' : w = (x, y - 1) := by
      apply Prod.ext <;> simp [north, Prod.ext_iff] at h ⊢ <;> omega
    subst w
    interval_cases x <;> interval_cases y <;>
      norm_num [north, diamondCircuit, mem_diamond] at *

lemma diamondPlusColor_circuit {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    diamondPlusColor z = 0 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [diamondPlusColor, diamondOutside, alternatingColor,
      EvenVertex, parity_simps] <;> decide

lemma diamondMinusColor_circuit {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    diamondMinusColor z = 0 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [diamondMinusColor, diamondOutside, alternatingColor,
      EvenVertex, parity_simps, unitCross] <;> decide

/-- Reflection compatibility follows from the exact zero circuit and the
one-site buffer; frozen vertices are disjoint from the inner diamond. -/
lemma levelReflectionCompatible_of_global {c : ℤ × ℤ → ZMod 3}
    (cf : Coloring diamondModel) (hcf : ∀ v, cf.1 v = c v.1)
    (hc : ∀ z ∈ diamondCircuit, c z = 0) :
    LevelReflectionCompatible diamondModel diamondRegion 0 cf := by
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hv =>
      not_mem_internalBoundary_of_mem_diamond_two hv
  · intro v w hvw hv hw
    rw [mem_diamondRegion] at hv
    rw [mem_diamondRegion] at hw
    rw [hcf]
    exact hc _ (mem_circuit_of_inside_outside hv hw hvw)
  · intro v w hvw hv hw
    rw [mem_diamondRegion] at hv
    rw [mem_diamondRegion] at hw
    rw [hcf]
    exact hc _ (mem_circuit_of_inside_outside hw hv (coloringAdjacent_symm hvw))

lemma diamondPlus_compatible :
    LevelReflectionCompatible diamondModel diamondRegion 0 diamondPlus_finite :=
  levelReflectionCompatible_of_global diamondPlus_finite (fun _ => rfl)
    (fun _ => diamondPlusColor_circuit)

lemma diamondMinus_compatible :
    LevelReflectionCompatible diamondModel diamondRegion 0 diamondMinus_finite :=
  levelReflectionCompatible_of_global diamondMinus_finite (fun _ => rfl)
    (fun _ => diamondMinusColor_circuit)

/-- The exact finite event being sampled: the parent circuit is compatible
and the centre carries the next nonzero essential level. -/
def DiamondAdaptiveFiber :=
  {c : Coloring diamondModel //
    LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
      c.1 diamondOrigin ≠ 0}

noncomputable instance diamondAdaptiveFiberFintype : Fintype DiamondAdaptiveFiber := by
  classical
  exact Subtype.fintype _

noncomputable instance diamondAdaptiveFiberDecidableEq : DecidableEq DiamondAdaptiveFiber := by
  classical
  infer_instance

/-- A concrete nonempty member of the two-sided adaptive fibre. -/
def diamondPlusFiber : DiamondAdaptiveFiber :=
  ⟨diamondPlus_finite, diamondPlus_compatible, by
    simp [diamondOrigin, diamondPlus_finite_apply, diamondPlusColor] <;> decide⟩

noncomputable instance diamondAdaptiveFiberNonempty : Nonempty DiamondAdaptiveFiber :=
  ⟨diamondPlusFiber⟩

/-- Exact colour-level reflection of the adaptive fibre. -/
def diamondFiberReflection : DiamondAdaptiveFiber ≃ DiamondAdaptiveFiber where
  toFun c := ⟨levelReflectedColoring c.2.1,
    levelReflectionCompatible_reflected c.2.1, by
      have hz : diamondOrigin ∈ diamondRegion := diamondOrigin_mem
      rw [levelReflectedColoring_apply_of_mem c.2.1 hz]
      exact neg_ne_zero.mpr c.2.2⟩
  invFun c := ⟨levelReflectedColoring c.2.1,
    levelReflectionCompatible_reflected c.2.1, by
      have hz : diamondOrigin ∈ diamondRegion := diamondOrigin_mem
      rw [levelReflectedColoring_apply_of_mem c.2.1 hz]
      exact neg_ne_zero.mpr c.2.2⟩
  left_inv c := by
    apply Subtype.ext
    exact levelReflectedColoring_reflected c.2.1
  right_inv c := by
    apply Subtype.ext
    exact levelReflectedColoring_reflected c.2.1

/-- The normalized uniform law on this nonempty finite adaptive family. -/
noncomputable def diamondAdaptiveUniformLaw : PMF DiamondAdaptiveFiber :=
  PMF.uniformOfFintype _

/-- Reflection preserves the actual uniform conditional law, without an
assumption about a reflected realization or an external fair bit. -/
theorem diamondAdaptiveUniformLaw_map_reflection :
    diamondAdaptiveUniformLaw.map diamondFiberReflection =
      diamondAdaptiveUniformLaw :=
  uniformOfFintype_map_equiv diamondFiberReflection

lemma diamondFiber_circuit_value (c : DiamondAdaptiveFiber) :
    c.1.1 diamondOuterEast = 0 := by
  exact c.2.1.2.1 diamondOuterEast diamondExteriorEast
    diamond_adj_outer_exterior diamondOuterEast_mem diamondExteriorEast_not_mem

lemma diamondFiber_path_adjacent :
    AdjacentFrom diamondModel diamondOrigin [diamondEast, diamondOuterEast] := by
  exact ⟨diamond_adj_origin_east, diamond_adj_east_outer, trivial⟩

lemma diamondFiber_path_mem :
    ∀ x ∈ diamondOrigin :: [diamondEast, diamondOuterEast], x ∈ diamondRegion := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact diamondOrigin_mem
  · exact diamondEast_mem
  · exact diamondOuterEast_mem

lemma abs_two_color_path {a b d : ZMod 3}
    (ha : a ≠ 0) (hab : a ≠ b) (hbd : b ≠ d) (hd : d = 0) :
    |colorIncrement a b + colorIncrement b d| = 2 := by
  subst d
  revert a b
  decide

lemma diamondFiber_path_abs_two (c : DiamondAdaptiveFiber) :
    |pathHeightFrom c.1.1 diamondOrigin [diamondEast, diamondOuterEast]| = 2 := by
  have hne : c.1.1 diamondOrigin ≠ c.1.1 diamondEast :=
    c.1.2.1 _ _ diamond_adj_origin_east
  have hbd : c.1.1 diamondEast ≠ c.1.1 diamondOuterEast :=
    c.1.2.1 _ _ diamond_adj_east_outer
  simp only [pathHeightFrom, add_zero]
  exact abs_two_color_path c.2.2 hne hbd (diamondFiber_circuit_value c)

lemma diamondFiber_path_sign_reflected (c : DiamondAdaptiveFiber) :
    pathHeightSign diamondOrigin [diamondEast, diamondOuterEast]
      (levelReflectedColoring c.2.1) =
      !pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1 := by
  exact pathHeightSign_levelReflected c.2.1 diamondOrigin
    [diamondEast, diamondOuterEast] diamondFiber_path_adjacent
    diamondFiber_path_mem (by
      have h := diamondFiber_path_abs_two c
      intro hz
      rw [hz, abs_zero] at h
      norm_num at h)

/-- The uniform conditional law makes the actual centre-to-circuit essential
increment sign exactly fair. -/
theorem diamondAdaptive_sign_average :
    (𝔼 c : DiamondAdaptiveFiber,
      if pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1
      then (1 : ℝ) else 0) = 1 / 2 := by
  exact fair_sign_average_true
    (fun c : DiamondAdaptiveFiber =>
      pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1)
    diamondFiberReflection diamondFiber_path_sign_reflected

/-- A finite straight nearest-neighbour path. -/
def straightPath (step : ℤ × ℤ) (n : ℕ) (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  match n with
  | 0 => []
  | n + 1 => (v + step) :: straightPath step n (v + step)

/-- One of the four unit lattice displacements. -/
def UnitDisplacement (step : ℤ × ℤ) : Prop :=
  step = (1, 0) ∨ step = (-1, 0) ∨ step = (0, 1) ∨ step = (0, -1)

lemma coloringAdjacent_add_unit {v step : ℤ × ℤ} (hs : UnitDisplacement step) :
    ColoringAdjacent v (v + step) := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact Or.inl (by apply Prod.ext <;> simp [east])
  · apply Or.inr (Or.inl ?_)
    norm_num [east, Prod.ext_iff]
  · exact Or.inr (Or.inr (Or.inl (by apply Prod.ext <;> simp [north])))
  · apply Or.inr (Or.inr (Or.inr ?_))
    norm_num [north, Prod.ext_iff]

lemma latticeAdjacentFrom_straightPath {step : ℤ × ℤ}
    (hs : UnitDisplacement step) (n : ℕ) (v : ℤ × ℤ) :
    LatticeAdjacentFrom v (straightPath step n v) := by
  induction n generalizing v with
  | zero => trivial
  | succ n ih =>
      exact ⟨coloringAdjacent_add_unit hs, ih (v + step)⟩

lemma pathEnd_straightPath (step : ℤ × ℤ) (n : ℕ) (v : ℤ × ℤ) :
    pathEnd v (straightPath step n v) = v + n • step := by
  induction n generalizing v with
  | zero => simp [straightPath, pathEnd]
  | succ n ih =>
      simp only [straightPath, pathEnd]
      rw [ih]
      simp only [succ_nsmul, add_assoc]
      rw [add_comm step (n • step)]

lemma forall_mem_straightPath {P : ℤ × ℤ → Prop} {step : ℤ × ℤ}
    (hstep : ∀ w, P w → P (w + step)) (n : ℕ) {v : ℤ × ℤ} (hv : P v) :
    ∀ w ∈ v :: straightPath step n v, P w := by
  induction n generalizing v with
  | zero => simpa [straightPath] using hv
  | succ n ih =>
      intro w hw
      simp only [straightPath, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hv
      · rcases hw with rfl | hw
        · exact hstep v hv
        · exact ih (v := v + step) (hstep v hv) w
            (List.mem_cons_of_mem (v + step) hw)

lemma reflTransGen_of_latticePath {v : ℤ × ℤ} {q : List (ℤ × ℤ)}
    (hp : LatticeAdjacentFrom v q) (L : List (ℤ × ℤ))
    (havoid : ∀ w ∈ v :: q, w ∉ L) :
    Relation.ReflTransGen (AvoidingColoringStep L) v (pathEnd v q) := by
  induction q generalizing v with
  | nil => exact Relation.ReflTransGen.refl
  | cons w q ih =>
      apply Relation.ReflTransGen.head
        ⟨hp.1, havoid v (by simp), havoid w (by simp)⟩
      apply ih hp.2
      intro u hu
      exact havoid u (by simp only [List.mem_cons] at hu ⊢; tauto)

lemma straightPath_reach {step : ℤ × ℤ} (hs : UnitDisplacement step)
    (n : ℕ) (v : ℤ × ℤ)
    (havoid : ∀ w ∈ v :: straightPath step n v, w ∉ diamondCircuit) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) v (v + n • step) := by
  rw [← pathEnd_straightPath step n v]
  exact reflTransGen_of_latticePath (latticeAdjacentFrom_straightPath hs n v)
    diamondCircuit havoid

lemma mem_diamond_two_of_natAbs_le {z w : ℤ × ℤ}
    (hw : w ∈ diamond 2) (hy : z.2 = w.2)
    (hx : z.1.natAbs ≤ w.1.natAbs) : z ∈ diamond 2 := by
  rw [mem_diamond] at hw ⊢
  rcases hw with ⟨hwb, hws⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals omega

lemma reach_east_outward_of_nonneg (z : ℤ × ℤ) (hz : z ∉ diamond 2)
    (hx : 0 ≤ z.1) :
    ∃ x : ℤ, z.1 ≤ x ∧ 4 ≤ x ∧
      Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (x, z.2) := by
  let x := max z.1 4
  let n := (x - z.1).toNat
  let P : ℤ × ℤ → Prop := fun w => z.2 = w.2 ∧ z.1 ≤ w.1
  have hstep : ∀ w, P w → P (w + (1, 0)) := by
    intro w hw
    exact ⟨by simpa using hw.1, by dsimp at hw ⊢; omega⟩
  have hP : ∀ w ∈ z :: straightPath (1, 0) n z, P w :=
    forall_mem_straightPath hstep n ⟨rfl, le_rfl⟩
  have havoid : ∀ w ∈ z :: straightPath (1, 0) n z, w ∉ diamondCircuit := by
    intro w hw hwc
    have hp := hP w hw
    have hwD := mem_circuit_of_mem_unitCross_add hwc
    apply hz
    apply mem_diamond_two_of_natAbs_le hwD hp.1
    dsimp [P] at hp
    omega
  have hr := straightPath_reach (step := (1, 0)) (Or.inl rfl) n z havoid
  have hend : z + n • ((1, 0) : ℤ × ℤ) = (x, z.2) := by
    apply Prod.ext <;> simp [n, x, Int.toNat_of_nonneg] <;> omega
  rw [hend] at hr
  exact ⟨x, le_max_left _ _, le_max_right _ _, hr⟩

lemma reach_west_outward_of_neg (z : ℤ × ℤ) (hz : z ∉ diamond 2)
    (hx : z.1 < 0) :
    ∃ x : ℤ, x ≤ z.1 ∧ x ≤ -4 ∧
      Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (x, z.2) := by
  let x := min z.1 (-4)
  let n := (z.1 - x).toNat
  let P : ℤ × ℤ → Prop := fun w => z.2 = w.2 ∧ w.1 ≤ z.1
  have hstep : ∀ w, P w → P (w + (-1, 0)) := by
    intro w hw
    exact ⟨by simpa using hw.1, by dsimp at hw ⊢; omega⟩
  have hP : ∀ w ∈ z :: straightPath (-1, 0) n z, P w :=
    forall_mem_straightPath hstep n ⟨rfl, le_rfl⟩
  have havoid : ∀ w ∈ z :: straightPath (-1, 0) n z, w ∉ diamondCircuit := by
    intro w hw hwc
    have hp := hP w hw
    have hwD := mem_circuit_of_mem_unitCross_add hwc
    apply hz
    apply mem_diamond_two_of_natAbs_le hwD hp.1
    dsimp [P] at hp
    omega
  have hr := straightPath_reach (step := (-1, 0))
    (Or.inr (Or.inl rfl)) n z havoid
  have hend : z + n • ((-1, 0) : ℤ × ℤ) = (x, z.2) := by
    apply Prod.ext <;> simp [n, x, Int.toNat_of_nonneg] <;> omega
  rw [hend] at hr
  exact ⟨x, min_le_left _ _, min_le_right _ _, hr⟩

lemma reach_horizontal_outward (z : ℤ × ℤ) (hz : z ∉ diamond 2) :
    ∃ x : ℤ, 4 ≤ x.natAbs ∧
      Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (x, z.2) := by
  by_cases hx : 0 ≤ z.1
  · obtain ⟨x, hxz, hx4, hr⟩ := reach_east_outward_of_nonneg z hz hx
    exact ⟨x, by omega, hr⟩
  · have hxneg : z.1 < 0 := lt_of_not_ge hx
    obtain ⟨x, hxz, hx4, hr⟩ := reach_west_outward_of_neg z hz hxneg
    exact ⟨x, by omega, hr⟩

lemma reach_vertical_outward (z : ℤ × ℤ) (hx : 4 ≤ z.1.natAbs) :
    ∃ y : ℤ, 4 ≤ y.natAbs ∧
      Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (z.1, y) := by
  by_cases hy : 0 ≤ z.2
  · let y := max z.2 4
    let n := (y - z.2).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, 1)) := by
      intro w hw
      simpa [P] using hw
    have hP : ∀ w ∈ z :: straightPath (0, 1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, 1) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hP w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hx' : 4 ≤ w.1.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (0, 1))
      (Or.inr (Or.inr (Or.inl rfl))) n z havoid
    have hend : z + n • ((0, 1) : ℤ × ℤ) = (z.1, y) := by
      apply Prod.ext <;> simp [n, y, Int.toNat_of_nonneg] <;> omega
    rw [hend] at hr
    exact ⟨y, by dsimp [y]; omega, hr⟩
  · have hy' : z.2 < 0 := lt_of_not_ge hy
    let y := min z.2 (-4)
    let n := (z.2 - y).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, -1)) := by
      intro w hw
      simpa [P] using hw
    have hP : ∀ w ∈ z :: straightPath (0, -1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, -1) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hP w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hx' : 4 ≤ w.1.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (0, -1))
      (Or.inr (Or.inr (Or.inr rfl))) n z havoid
    have hend : z + n • ((0, -1) : ℤ × ℤ) = (z.1, y) := by
      apply Prod.ext <;> simp [n, y, Int.toNat_of_nonneg] <;> omega
    rw [hend] at hr
    exact ⟨y, by dsimp [y]; omega, hr⟩

lemma reach_horizontal_to_four (z : ℤ × ℤ) (hy : 4 ≤ z.2.natAbs) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (4, z.2) := by
  by_cases hx : z.1 ≤ 4
  · let n := (4 - z.1).toNat
    have hP : ∀ w ∈ z :: straightPath (4 - z.1).toNat n z, True := by
      intro _ _
      trivial
    let P : ℤ × ℤ → Prop := fun w => z.2 = w.2
    have hstep : ∀ w, P w → P (w + (1, 0)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (1, 0) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (1, 0) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hmem w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hy' : 4 ≤ w.2.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (1, 0)) (Or.inl rfl) n z havoid
    have hend : z + n • ((1, 0) : ℤ × ℤ) = (4, z.2) := by
      apply Prod.ext <;> simp [n, Int.toNat_of_nonneg] <;> omega
    rwa [hend] at hr
  · have hx' : 4 < z.1 := lt_of_not_ge hx
    let n := (z.1 - 4).toNat
    let P : ℤ × ℤ → Prop := fun w => z.2 = w.2
    have hstep : ∀ w, P w → P (w + (-1, 0)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (-1, 0) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (-1, 0) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hmem w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hy' : 4 ≤ w.2.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (-1, 0))
      (Or.inr (Or.inl rfl)) n z havoid
    have hend : z + n • ((-1, 0) : ℤ × ℤ) = (4, z.2) := by
      apply Prod.ext <;> simp [n, Int.toNat_of_nonneg] <;> omega
    rwa [hend] at hr

lemma reach_vertical_to_four (z : ℤ × ℤ) (hx : 4 ≤ z.1.natAbs) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (z.1, 4) := by
  by_cases hy : z.2 ≤ 4
  · let n := (4 - z.2).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, 1)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (0, 1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, 1) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hmem w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hx' : 4 ≤ w.1.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (0, 1))
      (Or.inr (Or.inr (Or.inl rfl))) n z havoid
    have hend : z + n • ((0, 1) : ℤ × ℤ) = (z.1, 4) := by
      apply Prod.ext <;> simp [n, Int.toNat_of_nonneg] <;> omega
    rwa [hend] at hr
  · have hy' : 4 < z.2 := lt_of_not_ge hy
    let n := (z.2 - 4).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, -1)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (0, -1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, -1) n z, w ∉ diamondCircuit := by
      intro w hw hwc
      have hp := hmem w hw
      have hwD := mem_circuit_of_mem_unitCross_add hwc
      rw [mem_diamond] at hwD
      dsimp [P] at hp
      have hx' : 4 ≤ w.1.natAbs := by rwa [← hp]
      omega
    have hr := straightPath_reach (step := (0, -1))
      (Or.inr (Or.inr (Or.inr rfl))) n z havoid
    have hend : z + n • ((0, -1) : ℤ × ℤ) = (z.1, 4) := by
      apply Prod.ext <;> simp [n, Int.toNat_of_nonneg] <;> omega
    rwa [hend] at hr

/-- The complement of the diamond is explicitly connected to `(4,4)`. -/
lemma reach_exterior_of_not_mem_diamond_two {z : ℤ × ℤ}
    (hz : z ∉ diamond 2) :
    Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z (4, 4) := by
  obtain ⟨x, hx, h₁⟩ := reach_horizontal_outward z hz
  obtain ⟨y, hy, h₂⟩ := reach_vertical_outward (x, z.2) hx
  have h₃ := reach_horizontal_to_four (x, y) hy
  have h₄ := reach_vertical_to_four (4, y) (by norm_num)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- Any circuit-avoiding walk starting in the inner diamond stays there. -/
lemma mem_diamond_two_of_reach_of_mem {z w : ℤ × ℤ}
    (hz : z ∈ diamond 2)
    (h : Relation.ReflTransGen (AvoidingColoringStep diamondCircuit) z w) :
    w ∈ diamond 2 := by
  induction h with
  | refl => exact hz
  | tail hab hbc ih =>
      by_contra hw
      have hc := mem_circuit_of_inside_outside ih hw hbc.1
      exact hbc.2.1 hc

/-- The certified level-zero parent geometry. -/
def diamondParentGeometry : LoopGeometry 0 where
  circuit := diamondCircuit
  enclosed := diamond 2
  exterior := (4, 4)
  target_mem := by norm_num [mem_diamond]
  circuit_subset := by
    intro z hz
    exact mem_circuit_of_mem_unitCross_add hz
  exterior_not_mem := by norm_num [mem_diamond]
  exterior_not_circuit := by norm_num [diamondCircuit]
  separates z := by
    constructor
    · intro hz
      by_cases hzc : z ∈ diamondCircuit
      · exact Or.inl hzc
      · apply Or.inr
        intro hr
        have he := mem_diamond_two_of_reach_of_mem hz hr
        norm_num [mem_diamond] at he
    · intro hz
      rcases hz with hzc | hr
      · exact mem_circuit_of_mem_unitCross_add hzc
      · by_contra hn
        exact hr (reach_exterior_of_not_mem_diamond_two hn)
  level z hz := by simp
  circuit_ne := by simp [diamondCircuit]

/-- The explicit plus and minus parents at exact integer level zero. -/
def diamondPlusParent : EssentialLoopDatum diamondPlusHeight 0 where
  certificate := diamondParentGeometry.recertify diamondPlusHeight (by
    intro z hz
    rw [diamondPlusHeight_circuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact diamondPlusHeight_circuit hz

def diamondMinusParent : EssentialLoopDatum diamondMinusHeight 0 where
  certificate := diamondParentGeometry.recertify diamondMinusHeight (by
    intro z hz
    rw [diamondMinusHeight_circuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact diamondMinusHeight_circuit hz

@[simp] lemma diamondPlusParent_enclosed :
    diamondPlusParent.certificate.enclosed = diamond 2 := rfl
@[simp] lemma diamondMinusParent_enclosed :
    diamondMinusParent.certificate.enclosed = diamond 2 := rfl

lemma straightPath_reach_origin {step : ℤ × ℤ} (hs : UnitDisplacement step)
    (n : ℕ) (v : ℤ × ℤ)
    (havoid : ∀ w ∈ v :: straightPath step n v, w ∉ [0]) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) v (v + n • step) := by
  rw [← pathEnd_straightPath step n v]
  exact reflTransGen_of_latticePath (latticeAdjacentFrom_straightPath hs n v)
    [0] havoid

lemma reach_east_outward_origin_of_nonneg (z : ℤ × ℤ) (hz : z ≠ 0)
    (hx : 0 ≤ z.1) :
    ∃ x : ℤ, z.1 ≤ x ∧ 4 ≤ x ∧
      Relation.ReflTransGen (AvoidingColoringStep [0]) z (x, z.2) := by
  let x := max z.1 4
  let n := (x - z.1).toNat
  let P : ℤ × ℤ → Prop := fun w => z.2 = w.2 ∧ z.1 ≤ w.1
  have hstep : ∀ w, P w → P (w + (1, 0)) := by
    intro w hw
    exact ⟨by simpa using hw.1, by dsimp at hw ⊢; omega⟩
  have hP : ∀ w ∈ z :: straightPath (1, 0) n z, P w :=
    forall_mem_straightPath hstep n ⟨rfl, le_rfl⟩
  have havoid : ∀ w ∈ z :: straightPath (1, 0) n z, w ∉ [0] := by
    intro w hw hw0
    have hp := hP w hw
    simp only [List.mem_singleton] at hw0
    subst w
    apply hz
    dsimp [P] at hp
    apply Prod.ext <;> simp <;> omega
  have hr := straightPath_reach_origin (step := (1, 0)) (Or.inl rfl) n z havoid
  have hend : z + n • ((1, 0) : ℤ × ℤ) = (x, z.2) := by
    apply Prod.ext <;> simp [n, x] <;> omega
  rw [hend] at hr
  exact ⟨x, le_max_left _ _, le_max_right _ _, hr⟩

lemma reach_west_outward_origin_of_neg (z : ℤ × ℤ) (hz : z ≠ 0)
    (hx : z.1 < 0) :
    ∃ x : ℤ, x ≤ z.1 ∧ x ≤ -4 ∧
      Relation.ReflTransGen (AvoidingColoringStep [0]) z (x, z.2) := by
  let x := min z.1 (-4)
  let n := (z.1 - x).toNat
  let P : ℤ × ℤ → Prop := fun w => z.2 = w.2 ∧ w.1 ≤ z.1
  have hstep : ∀ w, P w → P (w + (-1, 0)) := by
    intro w hw
    exact ⟨by simpa using hw.1, by dsimp at hw ⊢; omega⟩
  have hP : ∀ w ∈ z :: straightPath (-1, 0) n z, P w :=
    forall_mem_straightPath hstep n ⟨rfl, le_rfl⟩
  have havoid : ∀ w ∈ z :: straightPath (-1, 0) n z, w ∉ [0] := by
    intro w hw hw0
    have hp := hP w hw
    simp only [List.mem_singleton] at hw0
    subst w
    apply hz
    dsimp [P] at hp
    apply Prod.ext <;> simp <;> omega
  have hr := straightPath_reach_origin (step := (-1, 0))
    (Or.inr (Or.inl rfl)) n z havoid
  have hend : z + n • ((-1, 0) : ℤ × ℤ) = (x, z.2) := by
    apply Prod.ext <;> simp [n, x] <;> omega
  rw [hend] at hr
  exact ⟨x, min_le_left _ _, min_le_right _ _, hr⟩

lemma reach_horizontal_outward_origin (z : ℤ × ℤ) (hz : z ≠ 0) :
    ∃ x : ℤ, 4 ≤ x.natAbs ∧
      Relation.ReflTransGen (AvoidingColoringStep [0]) z (x, z.2) := by
  by_cases hx : 0 ≤ z.1
  · obtain ⟨x, hxz, hx4, hr⟩ := reach_east_outward_origin_of_nonneg z hz hx
    exact ⟨x, by omega, hr⟩
  · have hxneg : z.1 < 0 := lt_of_not_ge hx
    obtain ⟨x, hxz, hx4, hr⟩ := reach_west_outward_origin_of_neg z hz hxneg
    exact ⟨x, by omega, hr⟩

lemma reach_vertical_outward_origin (z : ℤ × ℤ) (hx : 4 ≤ z.1.natAbs) :
    ∃ y : ℤ, 4 ≤ y.natAbs ∧
      Relation.ReflTransGen (AvoidingColoringStep [0]) z (z.1, y) := by
  by_cases hy : 0 ≤ z.2
  · let y := max z.2 4
    let n := (y - z.2).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, 1)) := fun _ hw => by simpa [P] using hw
    have hP : ∀ w ∈ z :: straightPath (0, 1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, 1) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hP w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (0, 1))
      (Or.inr (Or.inr (Or.inl rfl))) n z havoid
    have hend : z + n • ((0, 1) : ℤ × ℤ) = (z.1, y) := by
      apply Prod.ext <;> simp [n, y] <;> omega
    rw [hend] at hr
    exact ⟨y, by dsimp [y]; omega, hr⟩
  · have hy' : z.2 < 0 := lt_of_not_ge hy
    let y := min z.2 (-4)
    let n := (z.2 - y).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, -1)) := fun _ hw => by simpa [P] using hw
    have hP : ∀ w ∈ z :: straightPath (0, -1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, -1) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hP w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (0, -1))
      (Or.inr (Or.inr (Or.inr rfl))) n z havoid
    have hend : z + n • ((0, -1) : ℤ × ℤ) = (z.1, y) := by
      apply Prod.ext <;> simp [n, y] <;> omega
    rw [hend] at hr
    exact ⟨y, by dsimp [y]; omega, hr⟩

lemma reach_horizontal_to_four_origin (z : ℤ × ℤ) (hy : 4 ≤ z.2.natAbs) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) z (4, z.2) := by
  by_cases hx : z.1 ≤ 4
  · let n := (4 - z.1).toNat
    let P : ℤ × ℤ → Prop := fun w => z.2 = w.2
    have hstep : ∀ w, P w → P (w + (1, 0)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (1, 0) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (1, 0) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hmem w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (1, 0)) (Or.inl rfl) n z havoid
    have hend : z + n • ((1, 0) : ℤ × ℤ) = (4, z.2) := by
      apply Prod.ext <;> simp [n] <;> omega
    rwa [hend] at hr
  · have hx' : 4 < z.1 := lt_of_not_ge hx
    let n := (z.1 - 4).toNat
    let P : ℤ × ℤ → Prop := fun w => z.2 = w.2
    have hstep : ∀ w, P w → P (w + (-1, 0)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (-1, 0) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (-1, 0) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hmem w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (-1, 0))
      (Or.inr (Or.inl rfl)) n z havoid
    have hend : z + n • ((-1, 0) : ℤ × ℤ) = (4, z.2) := by
      apply Prod.ext <;> simp [n] <;> omega
    rwa [hend] at hr

lemma reach_vertical_to_four_origin (z : ℤ × ℤ) (hx : 4 ≤ z.1.natAbs) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) z (z.1, 4) := by
  by_cases hy : z.2 ≤ 4
  · let n := (4 - z.2).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, 1)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (0, 1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, 1) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hmem w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (0, 1))
      (Or.inr (Or.inr (Or.inl rfl))) n z havoid
    have hend : z + n • ((0, 1) : ℤ × ℤ) = (z.1, 4) := by
      apply Prod.ext <;> simp [n] <;> omega
    rwa [hend] at hr
  · have hy' : 4 < z.2 := lt_of_not_ge hy
    let n := (z.2 - 4).toNat
    let P : ℤ × ℤ → Prop := fun w => z.1 = w.1
    have hstep : ∀ w, P w → P (w + (0, -1)) := fun _ hw => by simpa [P] using hw
    have hmem : ∀ w ∈ z :: straightPath (0, -1) n z, P w :=
      forall_mem_straightPath hstep n rfl
    have havoid : ∀ w ∈ z :: straightPath (0, -1) n z, w ∉ [0] := by
      intro w hw hw0
      have hp := hmem w hw
      simp only [List.mem_singleton] at hw0
      subst w
      dsimp [P] at hp
      omega
    have hr := straightPath_reach_origin (step := (0, -1))
      (Or.inr (Or.inr (Or.inr rfl))) n z havoid
    have hend : z + n • ((0, -1) : ℤ × ℤ) = (z.1, 4) := by
      apply Prod.ext <;> simp [n] <;> omega
    rwa [hend] at hr

lemma reach_exterior_origin_of_ne {z : ℤ × ℤ} (hz : z ≠ 0) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) z (4, 4) := by
  obtain ⟨x, hx, h₁⟩ := reach_horizontal_outward_origin z hz
  obtain ⟨y, hy, h₂⟩ := reach_vertical_outward_origin (x, z.2) hx
  have h₃ := reach_horizontal_to_four_origin (x, y) hy
  have h₄ := reach_vertical_to_four_origin (4, y) (by norm_num)
  exact h₁.trans (h₂.trans (h₃.trans h₄))

/-- The singleton centre is an executable certified geometry, not an informal
standing assumption. -/
def diamondCentreGeometry : LoopGeometry 0 where
  circuit := [0]
  enclosed := {0}
  exterior := (4, 4)
  target_mem := by simp
  circuit_subset := by simp
  exterior_not_mem := by norm_num
  exterior_not_circuit := by norm_num
  separates z := by
    simp only [Finset.mem_singleton, List.mem_singleton]
    constructor
    · intro hz
      exact Or.inl hz
    · intro hz
      rcases hz with rfl | hr
      · rfl
      · by_contra hn
        exact hr (reach_exterior_origin_of_ne hn)
  level z hz := by simp
  circuit_ne := by simp

/-- The centre is an eligible exact `±2` child of each explicit parent. -/
lemma centre_child_plus : EssentialChildGeometry diamondCentreGeometry diamondPlusParent := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · change |(2 : ℤ) - 0| = 2
    norm_num
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    rfl

lemma centre_child_minus : EssentialChildGeometry diamondCentreGeometry diamondMinusParent := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · change |(-2 : ℤ) - 0| = 2
    norm_num
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    rfl

lemma internalBoundary_of_adjacent_not_mem {z w : ℤ × ℤ}
    (hz : z ∈ diamond 3) (hw : w ∉ diamond 3) (hzw : ColoringAdjacent z w) :
    (⟨z, hz⟩ : DiamondDomain) ∈ internalBoundary (diamond 3) := by
  rw [mem_internalBoundary]
  rcases hzw with h | h | h | h
  · exact Or.inl (by simpa [h] using hw)
  · apply Or.inr (Or.inr (Or.inl ?_))
    have heq : west z = w := by
      apply Prod.ext <;> simp [west, east, Prod.ext_iff] at h ⊢ <;> omega
    simpa [heq] using hw
  · exact Or.inr (Or.inl (by simpa [h] using hw))
  · apply Or.inr (Or.inr (Or.inr ?_))
    have heq : south z = w := by
      apply Prod.ext <;> simp [south, north, Prod.ext_iff] at h ⊢ <;> omega
    simpa [heq] using hw

/-- Extend any adaptive finite colouring by the alternating colouring outside
its actual frozen square-lattice model. -/
noncomputable def diamondGlobalColor (c : DiamondAdaptiveFiber) :
    ℤ × ℤ → ZMod 3 := fun z =>
  if hz : z ∈ diamond 3 then c.1.1 ⟨z, hz⟩ else diamondOutside z

lemma diamondGlobalColor_proper (c : DiamondAdaptiveFiber) :
    IsProperColoring (diamondGlobalColor c) := by
  rw [isProperColoring_iff_adjacent]
  intro z w hzw
  by_cases hz : z ∈ diamond 3
  · by_cases hw : w ∈ diamond 3
    · simpa [diamondGlobalColor, hz, hw] using c.1.2.1 ⟨z, hz⟩ ⟨w, hw⟩ hzw
    · have hb := c.1.2.2 ⟨z, hz⟩ (internalBoundary_of_adjacent_not_mem hz hw hzw)
      simp only [diamondGlobalColor, dif_pos hz, dif_neg hw]
      rw [hb]
      exact diamondOutside_ne_of_adjacent hzw
  · by_cases hw : w ∈ diamond 3
    · have hb := c.1.2.2 ⟨w, hw⟩
        (internalBoundary_of_adjacent_not_mem hw hz (coloringAdjacent_symm hzw))
      simp only [diamondGlobalColor, dif_neg hz, dif_pos hw]
      rw [hb]
      exact diamondOutside_ne_of_adjacent hzw
    · simpa [diamondGlobalColor, hz, hw] using diamondOutside_ne_of_adjacent hzw

@[simp] lemma diamondGlobalColor_origin (c : DiamondAdaptiveFiber) :
    diamondGlobalColor c 0 = c.1.1 diamondOrigin := by
  have hz : (0 : ℤ × ℤ) ∈ diamond 3 := by norm_num [mem_diamond]
  change (if h : (0 : ℤ × ℤ) ∈ diamond 3 then
    c.1.1 (⟨0, h⟩ : DiamondDomain) else diamondOutside 0) = _
  rw [dif_pos hz]
  rfl

/-- The centre anchor determined by the actual nonzero centre colour. -/
def diamondAnchor (c : DiamondAdaptiveFiber) : ℤ :=
  if c.1.1 diamondOrigin = 1 then -2 else 2

lemma anchor_abs_aux {a : ZMod 3} (ha : a ≠ 0) :
    |(if a = 1 then (-2 : ℤ) else 2)| = 2 := by
  revert a
  decide

lemma anchor_cast_aux {a : ZMod 3} (ha : a ≠ 0) :
    (((if a = 1 then (-2 : ℤ) else 2) : ℤ) : ZMod 3) = a := by
  revert a
  decide

lemma diamondAnchor_abs (c : DiamondAdaptiveFiber) :
    |diamondAnchor c| = 2 := anchor_abs_aux c.2.2

lemma diamondAnchor_cast (c : DiamondAdaptiveFiber) :
    ((diamondAnchor c : ℤ) : ZMod 3) = diamondGlobalColor c 0 := by
  rw [diamondGlobalColor_origin]
  exact anchor_cast_aux c.2.2

/-- The full actual unit-step lift of an adaptive finite configuration. -/
noncomputable def diamondHeight (c : DiamondAdaptiveFiber) : ℤ × ℤ → ℤ :=
  lift (diamondGlobalColor c) (diamondAnchor c)

lemma diamondHeight_isHeight (c : DiamondAdaptiveFiber) :
    IsHeight (diamondHeight c) :=
  lift_isHeight _ (diamondGlobalColor_proper c) _

lemma diamondHeight_zero (c : DiamondAdaptiveFiber) :
    diamondHeight c 0 = diamondAnchor c := lift_origin _ _

lemma diamondHeight_color (c : DiamondAdaptiveFiber) (z : ℤ × ℤ) :
    ((diamondHeight c z : ℤ) : ZMod 3) = diamondGlobalColor c z :=
  lift_color _ (diamondGlobalColor_proper c) _ (diamondAnchor_cast c) z

lemma coloringAdjacent_zero_of_mem_unitCross {z : ℤ × ℤ}
    (hz : z ∈ unitCross) : ColoringAdjacent 0 z := by
  simp only [unitCross, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · apply Or.inr (Or.inl ?_)
    norm_num [east]
  · exact Or.inr (Or.inr (Or.inl rfl))
  · apply Or.inr (Or.inr (Or.inr ?_))
    norm_num [north]

lemma inner_diamond_cases {z : ℤ × ℤ} (hz : z ∈ diamond 2) :
    z = 0 ∨ z ∈ unitCross ∨ z ∈ diamondCircuit := by
  rcases z with ⟨x, y⟩
  rw [mem_diamond] at hz
  rcases hz with ⟨⟨hxl, hxu, hyl, hyu⟩, hxy⟩
  interval_cases x <;> interval_cases y <;>
    norm_num [unitCross, diamondCircuit, mem_diamond] at *

lemma abs_two_cases {a : ℤ} (h : |a| = 2) : a = 2 ∨ a = -2 := by
  by_cases ha : 0 ≤ a
  · left
    rwa [abs_of_nonneg ha] at h
  · right
    rw [abs_of_neg (lt_of_not_ge ha)] at h
    omega

lemma height_cross_ne_abs_two (c : DiamondAdaptiveFiber) {z : ℤ × ℤ}
    (hz : z ∈ unitCross) : |diamondHeight c z| ≠ 2 := by
  have hs := lift_step_of_adjacent (diamondGlobalColor c)
    (diamondGlobalColor_proper c) (diamondAnchor c)
    (coloringAdjacent_zero_of_mem_unitCross hz)
  change diamondHeight c z - diamondHeight c 0 =
    colorIncrement (diamondGlobalColor c 0) (diamondGlobalColor c z) at hs
  rw [diamondHeight_zero] at hs
  have hi := colorIncrement_abs (diamondGlobalColor c 0) (diamondGlobalColor c z)
  rw [← hs] at hi
  have hi' : diamondHeight c z - diamondAnchor c = 1 ∨
      diamondHeight c z - diamondAnchor c = -1 := abs_one_cases hi
  intro htwo
  have ha' := abs_two_cases (diamondAnchor_abs c)
  have ht' := abs_two_cases htwo
  omega
lemma exists_diamond_two_step {z : ℤ × ℤ} (hz : z ∈ diamondCircuit) :
    ∃ a ∈ unitCross,
      LatticeAdjacentFrom 0 [a, z] ∧ pathEnd 0 [a, z] = z := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(0, -1), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(0, 1), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(-1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(-1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩
  · exact ⟨(-1, 0), by norm_num [unitCross], by
      norm_num [LatticeAdjacentFrom, ColoringAdjacent, east, north], rfl⟩

lemma diamondGlobalColor_circuit (c : DiamondAdaptiveFiber) {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : diamondGlobalColor c z = 0 := by
  simp only [diamondCircuit, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hb := c.2.1.2.1 (v := ⟨(0, -2), by norm_num [mem_diamond]⟩)
      (w := ⟨(0, -3), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inr (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(1, -1), by norm_num [mem_diamond]⟩)
      (w := ⟨(1, -2), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inr (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb : c.1.1 diamondOuterEast = 0 := diamondFiber_circuit_value c
    simpa [diamondGlobalColor, diamondOuterEast, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(1, 1), by norm_num [mem_diamond]⟩)
      (w := ⟨(1, 2), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inl (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(0, 2), by norm_num [mem_diamond]⟩)
      (w := ⟨(0, 3), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inl (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(-1, 1), by norm_num [mem_diamond]⟩)
      (w := ⟨(-1, 2), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inl (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(-2, 0), by norm_num [mem_diamond]⟩)
      (w := ⟨(-3, 0), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inl (by norm_num [east])))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb
  · have hb := c.2.1.2.1 (v := ⟨(-1, -1), by norm_num [mem_diamond]⟩)
      (w := ⟨(-1, -2), by norm_num [mem_diamond]⟩)
      (Or.inr (Or.inr (Or.inr (by norm_num [north]))))
      (by norm_num [mem_diamondRegion, mem_diamond])
      (by norm_num [mem_diamondRegion, mem_diamond])
    simpa [diamondGlobalColor, mem_diamond] using hb

lemma path_eq_neg_anchor_aux {a b d : ZMod 3}
    (ha : a ≠ 0) (hab : a ≠ b) (hbd : b ≠ d) (hd : d = 0) :
    colorIncrement a b + colorIncrement b d = -(if a = 1 then -2 else 2) := by
  subst d
  revert a b
  decide

lemma diamondGlobal_path_value (c : DiamondAdaptiveFiber) {a z : ℤ × ℤ}
    (ha : a ∈ unitCross) (hz : z ∈ diamondCircuit) (haz : ColoringAdjacent a z) :
    pathHeightFrom (diamondGlobalColor c) 0 [a, z] = -diamondAnchor c := by
  have hab := (isProperColoring_iff_adjacent _).mp (diamondGlobalColor_proper c) 0 a
    (coloringAdjacent_zero_of_mem_unitCross ha)
  have hbd := (isProperColoring_iff_adjacent _).mp (diamondGlobalColor_proper c) a z haz
  have hz0 := diamondGlobalColor_circuit c
    (show z ∈ diamondCircuit by
      -- retain the original list membership despite the case split above
      assumption)
  have h0 : diamondGlobalColor c 0 ≠ 0 := by
    rw [diamondGlobalColor_origin]
    exact c.2.2
  simp only [pathHeightFrom, add_zero, hz0, diamondGlobalColor_origin,
    diamondAnchor]
  have hbd0 : diamondGlobalColor c a ≠ 0 := by rwa [hz0] at hbd
  exact path_eq_neg_anchor_aux h0 hab hbd0 rfl

lemma diamondHeight_circuit (c : DiamondAdaptiveFiber) {z : ℤ × ℤ}
    (hz : z ∈ diamondCircuit) : diamondHeight c z = 0 := by
  obtain ⟨a, ha, hp, hend⟩ := exists_diamond_two_step hz
  have hl := lift_pathHeightFrom (diamondGlobalColor c)
    (diamondGlobalColor_proper c) (diamondAnchor c) 0 [a, z] hp
  rw [hend, diamondGlobal_path_value c ha hz hp.2.1] at hl
  change diamondHeight c z - diamondHeight c 0 = -diamondAnchor c at hl
  rw [diamondHeight_zero] at hl
  omega

/-- Every adaptive configuration has an exact level-zero parent. -/
def diamondParent (c : DiamondAdaptiveFiber) : EssentialLoopDatum (diamondHeight c) 0 where
  certificate := diamondParentGeometry.recertify (diamondHeight c) (by
    intro z hz
    rw [diamondHeight_circuit c hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    exact diamondHeight_circuit c hz

@[simp] lemma diamondParent_enclosed (c : DiamondAdaptiveFiber) :
    (diamondParent c).certificate.enclosed = diamond 2 := rfl

lemma centre_child (c : DiamondAdaptiveFiber) :
    EssentialChildGeometry diamondCentreGeometry (diamondParent c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [diamondCentreGeometry, Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · change |diamondHeight c 0 - (diamondParent c).height| = 2
    rw [diamondHeight_zero]
    change |diamondAnchor c - 0| = 2
    simpa using diamondAnchor_abs c
  · intro z hz
    simp only [diamondCentreGeometry, List.mem_singleton] at hz
    subst z
    rfl

lemma diamondFiberReflection_apply_mem (c : DiamondAdaptiveFiber)
    {v : DiamondDomain} (hv : v ∈ diamondRegion) :
    (diamondFiberReflection c).1.1 v = -c.1.1 v := by
  change (levelReflectedColoring c.2.1).1 v = -c.1.1 v
  rw [levelReflectedColoring_apply_of_mem c.2.1 hv]
  ring

lemma diamondFiberReflection_apply_not_mem (c : DiamondAdaptiveFiber)
    {v : DiamondDomain} (hv : v ∉ diamondRegion) :
    (diamondFiberReflection c).1.1 v = c.1.1 v := by
  change (levelReflectedColoring c.2.1).1 v = c.1.1 v
  exact levelReflectedColoring_apply_of_not_mem c.2.1 hv

/-- The finite reflection is the same regional negation after extension to a
proper full-plane colouring. -/
lemma diamondGlobalColor_reflected (c : DiamondAdaptiveFiber) :
    diamondGlobalColor (diamondFiberReflection c) =
      regionLevelReflect (diamond 2) 0 (diamondGlobalColor c) := by
  funext z
  by_cases hz3 : z ∈ diamond 3
  · let v : DiamondDomain := ⟨z, hz3⟩
    by_cases hz2 : z ∈ diamond 2
    · have hv : v ∈ diamondRegion := mem_diamondRegion.mpr hz2
      calc
        diamondGlobalColor (diamondFiberReflection c) z =
            (diamondFiberReflection c).1.1 v := by
              simp [diamondGlobalColor, hz3, v]
        _ = -c.1.1 v := diamondFiberReflection_apply_mem c hv
        _ = 2 * 0 - c.1.1 v := by ring
        _ = regionLevelReflect (diamond 2) 0 (diamondGlobalColor c) z := by
              rw [regionLevelReflect_of_mem hz2]
              simp [diamondGlobalColor, hz3, v]
    · have hv : v ∉ diamondRegion := by simpa [v] using hz2
      calc
        diamondGlobalColor (diamondFiberReflection c) z =
            (diamondFiberReflection c).1.1 v := by
              simp [diamondGlobalColor, hz3, v]
        _ = c.1.1 v := diamondFiberReflection_apply_not_mem c hv
        _ = regionLevelReflect (diamond 2) 0 (diamondGlobalColor c) z := by
              rw [regionLevelReflect_of_not_mem hz2]
              simp [diamondGlobalColor, hz3, v]
  · have hz2 : z ∉ diamond 2 := fun hz =>
      hz3 (diamond_mono (by omega : 2 ≤ 3) hz)
    simp [diamondGlobalColor, hz3, hz2, regionLevelReflect]

lemma anchor_reflect_aux {a : ZMod 3} (ha : a ≠ 0) :
    (if -a = 1 then (-2 : ℤ) else 2) = -(if a = 1 then -2 else 2) := by
  revert a
  decide

lemma diamondAnchor_reflection (c : DiamondAdaptiveFiber) :
    diamondAnchor (diamondFiberReflection c) = -diamondAnchor c := by
  have hr := diamondFiberReflection_apply_mem c diamondOrigin_mem
  unfold diamondAnchor
  rw [hr]
  exact anchor_reflect_aux c.2.2

/-- The actual anchored lifts obey the exact Ray--Spinka regional reflection. -/
theorem diamondHeight_reflected (c : DiamondAdaptiveFiber) :
    diamondHeight (diamondFiberReflection c) =
      reflectHeightWithin (diamond 2) 0 (diamondHeight c) := by
  apply height_ext_of_mod_three (diamondHeight_isHeight _)
    (isHeight_reflectHeightWithin (diamondParent c) (diamondHeight_isHeight c))
  · intro z
    rw [diamondHeight_color]
    change diamondGlobalColor (diamondFiberReflection c) z =
      ((reflectHeightWithin (diamond 2) 0 (diamondHeight c) z : ℤ) : ZMod 3)
    rw [diamondGlobalColor_reflected]
    have hg : diamondGlobalColor c = fun z => ((diamondHeight c z : ℤ) : ZMod 3) := by
      funext w
      exact (diamondHeight_color c w).symm
    rw [hg]
    exact (congrFun (cast_reflectHeightWithin (diamond 2) 0 (diamondHeight c)) z).symm
  · have hz : (0 : ℤ × ℤ) ∈ diamond 2 := by norm_num [mem_diamond]
    change diamondHeight (diamondFiberReflection c) 0 =
      reflectHeightWithin (diamond 2) 0 (diamondHeight c) 0
    rw [diamondHeight_zero, diamondAnchor_reflection, reflectHeightWithin_of_mem hz]
    rw [diamondHeight_zero c]
    ring

lemma diamondHeight_eq_zero_of_abs_two (c : DiamondAdaptiveFiber) {z : ℤ × ℤ}
    (hz : z ∈ diamond 2) (habs : |diamondHeight c z| = 2) : z = 0 := by
  rcases inner_diamond_cases hz with rfl | hc | hc
  · rfl
  · exact (height_cross_ne_abs_two c hc habs).elim
  · rw [diamondHeight_circuit c hc] at habs
    norm_num at habs

lemma avoiding_zero_step_symm {z w : ℤ × ℤ} (h : AvoidingColoringStep [0] z w) :
    AvoidingColoringStep [0] w z := by
  exact ⟨coloringAdjacent_symm h.1, h.2.2, h.2.1⟩

lemma reach_origin_symm {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep [0]) z w) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) w z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.head (avoiding_zero_step_symm hbc) ih

/-- Any certified circuit contained in the singleton origin encloses exactly
the origin.  Its own exterior anchor is reached using the explicit
origin-avoiding paths above. -/
lemma enclosed_singleton_of_circuit_origin (δ : LoopGeometry 0)
    (hzero : (0 : ℤ × ℤ) ∈ δ.circuit)
    (hall : ∀ z ∈ δ.circuit, z = 0) : δ.enclosed = {0} := by
  have hconvert : ∀ {z w : ℤ × ℤ},
      Relation.ReflTransGen (AvoidingColoringStep [0]) z w →
      Relation.ReflTransGen (AvoidingColoringStep δ.circuit) z w := by
    intro z w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
        apply ih.tail
        refine ⟨hbc.1, ?_, ?_⟩
        · intro hz
          exact hbc.2.1 (by simpa using hall _ hz)
        · intro hw
          exact hbc.2.2 (by simpa using hall _ hw)
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨δ.target_mem, ?_⟩
  intro z hz
  by_contra hn
  have hnr := ((δ.separates z).mp hz).resolve_left (by
    intro hzc
    exact hn (hall z hzc))
  apply hnr
  have hex : δ.exterior ≠ 0 := by
    intro he
    apply δ.exterior_not_circuit
    rw [he]
    exact hzero
  have h₁ := hconvert (reach_exterior_origin_of_ne hn)
  have h₂ := hconvert (reach_origin_symm (reach_exterior_origin_of_ne hex))
  exact h₁.trans h₂

lemma eligible_circuit_origin (c : DiamondAdaptiveFiber) (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (diamondParent c)) :
    (0 : ℤ × ℤ) ∈ δ.circuit ∧ ∀ z ∈ δ.circuit, z = 0 := by
  have hall : ∀ z ∈ δ.circuit, z = 0 := by
    intro z hz
    apply diamondHeight_eq_zero_of_abs_two c (hδ.1 (δ.circuit_subset z hz))
    have htwo := hδ.2.1
    rw [show (diamondParent c).height = 0 from rfl, sub_zero,
      ← hδ.2.2 z hz] at htwo
    exact htwo
  let z := δ.circuit.head δ.circuit_ne
  have hz : z = 0 := hall z (List.head_mem δ.circuit_ne)
  refine ⟨?_, hall⟩
  have hmem := List.head_mem δ.circuit_ne
  change δ.circuit.head δ.circuit_ne = 0 at hz
  rw [hz] at hmem
  exact hmem

lemma eligible_enclosed_singleton (c : DiamondAdaptiveFiber) (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (diamondParent c)) : δ.enclosed = {0} := by
  obtain ⟨hzero, hall⟩ := eligible_circuit_origin c δ hδ
  exact enclosed_singleton_of_circuit_origin δ hzero hall

lemma eligible_circuitHeight_anchor (c : DiamondAdaptiveFiber) (δ : LoopGeometry 0)
    (hδ : EssentialChildGeometry δ (diamondParent c)) :
    LoopGeometry.circuitHeight δ (diamondHeight c) = diamondAnchor c := by
  obtain ⟨hzero, hall⟩ := eligible_circuit_origin c δ hδ
  let z := δ.circuit.head δ.circuit_ne
  have hzmem : z ∈ δ.circuit := List.head_mem δ.circuit_ne
  have hz : z = 0 := hall z hzmem
  have hlevel := hδ.2.2 z hzmem
  change diamondHeight c z = LoopGeometry.circuitHeight δ (diamondHeight c) at hlevel
  rw [hz, diamondHeight_zero] at hlevel
  exact hlevel.symm

/-- The remaining nesting input is proved on this exact certified subclass. -/
theorem diamondAllEligibleChildrenNested (c : DiamondAdaptiveFiber) :
    AllEligibleChildrenNested (diamondParent c) := by
  intro γ δ hγ hδ
  rw [eligible_enclosed_singleton c γ hγ, eligible_enclosed_singleton c δ hδ]
  exact Or.inl subset_rfl

lemma exists_genuineSelected_singleton (c : DiamondAdaptiveFiber) :
    ∃ γ : LoopGeometry 0,
      genuineOutermostEssentialGeometry? (diamondParent c) = some γ ∧ γ.enclosed = {0} := by
  cases hnext : genuineOutermostEssentialGeometry? (diamondParent c) with
  | none =>
      have hno := (genuineOutermostEssentialGeometry?_none_iff (diamondParent c)).mp hnext
      exact (hno diamondCentreGeometry (centre_child c)).elim
  | some γ =>
      have he := genuineOutermostEssentialGeometry?_eligible hnext
      exact ⟨γ, rfl, eligible_enclosed_singleton c γ he⟩

/-- The actual domain-complete genuine one-step history is nonempty and has a
literal singleton child domain. -/
theorem genuineDomainTrace_diamond_one (c : DiamondAdaptiveFiber) :
    genuineDomainTrace 1 (diamondParent c) = [{0}] := by
  obtain ⟨γ, hnext, hdom⟩ := exists_genuineSelected_singleton c
  have ht := genuineEssentialTrace_eq_cons (fuel := 0) hnext
  rw [genuineEssentialTrace_zero] at ht
  unfold genuineDomainTrace
  rw [ht]
  simp [essentialDomains, hdom]

theorem genuineDomainTrace_diamond_reflected (c : DiamondAdaptiveFiber) :
    genuineDomainTrace 1 (diamondParent (diamondFiberReflection c)) =
      genuineDomainTrace 1 (diamondParent c) := by
  rw [genuineDomainTrace_diamond_one, genuineDomainTrace_diamond_one]

/-- The genuine stopped one-step history on the adaptive sample space. -/
def diamondGenuineHistory (B : Finset (ℤ × ℤ)) (c : DiamondAdaptiveFiber) :
    EssentialHistory B where
  domains := genuineDomainTrace 1 (diamondParent c)
  nested := genuineDomainTrace_nested 1 (diamondParent c)

lemma diamondGenuineHistory_reflected (B : Finset (ℤ × ℤ))
    (c : DiamondAdaptiveFiber) :
    diamondGenuineHistory B (diamondFiberReflection c) = diamondGenuineHistory B c := by
  apply EssentialHistory.ext
  exact genuineDomainTrace_diamond_reflected c

lemma diamondGlobalColor_east (c : DiamondAdaptiveFiber) :
    diamondGlobalColor c diamondEast.1 = c.1.1 diamondEast := by
  change (if h : (1, 0) ∈ diamond 3 then
    c.1.1 (⟨(1, 0), h⟩ : DiamondDomain) else diamondOutside (1, 0)) = _
  rw [dif_pos (by norm_num [mem_diamond])]
  rfl

lemma diamondGlobalColor_outerEast (c : DiamondAdaptiveFiber) :
    diamondGlobalColor c diamondOuterEast.1 = c.1.1 diamondOuterEast := by
  change (if h : (2, 0) ∈ diamond 3 then
    c.1.1 (⟨(2, 0), h⟩ : DiamondDomain) else diamondOutside (2, 0)) = _
  rw [dif_pos (by norm_num [mem_diamond])]
  rfl

lemma diamondFiber_path_value (c : DiamondAdaptiveFiber) :
    pathHeightFrom c.1.1 diamondOrigin [diamondEast, diamondOuterEast] =
      -diamondAnchor c := by
  have ha : (diamondEast.1 : ℤ × ℤ) ∈ unitCross := by
    norm_num [diamondEast, unitCross]
  have hz : (diamondOuterEast.1 : ℤ × ℤ) ∈ diamondCircuit := by
    norm_num [diamondOuterEast, diamondCircuit]
  have haz : ColoringAdjacent diamondEast.1 diamondOuterEast.1 := diamond_adj_east_outer
  have hp := diamondGlobal_path_value c ha hz haz
  simp only [pathHeightFrom, add_zero] at hp
  rw [diamondGlobalColor_origin, diamondGlobalColor_east, diamondGlobalColor_outerEast] at hp
  simpa only [pathHeightFrom, add_zero] using hp

lemma genuineHead_height_anchor (c : DiamondAdaptiveFiber)
    {child : EssentialLoopDatum (diamondHeight c) 0}
    {tail : List (EssentialLoopDatum (diamondHeight c) 0)}
    (htrace : genuineEssentialTrace 1 (diamondParent c) = child :: tail) :
    child.height = diamondAnchor c := by
  obtain ⟨γ, hnext, hdom⟩ := exists_genuineSelected_singleton c
  have ht := genuineEssentialTrace_eq_cons (fuel := 0) hnext
  rw [ht] at htrace
  simp only [List.cons.injEq] at htrace
  obtain ⟨hchild, _⟩ := htrace
  subst child
  exact eligible_circuitHeight_anchor c γ
    (genuineOutermostEssentialGeometry?_eligible hnext)

/-- The next genuine essential increment sign is the opposite of the
centre-to-parent-circuit path sign whose uniform average was computed above. -/
lemma genuineHead_essentialSign_eq_not_pathSign (c : DiamondAdaptiveFiber)
    {child : EssentialLoopDatum (diamondHeight c) 0}
    {tail : List (EssentialLoopDatum (diamondHeight c) 0)}
    (htrace : genuineEssentialTrace 1 (diamondParent c) = child :: tail) :
    essentialIncrementSign (diamondParent c) child =
      !pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1 := by
  have hh := genuineHead_height_anchor c htrace
  unfold essentialIncrementSign pathHeightSign
  change decide (0 < child.height - (diamondParent c).height) =
    !if 0 < pathHeightFrom c.1.1 diamondOrigin [diamondEast, diamondOuterEast]
      then true else false
  rw [hh, diamondFiber_path_value]
  change decide (0 < diamondAnchor c - 0) = _
  by_cases ha : 0 < diamondAnchor c
  · simp [ha, ha.le]
  · have hnneg : diamondAnchor c < 0 := by
      have hc := abs_two_cases (diamondAnchor_abs c)
      omega
    simp [ha, hnneg]

/-- Exact pairing form for a sign-flipping involution which preserves a
history.  This is used only with the concrete square-lattice involution above. -/
theorem expect_history_mul_sign_of_equiv {α H : Type*} [Fintype α] [Nonempty α]
    (e : α ≃ α) (history : α → H) (sign : α → Bool)
    (hh : ∀ c, history (e c) = history c) (hs : ∀ c, sign (e c) = !sign c)
    (G : H → ℝ) (F : Bool → ℝ) :
    (𝔼 c, G (history c) * F (sign c)) =
      (𝔼 c, G (history c)) * ((F false + F true) / 2) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  let A := ∑ c, G (history c) * F (sign c)
  let A' := ∑ c, G (history c) * F (!(sign c))
  have hAA' : A = A' := by
    have h := Fintype.sum_equiv e
      (fun c => G (history (e c)) * F (sign (e c)))
      (fun c => G (history c) * F (sign c)) (fun _ => rfl)
    simp only [hh, hs] at h
    exact h.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' = (F false + F true) * ∑ c, G (history c) := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ c, (G (history c) * F (sign c) + G (history c) * F (!(sign c)))) =
          ∑ c, G (history c) * (F false + F true) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using (Finset.sum_mul Finset.univ
          (fun c => G (history c)) (F false + F true)).symm
  have hs' : A = ((F false + F true) / 2) * ∑ c, G (history c) := by
    nlinarith
  change A / Fintype.card α =
    ((∑ c, G (history c)) / Fintype.card α) * ((F false + F true) / 2)
  rw [hs']
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  field_simp

/-- Conditional on the genuine stopped one-step adaptive history, the next
actual `±2` centre-to-circuit increment sign is independent and fair. -/
theorem diamondAdaptive_genuine_history_factorization (B : Finset (ℤ × ℤ))
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 c : DiamondAdaptiveFiber,
      G (diamondGenuineHistory B c) *
        F (pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1)) =
      (𝔼 c : DiamondAdaptiveFiber, G (diamondGenuineHistory B c)) *
        ((F false + F true) / 2) := by
  exact expect_history_mul_sign_of_equiv diamondFiberReflection
    (diamondGenuineHistory B)
    (fun c => pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1)
    (diamondGenuineHistory_reflected B) diamondFiber_path_sign_reflected G F

end

end SquareIce.RaySpinka
