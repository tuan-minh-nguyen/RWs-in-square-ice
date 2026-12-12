import SquareIce.RaySpinka.Estimates.RepeatedOuterLoss

set_option warningAsError true
set_option maxHeartbeats 400000

/-!
# Paths and colour increments on the square lattice

We compute height differences along nearest-neighbour paths.
For paths avoiding the origin, we prove that any two nonzero
vertices are connected.
-/

namespace SquareIce.RaySpinka
open SquareIce FiniteColoringModel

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

lemma evenVertex_of_adjacent_mem_unitCross {v w : ℤ × ℤ}
    (h : ColoringAdjacent v w) (hv : v ∈ unitCross) : EvenVertex w := by
  have hn : ¬ EvenVertex v := not_evenVertex_of_mem_unitCross hv
  have hp := evenVertex_iff_not_of_adjacent h
  by_contra hnw
  exact hn (hp.mpr hnw)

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

lemma not_mem_diamond_of_radius_lt {n : ℕ} {z : ℤ × ℤ}
    (hr : n < z.1.natAbs + z.2.natAbs) : z ∉ diamond n := by
  exact fun hz => (Nat.not_lt.mpr ((mem_diamond_iff_radius).mp hz)) hr

lemma abs_abs_add_one_sub (x : ℤ) : |(|x + 1| - |x|)| = 1 := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg (by omega : 0 ≤ x + 1), abs_of_nonneg hx]
    norm_num
  · rw [abs_of_nonpos (by omega : x + 1 ≤ 0), abs_of_nonpos (by omega : x ≤ 0)]
    norm_num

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

lemma abs_two_color_path {a b d : ZMod 3}
    (ha : a ≠ 0) (hab : a ≠ b) (hbd : b ≠ d) (hd : d = 0) :
    |colorIncrement a b + colorIncrement b d| = 2 := by
  subst d
  revert a b
  decide

lemma anchor_abs_aux {a : ZMod 3} (ha : a ≠ 0) :
    |(if a = 1 then (-2 : ℤ) else 2)| = 2 := by
  revert a
  decide

lemma anchor_cast_aux {a : ZMod 3} (ha : a ≠ 0) :
    (((if a = 1 then (-2 : ℤ) else 2) : ℤ) : ZMod 3) = a := by
  revert a
  decide

lemma path_eq_neg_anchor_aux {a b d : ZMod 3}
    (ha : a ≠ 0) (hab : a ≠ b) (hbd : b ≠ d) (hd : d = 0) :
    colorIncrement a b + colorIncrement b d = -(if a = 1 then -2 else 2) := by
  subst d
  revert a b
  decide

lemma anchor_reflect_aux {a : ZMod 3} (ha : a ≠ 0) :
    (if -a = 1 then (-2 : ℤ) else 2) = -(if a = 1 then -2 else 2) := by
  revert a
  decide

lemma abs_two_cases {a : ℤ} (h : |a| = 2) : a = 2 ∨ a = -2 :=
  (abs_eq (by decide : (0 : ℤ) ≤ 2)).mp h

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
    (n : ℕ) (v : ℤ × ℤ) {C : List (ℤ × ℤ)}
    (havoid : ∀ w ∈ v :: straightPath step n v, w ∉ C) :
    Relation.ReflTransGen (AvoidingColoringStep C) v (v + n • step) := by
  rw [← pathEnd_straightPath step n v]
  exact reflTransGen_of_latticePath (latticeAdjacentFrom_straightPath hs n v) C havoid

lemma straightPath_reach_origin {step : ℤ × ℤ} (hs : UnitDisplacement step)
    (n : ℕ) (v : ℤ × ℤ)
    (havoid : ∀ w ∈ v :: straightPath step n v, w ∉ [0]) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) v (v + n • step) :=
  straightPath_reach hs n v havoid

lemma avoiding_zero_step_symm {z w : ℤ × ℤ} (h : AvoidingColoringStep [0] z w) :
    AvoidingColoringStep [0] w z := by
  exact ⟨coloringAdjacent_symm h.1, h.2.2, h.2.1⟩

lemma reach_origin_symm {z w : ℤ × ℤ}
    (h : Relation.ReflTransGen (AvoidingColoringStep [0]) z w) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) w z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih => exact Relation.ReflTransGen.head (avoiding_zero_step_symm hbc) ih

/-- We connect two nonzero vertices outside the diamond of radius zero. -/
lemma reach_avoiding_origin {z w : ℤ × ℤ} (hz : z ≠ 0) (hw : w ≠ 0) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) z w := by
  have path {u : ℤ × ℤ} (hu : u ≠ 0) :
      Relation.ReflTransGen (AvoidingColoringStep [0]) u (1, 1) := by
    have hout : u ∉ diamond 0 := by
      intro he
      apply hu
      rw [mem_diamond] at he
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    have h := reach_repeated_exterior_of_not_mem_diamond hout
    have he : AvoidingColoringStep [0] = AvoidingColoringStep (repeatedCircuit 0) := by
      funext x y
      simp [AvoidingColoringStep, latticeRadius, Prod.ext_iff]
    rw [he]
    exact h
  exact (path hz).trans (reach_origin_symm (path hw))

lemma reach_exterior_origin_of_ne {z : ℤ × ℤ} (hz : z ≠ 0) :
    Relation.ReflTransGen (AvoidingColoringStep [0]) z (4, 4) :=
  reach_avoiding_origin hz (by decide)

/-- A certified circuit supported at the origin encloses only the origin. -/
lemma enclosed_singleton_of_circuit_origin (δ : LoopGeometry 0)
    (hzero : (0 : ℤ × ℤ) ∈ δ.circuit)
    (hall : ∀ z ∈ δ.circuit, z = 0) : δ.enclosed = {0} := by
  have hext : δ.exterior ≠ 0 := by
    intro he
    exact δ.exterior_not_circuit (he.symm ▸ hzero)
  have he : AvoidingColoringStep δ.circuit = AvoidingColoringStep [0] := by
    have hmem (x : ℤ × ℤ) : x ∈ δ.circuit ↔ x = 0 :=
      ⟨hall x, fun hx => hx.symm ▸ hzero⟩
    funext x y
    simp only [AvoidingColoringStep, hmem, List.mem_singleton]
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨δ.target_mem, ?_⟩
  intro z hz
  by_contra hn
  have hnr := ((δ.separates z).mp hz).resolve_left (fun hzc => hn (hall z hzc))
  rw [he] at hnr
  exact hnr (reach_avoiding_origin hn hext)

end SquareIce.RaySpinka
