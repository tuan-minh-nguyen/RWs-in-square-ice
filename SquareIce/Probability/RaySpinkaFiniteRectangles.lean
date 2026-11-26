import SquareIce.Probability.RaySpinkaFinitePlanarBridge

/-!
# Rectangle client for the corrected finite planar bridge

For every nonnegative integer pair `X,Y`, the client proves that the closed
lattice rectangle `[0,X] × [0,Y]` is finite and simply connected in the exact
graph-theoretic sense of the main theorem.  The colouring induced by the
nontrivial height `h(x,y)=x+y` is then shown curl-free on that rectangle.
No finite configuration enumeration is used.
-/

namespace SquareIce.RaySpinkaFiniteRectangles

open SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

private abbrev Pt := ℤ × ℤ

private def sp {S : Set Pt} (v : Pt) (hv : v ∈ S) : S := ⟨v, hv⟩

private theorem horizontalReach_east {S : Set Pt} (y x : ℤ) (n : ℕ)
    (h : ∀ k ≤ n, (x + (k : ℤ), y) ∈ S) :
    (latticeGraph.induce S).Reachable
      (sp (x, y) (by simpa using h 0 (by omega)))
      (sp (x + (n : ℤ), y) (h n (by omega))) := by
  induction n with
  | zero =>
      simpa using (SimpleGraph.Reachable.refl
        (sp (x, y) (by simpa using h 0 (by omega))))
  | succ n ih =>
      apply (ih (fun k hk => h k (by omega))).trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x + (n : ℤ), y) (x + ((n + 1 : ℕ) : ℤ), y)
      apply Or.inl
      apply Prod.ext <;> simp [east]
      omega

private theorem horizontalReach {S : Set Pt} (y x z : ℤ)
    (h : ∀ t : ℤ, min x z ≤ t → t ≤ max x z → (t, y) ∈ S) :
    (latticeGraph.induce S).Reachable (sp (x, y) (h x (min_le_left _ _) (le_max_left _ _)))
      (sp (z, y) (h z (min_le_right _ _) (le_max_right _ _))) := by
  rcases le_total x z with hxz | hzx
  · let n := (z - x).toNat
    have hn : (n : ℤ) = z - x := Int.toNat_of_nonneg (by omega)
    have hh := horizontalReach_east y x n (fun k hk => h (x + (k : ℤ))
      (by simp only [min_eq_left hxz, max_eq_right hxz]; omega)
      (by simp only [min_eq_left hxz, max_eq_right hxz]; omega))
    convert hh using 1 <;> simp [sp, n, hn]
  · let n := (x - z).toNat
    have hn : (n : ℤ) = x - z := Int.toNat_of_nonneg (by omega)
    have hh := (horizontalReach_east y z n (fun k hk => h (z + (k : ℤ))
      (by simp only [min_eq_right hzx, max_eq_left hzx]; omega)
      (by simp only [min_eq_right hzx, max_eq_left hzx]; omega))).symm
    convert hh using 1 <;> simp [sp, n, hn]

private theorem verticalReach_north {S : Set Pt} (x y : ℤ) (n : ℕ)
    (h : ∀ k ≤ n, (x, y + (k : ℤ)) ∈ S) :
    (latticeGraph.induce S).Reachable
      (sp (x, y) (by simpa using h 0 (by omega)))
      (sp (x, y + (n : ℤ)) (h n (by omega))) := by
  induction n with
  | zero =>
      simpa using (SimpleGraph.Reachable.refl
        (sp (x, y) (by simpa using h 0 (by omega))))
  | succ n ih =>
      apply (ih (fun k hk => h k (by omega))).trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x, y + (n : ℤ)) (x, y + ((n + 1 : ℕ) : ℤ))
      apply Or.inr
      apply Or.inr
      apply Or.inl
      apply Prod.ext <;> simp [north]
      omega

private theorem verticalReach {S : Set Pt} (x y z : ℤ)
    (h : ∀ t : ℤ, min y z ≤ t → t ≤ max y z → (x, t) ∈ S) :
    (latticeGraph.induce S).Reachable (sp (x, y) (h y (min_le_left _ _) (le_max_left _ _)))
      (sp (x, z) (h z (min_le_right _ _) (le_max_right _ _))) := by
  rcases le_total y z with hyz | hzy
  · let n := (z - y).toNat
    have hn : (n : ℤ) = z - y := Int.toNat_of_nonneg (by omega)
    have hh := verticalReach_north x y n (fun k hk => h (y + (k : ℤ))
      (by simp only [min_eq_left hyz, max_eq_right hyz]; omega)
      (by simp only [min_eq_left hyz, max_eq_right hyz]; omega))
    convert hh using 1 <;> simp [sp, n, hn]
  · let n := (y - z).toNat
    have hn : (n : ℤ) = y - z := Int.toNat_of_nonneg (by omega)
    have hh := (verticalReach_north x z n (fun k hk => h (z + (k : ℤ))
      (by simp only [min_eq_right hzy, max_eq_left hzy]; omega)
      (by simp only [min_eq_right hzy, max_eq_left hzy]; omega))).symm
    convert hh using 1 <;> simp [sp, n, hn]

/-- A nonempty closed coordinate rectangle in the square lattice. -/
def Rectangle (X Y : ℤ) : Set Pt := Set.Icc (0, 0) (X, Y)

private theorem rectangle_mem {X Y x y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hx : 0 ≤ x) (hxX : x ≤ X) (hy : 0 ≤ y) (hyY : y ≤ Y) :
    (x, y) ∈ Rectangle X Y := by
  exact ⟨by simpa [Prod.le_def] using And.intro hx hy,
    by simpa [Prod.le_def] using And.intro hxX hyY⟩

private theorem rectangle_mem_iff {X Y x y : ℤ} :
    (x, y) ∈ Rectangle X Y ↔ (0 ≤ x ∧ x ≤ X) ∧ (0 ≤ y ∧ y ≤ Y) := by
  simp only [Rectangle, Set.mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
  constructor <;> rintro ⟨⟨hx, hy⟩, hxX, hyY⟩ <;> exact ⟨⟨hx, hxX⟩, hy, hyY⟩

private theorem rectangle_preconnected {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (latticeGraph.induce (Rectangle X Y)).Preconnected := by
  intro u v
  let a : Rectangle X Y := ⟨(0, 0), rectangle_mem hX hY (by omega) (by omega) (by omega) (by omega)⟩
  have hu : (latticeGraph.induce (Rectangle X Y)).Reachable u a := by
    rcases u with ⟨u, hu⟩
    rcases u with ⟨x, y⟩
    rw [rectangle_mem_iff] at hu
    have hh := horizontalReach (S := Rectangle X Y) y x 0 (fun t htl htu =>
      rectangle_mem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hv := verticalReach (S := Rectangle X Y) 0 y 0 (fun t htl htu =>
      rectangle_mem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact hh.trans hv
  have hv : (latticeGraph.induce (Rectangle X Y)).Reachable v a := by
    rcases v with ⟨v, hvD⟩
    rcases v with ⟨x, y⟩
    rw [rectangle_mem_iff] at hvD
    have hh := horizontalReach (S := Rectangle X Y) y x 0 (fun t htl htu =>
      rectangle_mem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    have hv := verticalReach (S := Rectangle X Y) 0 y 0 (fun t htl htu =>
      rectangle_mem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    exact hh.trans hv
  exact hu.trans hv.symm

private theorem rectangle_complement_preconnected {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    (latticeGraph.induce (Rectangle X Y)ᶜ).Preconnected := by
  let a : ↥((Rectangle X Y)ᶜ) :=
    ⟨(X + 1, Y + 1), by
      simp only [Set.mem_compl_iff, rectangle_mem_iff]
      push_neg
      omega⟩
  intro u v
  have to_a : ∀ u : ↥((Rectangle X Y)ᶜ), (latticeGraph.induce (Rectangle X Y)ᶜ).Reachable u a := by
    rintro ⟨⟨x, y⟩, hu⟩
    simp only [Set.mem_compl_iff, rectangle_mem_iff] at hu
    push_neg at hu
    by_cases hy : y < 0 ∨ Y < y
    · have hh := horizontalReach (S := (Rectangle X Y)ᶜ) y x (X + 1) (fun t _ _ => by
        simp only [Set.mem_compl_iff, rectangle_mem_iff]
        push_neg
        intro ht hy0
        omega)
      have hv := verticalReach (S := (Rectangle X Y)ᶜ) (X + 1) y (Y + 1) (fun t _ _ => by
        simp only [Set.mem_compl_iff, rectangle_mem_iff]
        push_neg
        intro ht hy0
        omega)
      exact hh.trans hv
    · have hx : x < 0 ∨ X < x := by
        by_contra hn
        push_neg at hn
        have hy0 : 0 ≤ y := by omega
        have hyY : y ≤ Y := by omega
        have hbad := hu hn hy0
        omega
      have hv := verticalReach (S := (Rectangle X Y)ᶜ) x y (Y + 1) (fun t _ _ => by
        simp only [Set.mem_compl_iff, rectangle_mem_iff]
        push_neg
        intro ht hy0
        omega)
      have hh := horizontalReach (S := (Rectangle X Y)ᶜ) (Y + 1) x (X + 1) (fun t _ _ => by
        simp only [Set.mem_compl_iff, rectangle_mem_iff]
        push_neg
        intro ht hy0
        omega)
      exact hv.trans hh
  exact (to_a u).trans (to_a v).symm

/-- Every nonempty coordinate rectangle satisfies the literal finite-domain
input predicate. -/
theorem rectangle_isFiniteSimplyConnected {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    IsFiniteSimplyConnected (Rectangle X Y) := by
  refine ⟨Set.finite_Icc _ _, ?_, ?_⟩
  · letI : Nonempty (Rectangle X Y) :=
      ⟨⟨(0, 0), rectangle_mem hX hY (by omega) (by omega) (by omega) (by omega)⟩⟩
    exact SimpleGraph.Connected.mk (rectangle_preconnected hX hY)
  · letI : Nonempty ↥((Rectangle X Y)ᶜ) :=
      ⟨⟨(X + 1, Y + 1), by
        simp only [Set.mem_compl_iff, rectangle_mem_iff]
        push_neg
        omega⟩⟩
    exact SimpleGraph.Connected.mk (rectangle_complement_preconnected hX hY)

/-- The proper colouring induced by the nonconstant-on-edges height `x+y`. -/
def coordinateColoring {X Y : ℤ} : Rectangle X Y → ZMod 3 :=
  fun v => (((v : Pt).1 + (v : Pt).2 : ℤ) : ZMod 3)

theorem coordinateColoring_isProper {X Y : ℤ} :
    IsProperColoringOn (Rectangle X Y) coordinateColoring := by
  have hfull : IsHeight (fun v : Pt => v.1 + v.2) := by
    intro v
    constructor <;> simp [east, north]
  apply heightOn_isProperColoringOn (h := fun v : Rectangle X Y => (v : Pt).1 + (v : Pt).2)
  intro u v huv
  exact (isHeight_iff_adjacent (fun v : Pt => v.1 + v.2)).mp hfull (u : Pt) (v : Pt) huv

/-- The main theorem at every finite coordinate rectangle and at the genuinely
nonalternating-in-time height colouring `x+y` (every adjacent height differs
by one). -/
theorem coordinateColoring_curlFree {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ColorCurlFreeOn (Rectangle X Y) coordinateColoring :=
  SquareIce.RaySpinkaGeneralHeight.colorCurlFreeOn_of_isFiniteSimplyConnected
    (rectangle_isFiniteSimplyConnected hX hY) coordinateColoring
    coordinateColoring_isProper

/-- The explicit two-by-two-vertices instance: a nontrivial elementary square. -/
example : ColorCurlFreeOn (Rectangle 1 1) coordinateColoring :=
  coordinateColoring_curlFree (by norm_num) (by norm_num)

end SquareIce.RaySpinkaFiniteRectangles
