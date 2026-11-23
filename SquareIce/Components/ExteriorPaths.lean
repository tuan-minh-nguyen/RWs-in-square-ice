import SquareIce.Components.Core

/-!
# Explicit exterior paths on the full face lattice

This module removes finite exterior connectivity as an unproved input for a
bounded component: after deleting faces in a finite coordinate box, every face
can be joined to the north-east exterior anchor by explicit axis-aligned paths.
-/

open Classical
namespace SquareIce

lemma zeroStep_symm {a : FaceOneForm} (ha : EdgeSkew a) {u v : ℤ × ℤ}
    (huv : ZeroStep a u v) : ZeroStep a v u := by
  refine ⟨adjacent_symm huv.1, ?_⟩
  rw [ha huv.1, huv.2, neg_zero]

lemma zeroConnected_symm {a : FaceOneForm} (ha : EdgeSkew a) {u v : ℤ × ℤ}
    (huv : ZeroConnected a u v) : ZeroConnected a v u := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | @tail w z hzw hstep ih =>
      exact Relation.ReflTransGen.head (zeroStep_symm ha hstep) ih

/-- Transport a `ℤ`-indexed chain of zero steps to a zero-connected path. -/
lemma zeroConnected_int_map {a : FaceOneForm} (ha : EdgeSkew a)
    (f : ℤ → ℤ × ℤ) (hf : ∀ n, ZeroStep a (f n) (f (n + 1)))
    (m n : ℤ) : ZeroConnected a (f m) (f (m + n)) := by
  induction n using Int.induction_on with
  | zero =>
      simp only [add_zero]
      exact Relation.ReflTransGen.refl
  | succ n ih =>
      have hs := hf (m + (n : ℤ))
      rw [show m + (n : ℤ) + 1 = m + ((n : ℤ) + 1) by omega] at hs
      exact ih.tail hs
  | pred n ih =>
      have hs := zeroStep_symm ha (hf (m + (-(n : ℤ) - 1)))
      rw [show m + (-(n : ℤ) - 1) + 1 = m + (-(n : ℤ)) by omega] at hs
      have hi : ZeroConnected a (f m) (f (m + (-(n : ℤ)))) := ih
      exact hi.tail hs

/-- The integer faces in a closed coordinate box. -/
noncomputable def boxFaces (R : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)) ×ˢ (Finset.Icc (-(R : ℤ)) (R : ℤ))

/-- Strictly outside the coordinate box in at least one coordinate. -/
def OutsideBox (R : ℕ) (z : ℤ × ℤ) : Prop :=
  (R : ℤ) < |z.1| ∨ (R : ℤ) < |z.2|

lemma outsideBox_of_not_mem {R : ℕ} {z : ℤ × ℤ}
    (hz : z ∉ boxFaces R) : OutsideBox R z := by
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hz
  rw [OutsideBox]
  by_contra hn
  push_neg at hn
  have h1 : -(R : ℤ) ≤ z.1 ∧ z.1 ≤ (R : ℤ) := by
    have := hn.1
    rw [abs_le] at this
    exact this
  have h2 : -(R : ℤ) ≤ z.2 ∧ z.2 ≤ (R : ℤ) := by
    have := hn.2
    rw [abs_le] at this
    exact this
  exact hz ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

lemma not_mem_box_of_outside {R : ℕ} {z : ℤ × ℤ}
    (hz : OutsideBox R z) : z ∉ boxFaces R := by
  intro hmem
  have hout := outsideBox_of_not_mem (R := R) (z := z)
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hmem
  have h1 : |z.1| ≤ (R : ℤ) := (abs_le).mpr ⟨hmem.1.1, hmem.1.2⟩
  have h2 : |z.2| ≤ (R : ℤ) := (abs_le).mpr ⟨hmem.2.1, hmem.2.2⟩
  rcases hz with hz | hz <;> omega

/-- A component contained in a coordinate box. -/
def ContainedInBox (R : ℕ) (C : Set (ℤ × ℤ)) : Prop :=
  ∀ z, z ∈ C → |z.1| ≤ (R : ℤ) ∧ |z.2| ≤ (R : ℤ)

lemma not_mem_of_outside_of_contained {R : ℕ} {C : Set (ℤ × ℤ)}
    (hC : ContainedInBox R C) {z : ℤ × ℤ} (hz : OutsideBox R z) : z ∉ C := by
  intro hzC
  obtain ⟨h1, h2⟩ := hC z hzC
  rcases hz with hz | hz <;> omega

lemma componentForm_eq_zero_of_outside {R : ℕ} {s : ℤ}
    {sigma : ℤ × ℤ → ℤ} {C : Set (ℤ × ℤ)}
    (hC : ContainedInBox R C) {u v : ℤ × ℤ}
    (hu : OutsideBox R u) (hv : OutsideBox R v) :
    componentForm s sigma C u v = 0 := by
  have huC := not_mem_of_outside_of_contained hC hu
  have hvC := not_mem_of_outside_of_contained hC hv
  by_cases hEu : EvenFace u
  · simp [componentForm, hEu, hvC]
  · by_cases hEv : EvenFace v
    · simp [componentForm, hEu, hEv, huC]
    · simp [componentForm, hEu, hEv]

lemma horizontal_zeroStep_of_outside {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C) {y : ℤ}
    (hy : (R : ℤ) < |y|) (x : ℤ) :
    ZeroStep (componentForm s sigma C) (x, y) (x + 1, y) := by
  refine ⟨Or.inl (by ext <;> simp), ?_⟩
  apply componentForm_eq_zero_of_outside hC
  · exact Or.inr hy
  · exact Or.inr hy

lemma vertical_zeroStep_of_outside {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C) {x : ℤ}
    (hx : (R : ℤ) < |x|) (y : ℤ) :
    ZeroStep (componentForm s sigma C) (x, y) (x, y + 1) := by
  refine ⟨Or.inr (Or.inr (Or.inl (by ext <;> simp))), ?_⟩
  apply componentForm_eq_zero_of_outside hC
  · exact Or.inl hx
  · exact Or.inl hx

lemma horizontal_zeroConnected_of_outside {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C) {y : ℤ}
    (hy : (R : ℤ) < |y|) (x n : ℤ) :
    ZeroConnected (componentForm s sigma C) (x, y) (x + n, y) := by
  have hp := zeroConnected_int_map (componentForm_skew s sigma C)
    (fun k : ℤ => (k, y))
    (fun k => horizontal_zeroStep_of_outside hC hy k) x n
  simpa only [Prod.mk.injEq, true_and] using hp

lemma vertical_zeroConnected_of_outside {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C) {x : ℤ}
    (hx : (R : ℤ) < |x|) (y n : ℤ) :
    ZeroConnected (componentForm s sigma C) (x, y) (x, y + n) := by
  have hp := zeroConnected_int_map (componentForm_skew s sigma C)
    (fun k : ℤ => (x, k))
    (fun k => vertical_zeroStep_of_outside hC hx k) y n
  simpa only [Prod.mk.injEq, and_true] using hp

/-- Canonical exterior anchor `(R+1,R+1)`. -/
def exteriorAnchor (R : ℕ) : ℤ × ℤ := ((R : ℤ) + 1, (R : ℤ) + 1)

lemma exteriorAnchor_first (R : ℕ) : (R : ℤ) < |(exteriorAnchor R).1| := by
  rw [exteriorAnchor]
  simp only [Prod.fst]
  rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
  omega

lemma exteriorAnchor_second (R : ℕ) : (R : ℤ) < |(exteriorAnchor R).2| := by
  rw [exteriorAnchor]
  simp only [Prod.snd]
  rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
  omega

/-- Every point outside the box has an explicit three-leg zero-form path to
`exteriorAnchor`: first move vertically if needed, then horizontally outside
the box, then vertically at the anchor's first coordinate. -/
theorem zeroConnected_to_exteriorAnchor {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C)
    {z : ℤ × ℤ} (hz : OutsideBox R z) :
    ZeroConnected (componentForm s sigma C) z (exteriorAnchor R) := by
  let Y : ℤ := if (R : ℤ) < |z.2| then z.2 else (R : ℤ) + 1
  have hY : (R : ℤ) < |Y| := by
    by_cases hy : (R : ℤ) < |z.2|
    · simpa [Y, hy] using hy
    · simp only [Y, if_neg hy]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
  have hfirst : ZeroConnected (componentForm s sigma C) z (z.1, Y) := by
    by_cases hy : (R : ℤ) < |z.2|
    · simp only [Y, if_pos hy]
      exact Relation.ReflTransGen.refl
    · have hx : (R : ℤ) < |z.1| := hz.resolve_right hy
      have hp := vertical_zeroConnected_of_outside (s := s) (sigma := sigma) hC hx z.2 (Y - z.2)
      rw [show z.2 + (Y - z.2) = Y by omega] at hp
      simpa using hp
  have hsecond : ZeroConnected (componentForm s sigma C) (z.1, Y)
      ((R : ℤ) + 1, Y) := by
    have hp := horizontal_zeroConnected_of_outside (s := s) (sigma := sigma) hC hY z.1 ((R : ℤ) + 1 - z.1)
    rw [show z.1 + ((R : ℤ) + 1 - z.1) = (R : ℤ) + 1 by omega] at hp
    exact hp
  have hthird : ZeroConnected (componentForm s sigma C) ((R : ℤ) + 1, Y)
      (exteriorAnchor R) := by
    have hx : (R : ℤ) < |(R : ℤ) + 1| := by
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
    have hp := vertical_zeroConnected_of_outside (s := s) (sigma := sigma) hC hx Y ((R : ℤ) + 1 - Y)
    rw [show Y + ((R : ℤ) + 1 - Y) = (R : ℤ) + 1 by omega] at hp
    exact hp
  exact (hfirst.trans hsecond).trans hthird

/-- A bounded component has the finite exterior geometry used by the primitive
existence theorem. The box is an input here; a separate result derives a box
from any finite set of odd faces. -/
noncomputable def exteriorGeometryOfBox {R : ℕ} {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : ContainedInBox R C) :
    ExteriorGeometry (componentForm s sigma C) where
  excluded := boxFaces R
  anchor := exteriorAnchor R
  path z hz := zeroConnected_to_exteriorAnchor hC (outsideBox_of_not_mem hz)

end SquareIce


namespace SquareIce

/-- An explicit finite-coordinate bound obtained from a finite set. -/
noncomputable def finiteCoordinateBound {C : Set (ℤ × ℤ)} (hC : C.Finite) : ℕ :=
  hC.toFinset.sup (fun z => z.1.natAbs + z.2.natAbs)

lemma containedInBox_finiteCoordinateBound {C : Set (ℤ × ℤ)} (hC : C.Finite) :
    ContainedInBox (finiteCoordinateBound hC) C := by
  intro z hz
  have hzle : z.1.natAbs + z.2.natAbs ≤ finiteCoordinateBound hC := by
    apply Finset.le_sup (f := fun w : ℤ × ℤ => w.1.natAbs + w.2.natAbs)
    exact (hC.mem_toFinset).2 hz
  have hzle' : ((z.1.natAbs + z.2.natAbs : ℕ) : ℤ) ≤ (finiteCoordinateBound hC : ℤ) := by
    exact_mod_cast hzle
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  constructor <;> omega

/-- Finite support of the odd component is sufficient: no separate exterior
path geometry is required on the full square lattice. -/
noncomputable def exteriorGeometryOfFinite {s : ℤ} {sigma : ℤ × ℤ → ℤ}
    {C : Set (ℤ × ℤ)} (hC : C.Finite) : ExteriorGeometry (componentForm s sigma C) :=
  exteriorGeometryOfBox (containedInBox_finiteCoordinateBound hC)

end SquareIce
