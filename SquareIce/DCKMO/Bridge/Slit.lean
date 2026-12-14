import SquareIce.DCKMO.Bridge.Height
import SquareIce.DCKMO.Slit.Aligned

/-!
# Comparing the reflected bridge boundary with the raised slit

On a horizontal side between the two paths, the reflected height is
below the upper cones from the flat part of the strip boundary. On
the paths it has the flat values. These are the inequalities needed
for the boundary comparison with the slit law.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies
open SimpleGraph

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The faces with flat prescribed values in the aligned slit law. -/
def flatOffAlignedSlit (n : ℕ) (w : ℤ) : Set Lattice :=
  {x | x ∈ stripBoundary n ∧ x.1 ∉ Finset.Icc 0 w}

/-- Faces on the two rows outside the bottom and displaced top slits. -/
def flatOffSlits (n : ℕ) (w i : ℤ) : Set Lattice :=
  {x | (x.2 = 0 ∧ x.1 ∉ Finset.Icc 0 w) ∨ (x.2 = (n : ℤ) ∧ x.1 ∉ Finset.Icc i (i + w))}

/-- A nonnegative reference height for the raised slits can
be chosen so it dominates every value below the upper cones. -/
theorem exists_capped_slit_height (n : ℕ) (w i K : ℤ) (hK : 1 ≤ K) :
    ∃ f : stripFaces n → ℤ, IsHeightOn (stripFaces n) f ∧
      (∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ K) ∧
      stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc i (i + w)) K ∧
      ∀ (x : stripFaces n) (a : ℤ), a ≤ K → (a ≡ x.1.1 + x.1.2 [ZMOD 2]) →
        (∀ y ∈ flatOffSlits n w i,
          a ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|)) →
        a ≤ f x := by
  let B := flatOffSlits n w i
  have hB : B.Nonempty := by
    obtain ⟨x, _, hx⟩ := (Set.infinite_univ : (Set.univ : Set ℤ).Infinite).exists_notMem_finset
      (Finset.Icc 0 w)
    exact ⟨(x, 0), Or.inl ⟨rfl, hx⟩⟩
  have hBXY : B ⊆ stripFaces n := fun _ hx =>
    stripBoundary_subset_stripFaces n (hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
  obtain ⟨f, hf, hfpar, hfix, hfK, hge⟩ := exists_capped_height_ge_of_cones B hB hBXY
    (fun b => flatFaceHeight b.1) K (fun b => (flatFaceHeight_bounds b.1).2.trans hK)
    (fun x => flatFaceHeight_modEq x.1) (fun a b => flatFaceHeight_abs_sub_le a.1 b.1)
  have hflat (x : stripFaces n) : flatFaceHeight x.1 ≤ f x :=
    hge x _ ((flatFaceHeight_bounds x.1).2.trans hK) (flatFaceHeight_modEq x.1)
      (fun b => by
        have h := (abs_le.mp (flatFaceHeight_abs_sub_le x.1 b.1)).2
        omega)
  refine ⟨f, hf, hfpar, fun x => ⟨(flatFaceHeight_bounds x.1).1.trans (hflat x), hfK x⟩, ?_, ?_⟩
  · refine ⟨fun _ => hfK _, ?_, ⟨f, hf, hfpar, fun _ => rfl⟩⟩
    intro x hx
    exact hfix ⟨x.1, hx⟩
  · intro x a ha hp hcone
    exact hge x a ha hp (fun y => hcone y.1 y.2)

/-- The reference height when the two slits are aligned. -/
theorem exists_capped_alignedSlit_height (n : ℕ) (w K : ℤ) (hK : 1 ≤ K) :
    ∃ f : stripFaces n → ℤ, IsHeightOn (stripFaces n) f ∧
      (∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2]) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ K) ∧
      stripRowTrace f ∈ cappedSlitBoundaries n (Finset.Icc 0 w) (Finset.Icc 0 w) K ∧
      ∀ (x : stripFaces n) (a : ℤ), a ≤ K → (a ≡ x.1.1 + x.1.2 [ZMOD 2]) →
        (∀ y ∈ flatOffAlignedSlit n w,
          a ≤ flatFaceHeight y + (|x.1.1 - y.1| + |x.1.2 - y.2|)) →
        a ≤ f x := by
  obtain ⟨f, hf, hp, hcap, hrows, hcone⟩ := exists_capped_slit_height n w 0 K hK
  refine ⟨f, hf, hp, hcap, by simpa only [zero_add] using hrows, ?_⟩
  intro x a ha hpar hx
  refine hcone x a ha hpar (fun y hy => hx y ?_)
  rcases hy with ⟨hy, hyw⟩ | ⟨hy, hyw⟩
  · exact ⟨Or.inl hy, hyw⟩
  · exact ⟨Or.inr hy, by simpa only [zero_add] using hyw⟩

/-- The upper cone inequality for a face between the endpoints on
either row. Points of the flat boundary on the opposite row are
at distance at least the strip height. -/
theorem bridgeHeight_reflected_le_cone_on_alignedSlit {n : ℕ} {w K : ℤ} {a b x y : Lattice}
    {z : Lattice → ℤ} (hKn : K ≤ (n : ℤ)) (hz : 0 ≤ z x)
    (ha : a.2 = x.2) (hb : b.2 = x.2) (hxrow : x ∈ stripBoundary n)
    (hlo : 0 ≤ a.1) (hhi : b.1 ≤ w) (hx : x.1 ∈ Set.Icc a.1 b.1)
    (hy : y ∈ flatOffAlignedSlit n w)
    (hA : K - z x ≤ flatFaceHeight a + (|x.1 - a.1| + |x.2 - a.2|))
    (hB : K - z x ≤ flatFaceHeight b + (|x.1 - b.1| + |x.2 - b.2|)) :
    K - z x ≤ flatFaceHeight y + (|x.1 - y.1| + |x.2 - y.2|) := by
  by_cases hrow : y.2 = x.2
  · exact bridgeHeight_reflected_le_cone_of_same_row ha hb hrow hx hlo hhi
      (fun h => hy.2 (Finset.mem_Icc.mpr h)) hA hB
  have hyrow := hy.1
  change x.2 = 0 ∨ x.2 = (n : ℤ) at hxrow
  change y.2 = 0 ∨ y.2 = (n : ℤ) at hyrow
  have hdist : (n : ℤ) ≤ |x.2 - y.2| := by
    rcases hxrow with hxrow | hxrow <;> rcases hyrow with hyrow | hyrow
    · omega
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
    · omega
  exact (sub_le_self _ hz).trans (hKn.trans (hdist.trans
    (by have := (flatFaceHeight_bounds y).1; have := abs_nonneg (x.1 - y.1); omega)))

end SquareIce.RaySpinka.DCKMOBoundaryPushing
