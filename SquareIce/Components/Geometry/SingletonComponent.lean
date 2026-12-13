import SquareIce.Components.Geometry.DualFill

/-!
# Exact fill and radius lemmas for a singleton actual component

The geometry is determined by `complementComponent h seed = {seed}`.  The
zero-even model is not needed: every nearest-neighbour path avoiding `seed`
has zero component form.  Consequently the dual fill has no holes and its
radius is one.  We also record the strict radius lower bound supplied by a
second distinct component point.
-/

open scoped BigOperators ENNReal
open Classical

namespace SquareIce
namespace ComponentBandBridge
namespace SingletonComponent

open Components

noncomputable section

variable {h : ℤ × ℤ → ℤ} {seed : ℤ × ℤ}

lemma zeroStep_of_ne (hcomp : complementComponent h seed = {seed})
    {u v : ℤ × ℤ} (huv : Adjacent u v) (hu : u ≠ seed) (hv : v ≠ seed) :
    ZeroStep (componentForm 1 (evenSpin h) (complementComponent h seed)) u v := by
  exact ⟨huv, by simp [componentForm, hcomp, hu, hv]⟩

lemma zeroConnected_vertical (hcomp : complementComponent h seed = {seed})
    (z : ℤ × ℤ) (hx : z.1 ≠ seed.1) (Y : ℤ) :
    ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed))
      z (z.1, Y) := by
  have hstep (k : ℤ) :
      ZeroStep (componentForm 1 (evenSpin h) (complementComponent h seed))
        (z.1, k) (z.1, k + 1) := by
    exact zeroStep_of_ne hcomp (Or.inr (Or.inr (Or.inl (by ext <;> simp))))
      (fun e => hx (by have he := congrArg Prod.fst e; exact he)) (fun e => hx (by have he := congrArg Prod.fst e; exact he))
  have hp := zeroConnected_int_map
    (componentForm_skew 1 (evenSpin h) (complementComponent h seed))
    (fun k : ℤ => (z.1, k)) hstep z.2 (Y - z.2)
  rw [show z.2 + (Y - z.2) = Y by omega] at hp
  simpa using hp

/-- Every face other than the singleton can escape to the canonical exterior
anchor using only zero-form edges. -/
theorem zeroConnected_to_exteriorAnchor (hcomp : complementComponent h seed = {seed})
    (hC : (complementComponent h seed).Finite) {z : ℤ × ℤ} (hz : z ≠ seed) :
    ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
  let R := finiteCoordinateBound hC
  let Y : ℤ := (R : ℤ) + 1
  have escape (w : ℤ × ℤ) (hw : w.1 ≠ seed.1) :
      ZeroConnected (componentForm 1 (evenSpin h) (complementComponent h seed)) w
        (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor := by
    have hout : OutsideBox R (w.1, Y) := by
      apply Or.inr
      dsimp [Y]
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (R : ℤ) + 1)]
      omega
    exact (zeroConnected_vertical hcomp w hw Y).trans
      (_root_.SquareIce.zeroConnected_to_exteriorAnchor
        (containedInBox_finiteCoordinateBound hC) hout)
  by_cases hx : z.1 = seed.1
  · let z' : ℤ × ℤ := z + (1, 0)
    have hx' : z'.1 ≠ seed.1 := by simp [z', hx]
    have hfirst : ZeroConnected
        (componentForm 1 (evenSpin h) (complementComponent h seed)) z z' := by
      apply Relation.ReflTransGen.tail Relation.ReflTransGen.refl
      exact zeroStep_of_ne hcomp (Or.inl rfl) hz (fun e => hx' (congrArg Prod.fst e))
    exact hfirst.trans (escape z' hx')
  · exact escape z hx

/-- A singleton actual component has no holes in its literal dual fill. -/
theorem dualFill_singleton (hseed : OddFace seed)
    (hcomp : complementComponent h seed = {seed})
    (hC : (complementComponent h seed).Finite) :
    dualFill h seed hC = {seed} := by
  ext z
  constructor
  · intro hz
    have hzs : z = seed := by
      by_contra hn
      exact hz (zeroConnected_to_exteriorAnchor hcomp hC hn)
    simp [hzs]
  · intro hz
    have hzs : z = seed := by simpa using hz
    subst z
    exact complementComponent_subset_dualFill hseed hC
      (seed_mem_complementComponent h seed)

/-- The literal `1 + diam` radius of a singleton component is one. -/
theorem dualRadius_singleton (hseed : OddFace seed)
    (hcomp : complementComponent h seed = {seed})
    (hC : (complementComponent h seed).Finite) :
    dualRadius h seed hC = 1 := by
  simp [dualRadius, planeFill, dualFill_singleton hseed hcomp hC]

/-- A second distinct point in the actual component forces radius strictly
larger than one. -/
theorem one_lt_dualRadius_of_mem_ne (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite) {w : ℤ × ℤ}
    (hw : w ∈ complementComponent h seed) (hne : w ≠ seed) :
    1 < dualRadius h seed hC := by
  have hsfill : seed ∈ dualFill h seed hC :=
    complementComponent_subset_dualFill hseed hC (seed_mem_complementComponent h seed)
  have hwfill : w ∈ dualFill h seed hC :=
    complementComponent_subset_dualFill hseed hC hw
  have hd := dist_le_dualRadius_sub_one hC hsfill hwfill
  rw [dist_integerToPlane] at hd
  have hcoord : w.1 ≠ seed.1 ∨ w.2 ≠ seed.2 := by
    by_contra hn
    push Not at hn
    exact hne (Prod.ext hn.1 hn.2)
  have hdist : (1 : ℝ) ≤ lInfinityDist w seed := by
    unfold lInfinityDist
    rcases hcoord with hx | hy
    · have hi : (1 : ℤ) ≤ |w.1 - seed.1| :=
        Int.one_le_abs (sub_ne_zero.mpr hx)
      have hir : (1 : ℝ) ≤ ((|w.1 - seed.1| : ℤ) : ℝ) := by exact_mod_cast hi
      simpa only [Int.cast_abs] using hir.trans (le_max_left
        (((|w.1 - seed.1| : ℤ) : ℝ)) (((|w.2 - seed.2| : ℤ) : ℝ)))
    · have hi : (1 : ℤ) ≤ |w.2 - seed.2| :=
        Int.one_le_abs (sub_ne_zero.mpr hy)
      have hir : (1 : ℝ) ≤ ((|w.2 - seed.2| : ℤ) : ℝ) := by exact_mod_cast hi
      simpa only [Int.cast_abs] using hir.trans (le_max_right
        (((|w.1 - seed.1| : ℤ) : ℝ)) (((|w.2 - seed.2| : ℤ) : ℝ)))
  linarith

end
end SingletonComponent
end ComponentBandBridge
end SquareIce
