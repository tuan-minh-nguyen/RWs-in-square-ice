import SquareIce.Probability.RaySpinkaGeneralHeight

/-!
# An infinite-domain counterexample to the planar curl assertion

This is the accepted countermodel from `.ultramath/smwxh6vu6/m1/`. It imports
`RaySpinkaGeneralHeight` rather than redeclaring that module's definitions.
The arbitrary-domain assertion is false; no finite-domain assertion is denied.
-/

namespace SquareIce.RaySpinkaPlanarCounterexample

open SquareIce SquareIce.RaySpinkaGeneralHeight SimpleGraph

/-- The plane with one lattice vertex removed. -/
def puncturedPlane : Set (ℤ × ℤ) := {(0, 0)}ᶜ

/-- A piecewise-defined modification of the linear colouring. -/
def vortexAdjustment (v : ℤ × ℤ) : ℤ :=
  if 0 ≤ v.1 ∧ v.2 < 0 then
    if 0 ≤ v.1 + v.2 then 2 else 1
  else 0

/-- The explicit vortex colouring on the punctured plane. -/
def vortexColoring (v : puncturedPlane) : ZMod 3 :=
  (((v : ℤ × ℤ).1 + (v : ℤ × ℤ).2 + vortexAdjustment v : ℤ) : ZMod 3)

private theorem cast_three_ne_of_small_difference {a b : ℤ}
    (h : b - a = -2 ∨ b - a = -1 ∨ b - a = 1 ∨ b - a = 2) :
    (a : ZMod 3) ≠ (b : ZMod 3) := by
  intro hab
  have hdvd : (3 : ℤ) ∣ b - a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub a b 3).mp hab
  rcases hdvd with ⟨k, hk⟩
  omega

/-- The explicit colouring is proper on every edge avoiding the origin. -/
theorem vortexColoring_isProper :
    IsProperColoringOn puncturedPlane vortexColoring := by
  intro u v huv
  rcases u with ⟨u, hu⟩
  rcases v with ⟨v, hv⟩
  simp only [puncturedPlane, Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
  apply cast_three_ne_of_small_difference
  rcases huv with h | h | h | h
  · change v = east u at h
    subst v
    simp only [vortexAdjustment, east]
    split_ifs <;> norm_num at hu hv ⊢ <;> omega
  · change east v = u at h
    subst u
    simp only [vortexAdjustment, east]
    split_ifs <;> norm_num at hu hv ⊢ <;> omega
  · change v = north u at h
    subst v
    simp [north, Prod.ext_iff] at hu hv
    simp only [vortexAdjustment, north]
    split_ifs <;> norm_num at hu hv ⊢ <;> omega
  · change north v = u at h
    subst u
    simp [north, Prod.ext_iff] at hu hv
    simp only [vortexAdjustment, north]
    split_ifs <;> norm_num at hu hv ⊢ <;> omega

/-- Package a lattice point known to differ from the origin. -/
private def pp (v : ℤ × ℤ) (hv : v ≠ (0, 0)) : puncturedPlane :=
  ⟨v, by simpa [puncturedPlane] using hv⟩

private theorem horizontalReach_east (y x : ℤ) (hy : y ≠ 0) (n : ℕ) :
    (latticeGraph.induce puncturedPlane).Reachable
      (pp (x, y) (by simp [Prod.ext_iff, hy]))
      (pp (x + n, y) (by simp [Prod.ext_iff, hy])) := by
  induction n with
  | zero =>
      simpa using (SimpleGraph.Reachable.refl
        (pp (x, y) (by simp [Prod.ext_iff, hy])))
  | succ n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x + (n : ℤ), y) (x + ((n + 1 : ℕ) : ℤ), y)
      apply Or.inl
      apply Prod.ext <;> simp [east]
      omega

private theorem verticalReach_north (x y : ℤ) (hx : x ≠ 0) (n : ℕ) :
    (latticeGraph.induce puncturedPlane).Reachable
      (pp (x, y) (by simp [Prod.ext_iff, hx]))
      (pp (x, y + n) (by simp [Prod.ext_iff, hx])) := by
  induction n with
  | zero =>
      simpa using (SimpleGraph.Reachable.refl
        (pp (x, y) (by simp [Prod.ext_iff, hx])))
  | succ n ih =>
      apply ih.trans
      apply SimpleGraph.Adj.reachable
      change ColoringAdjacent (x, y + (n : ℤ)) (x, y + ((n + 1 : ℕ) : ℤ))
      apply Or.inr
      apply Or.inr
      apply Or.inl
      apply Prod.ext <;> simp [north]
      omega

private theorem horizontalReach (y x z : ℤ) (hy : y ≠ 0) :
    (latticeGraph.induce puncturedPlane).Reachable
      (pp (x, y) (by simp [Prod.ext_iff, hy]))
      (pp (z, y) (by simp [Prod.ext_iff, hy])) := by
  rcases le_total x z with hxz | hzx
  · let n := (z - x).toNat
    have hn : (n : ℤ) = z - x := Int.toNat_of_nonneg (by omega)
    have h := horizontalReach_east y x hy n
    convert h using 1 <;> simp [pp, n, hn]
  · let n := (x - z).toNat
    have hn : (n : ℤ) = x - z := Int.toNat_of_nonneg (by omega)
    have h := (horizontalReach_east y z hy n).symm
    convert h using 1 <;> simp [pp, n, hn]

private theorem verticalReach (x y z : ℤ) (hx : x ≠ 0) :
    (latticeGraph.induce puncturedPlane).Reachable
      (pp (x, y) (by simp [Prod.ext_iff, hx]))
      (pp (x, z) (by simp [Prod.ext_iff, hx])) := by
  rcases le_total y z with hyz | hzy
  · let n := (z - y).toNat
    have hn : (n : ℤ) = z - y := Int.toNat_of_nonneg (by omega)
    have h := verticalReach_north x y hx n
    convert h using 1 <;> simp [pp, n, hn]
  · let n := (y - z).toNat
    have hn : (n : ℤ) = y - z := Int.toNat_of_nonneg (by omega)
    have h := (verticalReach_north x z hx n).symm
    convert h using 1 <;> simp [pp, n, hn]

/-- A safe height for the horizontal part of a path to the anchor. -/
def detourHeight (v : ℤ × ℤ) : ℤ := if v.1 = 0 then v.2 else 1

private theorem detourHeight_ne_zero {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    detourHeight v ≠ 0 := by
  by_cases hx : v.1 = 0
  · have hy : v.2 ≠ 0 := by
      intro hy
      apply hv
      apply Prod.ext <;> simp [hx, hy]
    simpa [detourHeight, hx] using hy
  · simp [detourHeight, hx]

private theorem reachable_to_anchor (v : ℤ × ℤ) (hv : v ≠ (0, 0)) :
    (latticeGraph.induce puncturedPlane).Reachable
      (pp v hv) (pp (1, 0) (by simp [Prod.ext_iff])) := by
  let s := detourHeight v
  have hs : s ≠ 0 := detourHeight_ne_zero hv
  have hvertical : (latticeGraph.induce puncturedPlane).Reachable
      (pp v hv) (pp (v.1, s) (by simp [Prod.ext_iff, hs])) := by
    by_cases hx : v.1 = 0
    · have heq : v = (v.1, s) := by
        apply Prod.ext
        · rfl
        · simp [s, detourHeight, hx]
      have hpp : pp v hv = pp (v.1, s) (by simp [Prod.ext_iff, hs]) :=
        Subtype.ext heq
      rw [hpp]
    · exact verticalReach v.1 v.2 s hx
  have hhorizontal := horizontalReach s v.1 1 hs
  have hfinal := verticalReach 1 s 0 (by norm_num)
  exact (hvertical.trans hhorizontal).trans hfinal

/-- Every two vertices of the punctured plane are joined by an avoiding path. -/
theorem puncturedPlane_preconnected :
    (latticeGraph.induce puncturedPlane).Preconnected := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  simp only [puncturedPlane, Set.mem_compl_iff, Set.mem_singleton_iff] at hu hv
  have hu' := reachable_to_anchor u hu
  have hv' := reachable_to_anchor v hv
  exact hu'.trans hv'.symm

/-- The punctured plane is nonempty and connected. -/
theorem puncturedPlane_connected :
    (latticeGraph.induce puncturedPlane).Connected := by
  letI : Nonempty puncturedPlane := ⟨pp (1, 0) (by simp [Prod.ext_iff])⟩
  exact SimpleGraph.Connected.mk puncturedPlane_preconnected

/-- Its complement is the singleton at the origin, hence connected. -/
theorem puncturedPlane_complement_connected :
    (latticeGraph.induce puncturedPlaneᶜ).Connected := by
  have hsub : Subsingleton ↥((puncturedPlane : Set (ℤ × ℤ))ᶜ) := by
    constructor
    intro u v
    apply Subtype.ext
    have hu : (u : ℤ × ℤ) = (0, 0) := by
      simpa [puncturedPlane] using u.2
    have hv : (v : ℤ × ℤ) = (0, 0) := by
      simpa [puncturedPlane] using v.2
    exact hu.trans hv.symm
  letI : Subsingleton ↥((puncturedPlane : Set (ℤ × ℤ))ᶜ) := hsub
  letI : Nonempty ↥((puncturedPlane : Set (ℤ × ℤ))ᶜ) :=
    ⟨⟨(0, 0), by simp [puncturedPlane]⟩⟩
  apply SimpleGraph.Connected.mk
  intro u v
  rw [Subsingleton.elim u v]

/-- The full simply-connectedness hypothesis of the requested theorem holds. -/
theorem puncturedPlane_isSimplyConnected :
    RaySpinkaGeneralHeight.IsSimplyConnected puncturedPlane :=
  ⟨puncturedPlane_connected, puncturedPlane_complement_connected⟩

def v10 : puncturedPlane := pp (1, 0) (by simp [Prod.ext_iff])
def v11 : puncturedPlane := pp (1, 1) (by simp [Prod.ext_iff])
def v01 : puncturedPlane := pp (0, 1) (by simp [Prod.ext_iff])
def vn11 : puncturedPlane := pp (-1, 1) (by simp [Prod.ext_iff])
def vn10 : puncturedPlane := pp (-1, 0) (by simp [Prod.ext_iff])
def vn1n1 : puncturedPlane := pp (-1, -1) (by simp [Prod.ext_iff])
def v0n1 : puncturedPlane := pp (0, -1) (by simp [Prod.ext_iff])
def v1n1 : puncturedPlane := pp (1, -1) (by simp [Prod.ext_iff])

/-- The eight-edge boundary of the four faces incident to the deleted origin. -/
def radiusOneWalk : (latticeGraph.induce puncturedPlane).Walk v10 v10 := by
  have h01 : (latticeGraph.induce puncturedPlane).Adj v10 v11 := by
    change ColoringAdjacent (1, 0) (1, 1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h12 : (latticeGraph.induce puncturedPlane).Adj v11 v01 := by
    change ColoringAdjacent (1, 1) (0, 1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h23 : (latticeGraph.induce puncturedPlane).Adj v01 vn11 := by
    change ColoringAdjacent (0, 1) (-1, 1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h34 : (latticeGraph.induce puncturedPlane).Adj vn11 vn10 := by
    change ColoringAdjacent (-1, 1) (-1, 0)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h45 : (latticeGraph.induce puncturedPlane).Adj vn10 vn1n1 := by
    change ColoringAdjacent (-1, 0) (-1, -1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h56 : (latticeGraph.induce puncturedPlane).Adj vn1n1 v0n1 := by
    change ColoringAdjacent (-1, -1) (0, -1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h67 : (latticeGraph.induce puncturedPlane).Adj v0n1 v1n1 := by
    change ColoringAdjacent (0, -1) (1, -1)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  have h70 : (latticeGraph.induce puncturedPlane).Adj v1n1 v10 := by
    change ColoringAdjacent (1, -1) (1, 0)
    norm_num [ColoringAdjacent, east, north, Prod.ext_iff]
  exact .cons h01 (.cons h12 (.cons h23 (.cons h34
    (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))

/-- The signed colour increments are `1,-1,-1,-1,-1,-1,-1,-1`, with sum `-6`. -/
theorem radiusOneWalk_circulation :
    walkIntegral (fun x y : puncturedPlane =>
      colorIncrement (vortexColoring x) (vortexColoring y)) radiusOneWalk = -6 := by
  decide

/-- This proper colouring has nonzero circulation on an actual induced-graph walk. -/
theorem vortexColoring_not_colorCurlFree :
    ¬ ColorCurlFreeOn puncturedPlane vortexColoring := by
  intro h
  have hz := h radiusOneWalk
  rw [radiusOneWalk_circulation] at hz
  norm_num at hz

/-- The complete countermodel as one dependent existential assertion. -/
theorem puncturedPlane_counterexample :
    ∃ D : Set (ℤ × ℤ), ∃ c : D → ZMod 3,
      RaySpinkaGeneralHeight.IsSimplyConnected D ∧
        RaySpinkaGeneralHeight.IsProperColoringOn D c ∧
        ¬ RaySpinkaGeneralHeight.ColorCurlFreeOn D c :=
  ⟨puncturedPlane, vortexColoring, puncturedPlane_isSimplyConnected,
    vortexColoring_isProper, vortexColoring_not_colorCurlFree⟩

/-- The exact arbitrary-domain assertion requested for Ray--Spinka Section 3.1
is false.  All input predicates are those of the general-height module. -/
theorem requested_planar_bridge_is_false :
    ¬ (∀ {D : Set (ℤ × ℤ)}, RaySpinkaGeneralHeight.IsSimplyConnected D →
      ∀ c : D → ZMod 3, RaySpinkaGeneralHeight.IsProperColoringOn D c →
        RaySpinkaGeneralHeight.ColorCurlFreeOn D c) := by
  intro h
  exact vortexColoring_not_colorCurlFree
    (h puncturedPlane_isSimplyConnected vortexColoring vortexColoring_isProper)

end SquareIce.RaySpinkaPlanarCounterexample
