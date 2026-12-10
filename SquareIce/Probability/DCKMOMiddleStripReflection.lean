import SquareIce.Probability.DCKMOBridge

/-!
# Reflection exchanging the two middle rows

On an even-height flat rectangle the reflection in its middle row
preserves the boundary and the uniform signed law. Passing to the
strip limit exchanges the bottom and top slit events used in
DCKMO (3.14), DOI 10.4171/JEMS/1436.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open GeneratedApplication

/-- Reflection exchanging rows zero and `t`. -/
def reflectStripRows (t : ℤ) (x : Lattice) : Lattice := (x.1, t - x.2)

@[simp] theorem reflectStripRows_reflectStripRows (t : ℤ) (x : Lattice) :
    reflectStripRows t (reflectStripRows t x) = x := by
  exact Prod.ext rfl (sub_sub_cancel t x.2)

theorem reflectStripRows_adj (t : ℤ) (x y : Lattice) :
    ColoringAdjacent (reflectStripRows t x) (reflectStripRows t y) ↔ ColoringAdjacent x y := by
  simp only [ColoringAdjacent, reflectStripRows, east, north, Prod.ext_iff]
  omega

private def reflectStripRowsHom (t : ℤ) : latticeGraph →g latticeGraph :=
  ⟨reflectStripRows t, fun h => (reflectStripRows_adj t _ _).mpr h⟩

/-- The row reflection preserves every rectangle in the same strip. -/
def reflectRectangleRows (l r : ℤ) (m : ℕ) : stripRectangle l r m ≃ stripRectangle l r m := by
  let f (x : stripRectangle l r m) : stripRectangle l r m :=
    ⟨reflectStripRows m x.1, x.2.1, by
      have hx : 0 ≤ x.1.2 ∧ x.1.2 ≤ (m : ℤ) := x.2.2
      change 0 ≤ (m : ℤ) - x.1.2 ∧ (m : ℤ) - x.1.2 ≤ (m : ℤ)
      omega⟩
  refine ⟨f, f, fun x => ?_, fun x => ?_⟩ <;> exact Subtype.ext (reflectStripRows_reflectStripRows m x.1)

private theorem reflectRectangleRows_boundary {l r : ℤ} {m : ℕ} (x : stripRectangle l r m) :
    x ∈ (flatExactStripBoundary l r m).B ↔
      reflectRectangleRows l r m x ∈ (flatExactStripBoundary l r m).B := by
  change ((x.1.2 = 0 ∨ x.1.2 = (m : ℤ)) ∨ x.1.1 = l ∨ x.1.1 = r) ↔
    (((m : ℤ) - x.1.2 = 0 ∨ (m : ℤ) - x.1.2 = (m : ℤ)) ∨ x.1.1 = l ∨ x.1.1 = r)
  omega

private theorem reflectStripRows_height {m : ℕ} (hme : Even (m : ℤ)) (x : Lattice) :
    flatFaceHeight x = flatFaceHeight (reflectStripRows m x) := by
  change (x.1 + x.2) % 2 = (x.1 + ((m : ℤ) - x.2)) % 2
  have := Int.even_iff.mp hme
  omega

private noncomputable def reflectFlatRectangleHeights {m : ℕ} {l r : ℤ}
    (hm : 0 < m) (hme : Even (m : ℤ)) :
    heightsWithTrace (flatExactStripBoundary l r m).B (flatExactStripBoundary l r m).ξ ≃
      heightsWithTrace (flatExactStripBoundary l r m).B (flatExactStripBoundary l r m).ξ := by
  let X := flatExactStripBoundary l r m
  let e := reflectRectangleRows l r m
  let f := stripExactBoundaryEquivSigned hm X
  have hpar (x : stripRectangle l r m) : EvenVertex x.1 ↔ EvenVertex (e x).1 := by
    change Even (x.1.1 + x.1.2) ↔ Even (x.1.1 + ((m : ℤ) - x.1.2))
    rw [Int.even_iff, Int.even_iff]
    change flatFaceHeight x.1 = 0 ↔ flatFaceHeight (reflectStripRows m x.1) = 0
    rw [reflectStripRows_height hme x.1]
  exact f.trans ((signedHomTransport e X X (fun x y => (reflectStripRows_adj m x.1 y.1).symm) hpar
    reflectRectangleRows_boundary (fun x => reflectStripRows_height hme x.1)).trans f.symm)

private theorem reflectFlatRectangleHeights_apply {m : ℕ} {l r : ℤ}
    (hm : 0 < m) (hme : Even (m : ℤ))
    (g : heightsWithTrace (flatExactStripBoundary l r m).B (flatExactStripBoundary l r m).ξ)
    (x : stripRectangle l r m) :
    (reflectFlatRectangleHeights hm hme g).1 x = g.1 (reflectRectangleRows l r m x) := rfl

private theorem flatStrip_reference_probability_reflect_rows_window {m : ℕ} (hm : 0 < m) (hme : Even (m : ℤ))
    {l r L R : ℤ} (hl : L ≤ l) (hr : r ≤ R) (P : (stripRectangle l r m → ℤ) → Prop) :
    let μ : Measure (StripHeights (flatStripReference m)) := referenceStripProbability
      (flatStripReference_isHeight m) (flatStripReference_parity m) (flatStripReference_bound m) L R
    μ.real {g | P (restrictToStripRectangle g.1)} =
      μ.real {g | P (restrictToStripRectangle g.1 ∘ reflectRectangleRows l r m)} := by
  intro μ
  let D := heightsWithTrace (flatExactStripBoundary L R m).B (flatExactStripBoundary L R m).ξ
  let i := Set.inclusion (stripRectangle_subset m hl hr)
  let e := reflectFlatRectangleHeights (l := L) (r := R) hm hme
  let ρ := reflectRectangleRows l r m
  have he (g : D) : g.1 ∘ i = (e g).1 ∘ i ∘ ρ := by
    funext x
    change g.1 (i x) = (e g).1 (i (ρ x))
    rw [reflectFlatRectangleHeights_apply]
    exact congrArg g.1 (Subtype.ext (reflectStripRows_reflectStripRows m x.1)).symm
  rw [referenceStripProbability_window (flatStripReference_isHeight m) (flatStripReference_parity m)
      (flatStripReference_bound m) hl hr P,
    referenceStripProbability_window (flatStripReference_isHeight m) (flatStripReference_parity m)
      (flatStripReference_bound m) hl hr (fun g => P (g ∘ ρ))]
  let E : {g : D // P (g.1 ∘ i)} ≃ {g : D // P (g.1 ∘ i ∘ ρ)} :=
    e.subtypeEquiv (fun g => by rw [he g])
  change (Nat.card {g : D // P (g.1 ∘ i)} : ℝ) / Nat.card D =
    (Nat.card {g : D // P (g.1 ∘ i ∘ ρ)} : ℝ) / Nat.card D
  rw [Nat.card_congr E]

/-- Row reflection preserves local event probabilities under the flat
strip limit when the height of the strip is even. -/
theorem flatStrip_limit_reflect_rows_window {m : ℕ} (hm : 0 < m) (hme : Even (m : ℤ))
    {ν : ProbabilityMeasure (StripHeights (flatStripReference m))} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight m)
      (flatStripReference_parity m) (flatStripReference_bound m)
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {l r : ℤ} (hlr : l ≤ r) (P : (stripRectangle l r m → ℤ) → Prop) :
    let μ : Measure (StripHeights (flatStripReference m)) := ν
    μ.real {g | P (restrictToStripRectangle g.1)} =
      μ.real {g | P (restrictToStripRectangle g.1 ∘ reflectRectangleRows l r m)} := by
  intro μ
  have hL : Tendsto (fun j : ℕ => -(j : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht (P : (stripRectangle l r m → ℤ) → Prop) := referenceStripProbability_tendsto_window_of_rows
    (flatStripReference_isHeight m) (flatStripReference_parity m) (flatStripReference_bound m)
    hφ hν (flatStripReference_isHeight m) (flatStripReference_parity m) (fun _ _ => rfl) _ _ hL hR hlr P
  apply tendsto_nhds_unique_of_eventuallyEq (ht P) (ht (fun g => P (g ∘ reflectRectangleRows l r m)))
  filter_upwards [eventually_ge_atTop (l.natAbs + r.natAbs)] with j hj
  exact flatStrip_reference_probability_reflect_rows_window hm hme (by omega) (by omega) P

/-- Reflect a clipped crossing and reverse its orientation so that it
again starts at the bottom. -/
def ClippedStripCrossing.reflectRows {n : ℕ} (p : ClippedStripCrossing n) : ClippedStripCrossing n where
  start := reflectStripRowsHom n p.finish
  finish := reflectStripRowsHom n p.start
  walk := p.walk.reverse.map (reflectStripRowsHom n)
  start_row := by change (n : ℤ) - p.finish.2 = 0; rw [p.finish_row, sub_self]
  finish_row := by change (n : ℤ) - p.start.2 = (n : ℤ); rw [p.start_row, sub_zero]
  isPath := p.isPath.reverse.map (fun x y h => by
    change reflectStripRows n x = reflectStripRows n y at h
    have he := congrArg (reflectStripRows n) h
    simpa only [reflectStripRows_reflectStripRows] using he)
  rows x hx := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Walk.support_reverse, List.mem_reverse] at hy
    have := p.rows y hy
    change 0 ≤ (n : ℤ) - y.2 ∧ (n : ℤ) - y.2 ≤ (n : ℤ)
    omega
  bottom x hx h := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Walk.support_reverse, List.mem_reverse] at hy
    change (n : ℤ) - y.2 = 0 at h
    exact congrArg (reflectStripRows n) (p.top y hy (by omega))
  top x hx h := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Walk.support_reverse, List.mem_reverse] at hy
    change (n : ℤ) - y.2 = (n : ℤ) at h
    exact congrArg (reflectStripRows n) (p.bottom y hy (by omega))

theorem mem_reflectRows_support {n : ℕ} (p : ClippedStripCrossing n) (x : Lattice) :
    x ∈ p.reflectRows.walk.support ↔ ∃ y ∈ p.walk.support, reflectStripRows n y = x := by
  change x ∈ (p.walk.reverse.map (reflectStripRowsHom n)).support ↔ _
  rw [Walk.support_map, List.mem_map]
  simp only [Walk.support_reverse, List.mem_reverse]
  rfl

end SquareIce.RaySpinka.DCKMOBoundaryPushing
