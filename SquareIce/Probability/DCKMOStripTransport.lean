import SquareIce.Probability.DCKMOSlitFKG

/-!
# Symmetries of the strip laws

We transport exact height supports between rectangles under horizontal shifts and reflections. The
flexible finite-volume approximation then transports the weak strip
law, with the same checkerboard parity on the two supports.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open SlitCrossingFamilies

/-- Horizontal translation by an integer. -/
def horizontalShift (d : ℤ) (x : Lattice) : Lattice := (x.1 + d, x.2)

theorem horizontalShift_adj (d : ℤ) (x y : Lattice) :
    ColoringAdjacent (horizontalShift d x) (horizontalShift d y) ↔ ColoringAdjacent x y := by
  simp only [ColoringAdjacent, horizontalShift, east, north, Prod.ext_iff]
  omega

/-- A horizontal translation maps the two rows of a strip to themselves. -/
def horizontalShiftStrip (d : ℤ) {n : ℕ} (x : stripFaces n) : stripFaces n :=
  ⟨horizontalShift d x.1, ⟨Set.mem_univ _, x.2.2⟩⟩

private def stripMotion (rev : Bool) (d : ℤ) : Lattice ≃ Lattice where
  toFun x := if rev then (d - x.1, x.2) else horizontalShift d x
  invFun x := if rev then (d - x.1, x.2) else horizontalShift (-d) x
  left_inv x := by cases rev <;> ext <;> simp [horizontalShift]
  right_inv x := by cases rev <;> ext <;> simp [horizontalShift]

private theorem stripMotion_snd (rev : Bool) (d : ℤ) (x : Lattice) :
    (stripMotion rev d x).2 = x.2 := by cases rev <;> rfl

private theorem stripMotion_symm_snd (rev : Bool) (d : ℤ) (x : Lattice) :
    ((stripMotion rev d).symm x).2 = x.2 := by cases rev <;> rfl

private theorem stripMotion_adj (rev : Bool) (d : ℤ) (x y : Lattice) :
    ColoringAdjacent (stripMotion rev d x) (stripMotion rev d y) ↔ ColoringAdjacent x y := by
  cases rev
  · exact horizontalShift_adj d x y
  · change ColoringAdjacent (d - x.1, x.2) (d - y.1, y.2) ↔ ColoringAdjacent x y
    simp only [ColoringAdjacent, east, north, Prod.ext_iff]
    omega

private theorem stripMotion_parity (rev : Bool) {d : ℤ} (hd : Even d) (x : Lattice) :
    ((stripMotion rev d x).1 + (stripMotion rev d x).2) % 2 = (x.1 + x.2) % 2 := by
  have h := Int.even_iff.mp hd
  cases rev
  · change (x.1 + d + x.2) % 2 = (x.1 + x.2) % 2
    omega
  · change (d - x.1 + x.2) % 2 = (x.1 + x.2) % 2
    omega

private def movedLeft (rev : Bool) (d l r : ℤ) : ℤ := if rev then d - r else l + d
private def movedRight (rev : Bool) (d l r : ℤ) : ℤ := if rev then d - l else r + d

private theorem movedInterval (rev : Bool) (d l r : ℤ) (x : Lattice) :
    (stripMotion rev d x).1 ∈ Set.Icc (movedLeft rev d l r) (movedRight rev d l r) ↔
      x.1 ∈ Set.Icc l r := by
  cases rev
  · change (l + d ≤ x.1 + d ∧ x.1 + d ≤ r + d) ↔ l ≤ x.1 ∧ x.1 ≤ r
    omega
  · change (d - r ≤ d - x.1 ∧ d - x.1 ≤ d - l) ↔ l ≤ x.1 ∧ x.1 ≤ r
    omega

private theorem movedInterval_order (rev : Bool) (d : ℤ) {l r : ℤ} (h : l ≤ r) :
    movedLeft rev d l r ≤ movedRight rev d l r := by
  cases rev <;> simp only [movedLeft, movedRight, Bool.false_eq_true, if_false, if_true] <;> omega

/-- The horizontal motion of a rectangle with both vertical sides included. -/
def motionRectangle (rev : Bool) (d l r : ℤ) (n : ℕ) :
    stripRectangle l r n ≃ stripRectangle (movedLeft rev d l r) (movedRight rev d l r) n :=
  (stripMotion rev d).subtypeEquiv (fun x => by
    change x.1 ∈ Set.Icc l r ∧ x.2 ∈ Set.Icc (0 : ℤ) (n : ℤ) ↔
      (stripMotion rev d x).1 ∈ Set.Icc (movedLeft rev d l r) (movedRight rev d l r) ∧
        (stripMotion rev d x).2 ∈ Set.Icc (0 : ℤ) (n : ℤ)
    rw [movedInterval, stripMotion_snd])

private theorem motionRectangle_boundary (rev : Bool) (d l r : ℤ) (n : ℕ)
    (x : stripRectangle l r n) :
    motionRectangle rev d l r n x ∈ stripRectangleBoundary (movedLeft rev d l r)
      (movedRight rev d l r) n ↔ x ∈ stripRectangleBoundary l r n := by
  change ((stripMotion rev d x.1 ∈ stripBoundary n) ∨
    (stripMotion rev d x.1).1 = movedLeft rev d l r ∨ (stripMotion rev d x.1).1 = movedRight rev d l r) ↔
    x.1 ∈ stripBoundary n ∨ x.1.1 = l ∨ x.1.1 = r
  rw [show stripMotion rev d x.1 ∈ stripBoundary n ↔ x.1 ∈ stripBoundary n by
    change ((stripMotion rev d x.1).2 = 0 ∨ (stripMotion rev d x.1).2 = (n : ℤ)) ↔
      (x.1.2 = 0 ∨ x.1.2 = (n : ℤ))
    rw [stripMotion_snd]]
  cases rev
  · change (_ ∨ x.1.1 + d = l + d ∨ x.1.1 + d = r + d) ↔ _
    rw [show x.1.1 + d = l + d ↔ x.1.1 = l by omega,
      show x.1.1 + d = r + d ↔ x.1.1 = r by omega]
  · change (_ ∨ d - x.1.1 = d - r ∨ d - x.1.1 = d - l) ↔ _
    rw [show d - x.1.1 = d - r ↔ x.1.1 = r by omega,
      show d - x.1.1 = d - l ↔ x.1.1 = l by omega,
      show x.1.1 = r ∨ x.1.1 = l ↔ x.1.1 = l ∨ x.1.1 = r from or_comm]

/-- Apply a horizontal motion and an isometry of the integer heights.
The horizontal motion is a shift by `d` when `rev` is false, and
the reflection `x ↦ d - x` when it is true. -/
def transportStripHeight {n : ℕ} (d : ℤ) (e : ℤ ≃ ℤ) (f : stripFaces n → ℤ) (rev : Bool := false) :
    stripFaces n → ℤ :=
  fun x => e (f ⟨(stripMotion rev d).symm x.1, ⟨Set.mem_univ _, by
    rw [stripMotion_symm_snd]
    exact x.2.2⟩⟩)

theorem isHeightOn_transportStripHeight {n : ℕ} (d : ℤ) (e : ℤ ≃ ℤ)
    (he : ∀ a b : ℤ, |e a - e b| = |a - b|)
    {f : stripFaces n → ℤ} (hf : IsHeightOn (stripFaces n) f) (rev : Bool := false) :
    IsHeightOn (stripFaces n) (transportStripHeight d e f rev) := by
  intro x y h
  simp only [transportStripHeight, he]
  apply hf
  exact (stripMotion_adj rev d _ _).mp (by simpa only [Equiv.apply_symm_apply] using h)

theorem parity_transportStripHeight {n : ℕ} {d : ℤ} (hd : Even d) (e : ℤ ≃ ℤ)
    (he : ∀ a : ℤ, (e a) % 2 = a % 2)
    {f : stripFaces n → ℤ} (hf : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (rev : Bool := false) : ∀ x : stripFaces n,
      transportStripHeight d e f rev x ≡ x.1.1 + x.1.2 [ZMOD 2] := by
  intro x
  let y : stripFaces n :=
    ⟨(stripMotion rev d).symm x.1, ⟨Set.mem_univ _, by rw [stripMotion_symm_snd]; exact x.2.2⟩⟩
  change (e (f y)) % 2 = (x.1.1 + x.1.2) % 2
  rw [he, show f y % 2 = _ from hf y]
  simpa only [y, Equiv.apply_symm_apply] using (stripMotion_parity rev hd y.1).symm

private def transportExactStripHeight {n : ℕ} {l r d : ℤ} (rev : Bool) (hd : Even d) (e : ℤ ≃ ℤ)
    (he : ∀ a b : ℤ, |e a - e b| = |a - b|) (hepar : ∀ a : ℤ, (e a) % 2 = a % 2)
    (f : stripFaces n → ℤ) :
    heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle f) ≃
      heightsWithTrace (stripRectangleBoundary (movedLeft rev d l r) (movedRight rev d l r) n)
        (restrictToStripRectangle (transportStripHeight d e f rev)) := by
  let T := motionRectangle rev d l r n
  have hT (x y : stripRectangle l r n) : ColoringAdjacent (T x).1 (T y).1 ↔ ColoringAdjacent x.1 y.1 :=
    stripMotion_adj rev d x.1 y.1
  have hP (x : stripRectangle l r n) : ((T x).1.1 + (T x).1.2) % 2 = (x.1.1 + x.1.2) % 2 :=
    stripMotion_parity rev hd x.1
  have hb (x : stripRectangle l r n) :
      T x ∈ stripRectangleBoundary (movedLeft rev d l r) (movedRight rev d l r) n ↔
        x ∈ stripRectangleBoundary l r n :=
    motionRectangle_boundary rev d l r n x
  have hV (x : stripRectangle l r n) :
      restrictToStripRectangle (transportStripHeight d e f rev) (T x) = e (restrictToStripRectangle f x) := by
    apply congrArg (e ∘ f)
    exact Subtype.ext ((stripMotion rev d).symm_apply_apply x.1)
  let forward (p : heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle f)) :
      heightsWithTrace (stripRectangleBoundary (movedLeft rev d l r) (movedRight rev d l r) n)
        (restrictToStripRectangle (transportStripHeight d e f rev)) := by
    refine ⟨fun x => e (p.1 (T.symm x)), ?_, ?_, ?_⟩
    · intro x y h
      rw [he]
      exact p.2.1 ((hT (T.symm x) (T.symm y)).mp (by simpa only [Equiv.apply_symm_apply] using h))
    · intro x
      change (e (p.1 (T.symm x))) % 2 = (x.1.1 + x.1.2) % 2
      have hh := hP (T.symm x)
      rw [hepar, p.2.2.1 (T.symm x)]
      simpa only [Equiv.apply_symm_apply] using hh.symm
    · intro x hx
      change e (p.1 (T.symm x)) = _
      rw [p.2.2.2 (T.symm x) ((hb (T.symm x)).mp (by simpa only [Equiv.apply_symm_apply] using hx))]
      simpa only [Equiv.apply_symm_apply] using (hV (T.symm x)).symm
  let backward (p : heightsWithTrace (stripRectangleBoundary (movedLeft rev d l r) (movedRight rev d l r) n)
        (restrictToStripRectangle (transportStripHeight d e f rev))) :
      heightsWithTrace (stripRectangleBoundary l r n) (restrictToStripRectangle f) := by
    refine ⟨fun x => e.symm (p.1 (T x)), ?_, ?_, ?_⟩
    · intro x y h
      have h' := he (e.symm (p.1 (T x))) (e.symm (p.1 (T y)))
      rw [← h']
      simpa only [Equiv.apply_symm_apply] using p.2.1 ((hT x y).mpr h)
    · intro x
      change (e.symm (p.1 (T x))) % 2 = (x.1.1 + x.1.2) % 2
      rw [← hepar, Equiv.apply_symm_apply, p.2.2.1 (T x), hP x]
    · intro x hx
      change e.symm (p.1 (T x)) = _
      rw [p.2.2.2 (T x) ((hb x).mpr hx), hV, Equiv.symm_apply_apply]
  exact ⟨forward, backward, fun p => Subtype.ext (funext fun x => by simp [forward, backward]),
    fun p => Subtype.ext (funext fun x => by simp [forward, backward])⟩

/-- The limit of the finite rectangle laws transports local events
by a horizontal motion and an isometry of the heights preserving parity. -/
theorem referenceStripProbability_limit_transport_window {n M N : ℕ} {d : ℤ} (rev : Bool) (hd : Even d)
    (e : ℤ ≃ ℤ) (he : ∀ a b : ℤ, |e a - e b| = |a - b|) (hepar : ∀ a : ℤ, (e a) % 2 = a % 2)
    {f : stripFaces n → ℤ} (hf : IsHeightOn (stripFaces n) f)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    (hgbound : ∀ x : stripFaces n, x.1.2 = 0 → |transportStripHeight d e f rev x| ≤ (N : ℤ))
    {ν' : ProbabilityMeasure (StripHeights (transportStripHeight d e f rev))} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hν' : Tendsto (fun j => referenceStripProbability (isHeightOn_transportStripHeight d e he hf rev)
      (parity_transportStripHeight hd e hepar hfpar rev) hgbound (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν'))
    {u v : ℤ} (huv : u ≤ v) (P : (stripRectangle u v n → ℤ) → Prop) :
    (ν : Measure (StripHeights f)).real {p | P (restrictToStripRectangle p.1)} =
      (ν' : Measure (StripHeights (transportStripHeight d e f rev))).real
        {p | P (e.symm ∘ restrictToStripRectangle p.1 ∘ motionRectangle rev d u v n)} := by
  let G := transportStripHeight d e f rev
  have hg := isHeightOn_transportStripHeight d e he hf rev
  have hgpar := parity_transportStripHeight hd e hepar hfpar rev
  let l (j : ℕ) := -(j : ℤ)
  let r (j : ℕ) := (j : ℤ)
  let l' (j : ℕ) := l j + d
  let r' (j : ℕ) := r j + d
  have hl : Tendsto l atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto r atTop atTop := tendsto_natCast_atTop_atTop
  have hl' : Tendsto l' atTop atBot := by
    apply tendsto_atBot.2
    intro a
    filter_upwards [eventually_ge_atTop (d - a).natAbs] with j hj
    have h := (Int.le_natAbs : d - a ≤ ((d - a).natAbs : ℤ))
    dsimp only [l', l]
    omega
  have hr' : Tendsto r' atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a - d).natAbs] with j hj
    have h := (Int.le_natAbs : a - d ≤ ((a - d).natAbs : ℤ))
    dsimp only [r', r]
    omega
  let P' (h : stripRectangle (movedLeft rev d u v) (movedRight rev d u v) n → ℤ) :=
    P (e.symm ∘ h ∘ motionRectangle rev d u v n)
  have hfL := referenceStripProbability_tendsto_window_of_rows hf hfpar hfbound hφ hν
    hf hfpar (fun _ _ => rfl) l r hl hr huv P
  have hgL := referenceStripProbability_tendsto_window_of_rows hg hgpar hgbound hψ hν'
    hg hgpar (fun _ _ => rfl) l' r' hl' hr' (movedInterval_order rev d huv) P'
  apply tendsto_nhds_unique_of_eventuallyEq hfL hgL
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs)] with j hj
  have hlu : l j ≤ u := by
    have h := (abs_le.mp (le_of_eq (Int.abs_eq_natAbs u))).1
    dsimp only [l]
    omega
  have hvr : v ≤ r j := by
    have h := (Int.le_natAbs : v ≤ (v.natAbs : ℤ))
    dsimp only [r]
    omega
  have hlu' : l' j ≤ movedLeft rev d u v := by
    cases rev
    · change l j + d ≤ u + d
      omega
    · change l j + d ≤ d - v
      dsimp only [l] at hlu ⊢
      dsimp only [r] at hvr
      omega
  have hvr' : movedRight rev d u v ≤ r' j := by
    cases rev
    · change v + d ≤ r j + d
      omega
    · change d - u ≤ r j + d
      dsimp only [l] at hlu
      dsimp only [r] at hvr ⊢
      omega
  have hleft : movedLeft rev d (l j) (r j) = l' j := by
    cases rev
    · rfl
    · change d - j = -(j : ℤ) + d
      omega
  have hright : movedRight rev d (l j) (r j) = r' j := by
    cases rev
    · rfl
    · change d - -(j : ℤ) = (j : ℤ) + d
      omega
  have hw : (referenceStripProbability hg hgpar hgbound (l' j) (r' j) :
      Measure (StripHeights G)).real {p | P' (restrictToStripRectangle p.1)} =
      (referenceStripProbability hg hgpar hgbound (movedLeft rev d (l j) (r j))
        (movedRight rev d (l j) (r j)) : Measure (StripHeights G)).real
        {p | P' (restrictToStripRectangle p.1)} := by rw [hleft, hright]
  change (referenceStripProbability hf hfpar hfbound (l j) (r j) :
    Measure (StripHeights f)).real {p | P (restrictToStripRectangle p.1)} =
      (referenceStripProbability hg hgpar hgbound (l' j) (r' j) :
        Measure (StripHeights G)).real {p | P' (restrictToStripRectangle p.1)}
  have hlu'' := hleft.trans_le hlu'
  have hvr'' := hvr'.trans_eq hright.symm
  rw [hw, referenceStripProbability_window hf hfpar hfbound hlu hvr P,
    referenceStripProbability_window hg hgpar hgbound hlu'' hvr'' P']
  let B := heightsWithTrace (stripRectangleBoundary (l j) (r j) n) (restrictToStripRectangle f)
  let B' := heightsWithTrace (stripRectangleBoundary (movedLeft rev d (l j) (r j))
    (movedRight rev d (l j) (r j)) n) (restrictToStripRectangle G)
  let iso : B ≃ B' := transportExactStripHeight rev hd e he hepar f
  let i := Set.inclusion (stripRectangle_subset n hlu hvr)
  let i' := Set.inclusion (stripRectangle_subset n hlu'' hvr'')
  let E (p : B) := P (p.1 ∘ i)
  let E' (p : B') := P' (p.1 ∘ i')
  have ev : {p : B // E p} ≃ {p : B' // E' p} :=
    iso.subtypeEquiv (fun p => by
      have h : (p.1 ∘ i) = e.symm ∘ ((iso p).1 ∘ i') ∘ motionRectangle rev d u v n := by
        funext x
        change p.1 (i x) = e.symm (e (p.1 ((motionRectangle rev d (l j) (r j) n).symm
          (i' (motionRectangle rev d u v n x)))))
        rw [Equiv.symm_apply_apply]
        have h' : (motionRectangle rev d (l j) (r j) n).symm
            (i' (motionRectangle rev d u v n x)) = i x :=
          Subtype.ext ((stripMotion rev d).symm_apply_apply x.1)
        rw [h']
      change P (p.1 ∘ i) ↔ P (e.symm ∘ ((iso p).1 ∘ i') ∘ motionRectangle rev d u v n)
      rw [h])
  change (Nat.card {p : B // E p} : ℝ) / Nat.card B =
    (Nat.card {p : B' // E' p} : ℝ) / Nat.card B'
  rw [Nat.card_congr ev, Nat.card_congr iso]

private def stripMotionHom (rev : Bool) (d : ℤ) : latticeGraph →g latticeGraph where
  toFun := stripMotion rev d
  map_rel' h := (stripMotion_adj rev d _ _).mpr h

/-- Horizontal motion of the vertices and edges of a clipped crossing. -/
def ClippedStripCrossing.horizontalMotion {n : ℕ} (p : ClippedStripCrossing n) (rev : Bool) (d : ℤ) :
    ClippedStripCrossing n where
  start := stripMotionHom rev d p.start
  finish := stripMotionHom rev d p.finish
  walk := p.walk.map (stripMotionHom rev d)
  start_row := (stripMotion_snd rev d p.start).trans p.start_row
  finish_row := (stripMotion_snd rev d p.finish).trans p.finish_row
  isPath := p.isPath.map ((stripMotion rev d).injective)
  rows x hx := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    change (0 ≤ (stripMotion rev d y).2 ∧ (stripMotion rev d y).2 ≤ (n : ℤ))
    rw [stripMotion_snd]
    exact p.rows y hy
  bottom x hx h := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg (stripMotion rev d) (p.bottom y hy ((stripMotion_snd rev d y).symm.trans h))
  top x hx h := by
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact congrArg (stripMotion rev d) (p.top y hy ((stripMotion_snd rev d y).symm.trans h))

theorem mem_horizontalMotion_support {n : ℕ} (p : ClippedStripCrossing n) (rev : Bool) (d : ℤ) (x : Lattice) :
    x ∈ (p.horizontalMotion rev d).walk.support ↔ ∃ y ∈ p.walk.support, stripMotion rev d y = x := by
  change x ∈ (p.walk.map (stripMotionHom rev d)).support ↔ _
  rw [Walk.support_map, List.mem_map]
  rfl

/-- Horizontal translation of a clipped crossing. -/
def ClippedStripCrossing.horizontalTranslate {n : ℕ} (p : ClippedStripCrossing n) (d : ℤ) :
    ClippedStripCrossing n := p.horizontalMotion false d

theorem mem_horizontalTranslate_support {n : ℕ} (p : ClippedStripCrossing n) (d : ℤ) (x : Lattice) :
    x ∈ (p.horizontalTranslate d).walk.support ↔ ∃ y ∈ p.walk.support, horizontalShift d y = x :=
  mem_horizontalMotion_support p false d x

/-- Transport a full strip event using the horizontal motion of each path witness
and the height isometry. It suffices that the transported witnesses
belong to the target path and height sets. -/
theorem clippedStripCrossingEvent_limit_transport_le {n M N : ℕ} {d : ℤ} (rev : Bool) (hd : Even d)
    (e : ℤ ≃ ℤ) (he : ∀ a b : ℤ, |e a - e b| = |a - b|) (hepar : ∀ a : ℤ, (e a) % 2 = a % 2)
    {f : stripFaces n → ℤ} (hf : IsHeightOn (stripFaces n) f)
    (hfpar : ∀ x, f x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hfbound : ∀ x, x.1.2 = 0 → |f x| ≤ (M : ℤ))
    {ν : ProbabilityMeasure (StripHeights f)} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability hf hfpar hfbound
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν))
    {g : stripFaces n → ℤ} (hgf : g = transportStripHeight d e f rev)
    (hg : IsHeightOn (stripFaces n) g) (hgpar : ∀ x, g x ≡ x.1.1 + x.1.2 [ZMOD 2])
    (hgbound : ∀ x : stripFaces n, x.1.2 = 0 → |g x| ≤ (N : ℤ))
    {ν' : ProbabilityMeasure (StripHeights g)} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hν' : Tendsto (fun j => referenceStripProbability hg hgpar hgbound (-(ψ j : ℤ)) (ψ j : ℤ)) atTop (𝓝 ν'))
    (P Q : Set (ClippedStripCrossing n)) (S T : Set ℤ)
    (hpaths : ∀ p ∈ P, p.horizontalMotion rev d ∈ Q) (hlevels : ∀ x ∈ S, e x ∈ T) :
    (ν : Measure (StripHeights f)).real (clippedStripCrossingEvent P S) ≤
      (ν' : Measure (StripHeights g)).real (clippedStripCrossingEvent Q T) := by
  subst g
  let G := transportStripHeight d e f rev
  let μ := (ν : Measure (StripHeights f))
  let μ' := (ν' : Measure (StripHeights G))
  apply le_of_tendsto_of_tendsto' (tendsto_clippedCrossingInRectangle μ P S)
    (tendsto_const_nhds (x := μ'.real (clippedStripCrossingEvent Q T)))
  intro j
  let C := clippedCrossingInRectangle P (-(j : ℤ)) j S
  let s := motionRectangle rev d (-(j : ℤ)) j n
  have h := referenceStripProbability_limit_transport_window rev hd e he hepar hf hfpar hfbound hφ hν
    hgbound hψ hν' (by omega : -(j : ℤ) ≤ j) C
  rw [h]
  apply measureReal_mono (μ := (ν' : Measure (StripHeights G)))
  intro g hg
  obtain ⟨p, hp, hs, hpH⟩ := show C (e.symm ∘ restrictToStripRectangle g.1 ∘ s) from hg
  refine ⟨p.horizontalMotion rev d, hpaths p hp, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (mem_horizontalMotion_support p rev d x).mp hx
  have hh := hlevels _ (hpH y hy)
  change e (e.symm (restrictToStripRectangle g.1 (s ⟨y, hs y hy⟩))) ∈ T at hh
  rw [Equiv.apply_symm_apply] at hh
  change stripHeightExtension g.1 (s ⟨y, hs y hy⟩).1 ∈ T
  exact (stripHeightExtension_eq_rectangle g.1 (s ⟨y, hs y hy⟩)).symm ▸ hh

/-- Reflection of the integer heights about the cap divided by two. -/
def stripHeightReflection (k : ℤ) : ℤ ≃ ℤ :=
  ⟨fun a => k - a, fun a => k - a, sub_sub_cancel k, sub_sub_cancel k⟩

theorem stripHeightReflection_abs_sub (k a b : ℤ) :
    |stripHeightReflection k a - stripHeightReflection k b| = |a - b| := by
  change |k - a - (k - b)| = |a - b|
  rw [show k - a - (k - b) = b - a by omega, abs_sub_comm]

theorem stripHeightReflection_mod_two {k : ℤ} (hk : Even k) (a : ℤ) :
    stripHeightReflection k a % 2 = a % 2 := by
  change (k - a) % 2 = a % 2
  have h := Int.even_iff.mp hk
  omega

theorem transportStripHeight_reflect_zero_apply {n : ℕ}
    (k : ℤ) (g : stripFaces n → ℤ) (x : stripFaces n) :
    transportStripHeight 0 (stripHeightReflection k) g false x = k - g x := by
  have h : horizontalShiftStrip (- (0 : ℤ)) x = x :=
    Subtype.ext (Prod.ext (by simp [horizontalShiftStrip, horizontalShift]) rfl)
  change k - g (horizontalShiftStrip (- (0 : ℤ)) x) = _
  rw [h]

end SquareIce.RaySpinka.DCKMOBoundaryPushing
