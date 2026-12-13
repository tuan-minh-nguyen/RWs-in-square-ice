import SquareIce.DCKMO.Comparison.BoundaryTraceLaw
import SquareIce.DCKMO.Geometry.PrimalDomains
import SquareIce.DCKMO.Comparison.LevelRaisedMinimum

set_option warningAsError true

/-!
# Square boundary traces for the high-height circuit argument

The face indices are the southwest corners of the unit faces. We describe
the square with an inner rectangular perimeter and even faces on the
four neighboring outer sides. The definitions of the primal-generated
domain and the induced face graph agree on the inner square. The zero
even boundary gives the height trace used in DKKLM, Lemma 16.5,
equations (294)–(295), arXiv:2603.06268v1.
-/

open MeasureTheory
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

/-- The square of face indices from `a` to `a + m` in each direction. -/
def squareFaces (a m : ℤ) : Set Lattice :=
  {v | a ≤ v.1 ∧ v.1 ≤ a + m ∧ a ≤ v.2 ∧ v.2 ≤ a + m}

/-- Its nearest-neighbor perimeter. -/
def squarePerimeter (a m : ℤ) : Set Lattice :=
  {v ∈ squareFaces a m |
    v.1 = a ∨ v.1 = a + m ∨ v.2 = a ∨ v.2 = a + m}

/-- The even faces immediately outside one side of the inner square.
The four outer corners are excluded by the coordinate bounds. -/
def squareOuterEvenFaces (a m : ℤ) : Set Lattice :=
  {v | EvenVertex v ∧
    (((v.1 = a - 1 ∨ v.1 = a + m + 1) ∧ a ≤ v.2 ∧ v.2 ≤ a + m) ∨
      ((v.2 = a - 1 ∨ v.2 = a + m + 1) ∧ a ≤ v.1 ∧ v.1 ≤ a + m))}

/-- The inner square together with the allowed even faces on the outer sides. -/
def squareEvenDomainFaces (a m : ℤ) : Set Lattice :=
  squareFaces a m ∪ squareOuterEvenFaces a m

/-- The even boundary comprises the outer faces and the even faces of the
inner perimeter. -/
def squareEvenBoundary (a m : ℤ) : Set Lattice :=
  squareOuterEvenFaces a m ∪ {v ∈ squarePerimeter a m | EvenVertex v}

/-- The inner square is contained in the entire face domain. -/
theorem squareFaces_subset_squareEvenDomainFaces (a m : ℤ) :
    squareFaces a m ⊆ squareEvenDomainFaces a m :=
  Set.subset_union_left

theorem squareEvenBoundary_subset_squareEvenDomainFaces (a m : ℤ) :
    squareEvenBoundary a m ⊆ squareEvenDomainFaces a m := by
  rintro v (hv | hv)
  · exact Or.inr hv
  · exact Or.inl hv.1.1

private lemma squareFaces_finite (a m : ℤ) : (squareFaces a m).Finite :=
  ((Set.finite_Icc a (a + m)).prod (Set.finite_Icc a (a + m))).subset
    (fun _ h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩⟩)

private lemma squareEvenDomainFaces_le_outerSquare (a m : ℤ) :
    squareEvenDomainFaces a m ⊆ squareFaces (a - 1) (m + 2) := by
  intro v hv
  simp only [squareEvenDomainFaces, squareFaces, squareOuterEvenFaces, Set.mem_union,
    Set.mem_ofPred_eq] at hv ⊢
  rcases hv with h | ⟨_, h | h⟩ <;> omega

instance squareFacesFinite (a m : ℤ) : Finite (squareFaces a m) :=
  (squareFaces_finite a m).to_subtype

instance squareEvenDomainFacesFinite (a m : ℤ) : Finite (squareEvenDomainFaces a m) :=
  ((squareFaces_finite (a - 1) (m + 2)).subset
    (squareEvenDomainFaces_le_outerSquare a m)).to_subtype

/-- The generating primal vertices give exactly the inner square of faces. -/
theorem generatedFaceDomain_innerSquare (a m : ℤ) (hm : 1 ≤ m) :
    generatedFaceDomain (squareFaces (a + 1) (m - 1)) = squareFaces a m := by
  ext v
  change (∃ p ∈ faceCorners v, p ∈ squareFaces (a + 1) (m - 1)) ↔ v ∈ squareFaces a m
  constructor
  · rintro ⟨p, hp, hpV⟩
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [squareFaces, Set.mem_ofPred_eq, east, north] at hpV ⊢ <;> omega
  · intro hv
    change a ≤ v.1 ∧ v.1 ≤ a + m ∧ a ≤ v.2 ∧ v.2 ≤ a + m at hv
    by_cases hx : v.1 = a <;> by_cases hy : v.2 = a
    · exact ⟨north (east v), by simp [faceCorners], by
        simp only [squareFaces, Set.mem_ofPred_eq, east, north]
        omega⟩
    · exact ⟨east v, by simp [faceCorners], by
        simp only [squareFaces, Set.mem_ofPred_eq, east]
        omega⟩
    · exact ⟨north v, by simp [faceCorners], by
        simp only [squareFaces, Set.mem_ofPred_eq, north]
        omega⟩
    · exact ⟨v, by simp [faceCorners], by
        simp only [squareFaces, Set.mem_ofPred_eq]
        omega⟩

/-- The boundary on this primal-generated domain is exactly the ordinary
square perimeter. -/
theorem generatedFaceBoundary_innerSquare_iff (a m : ℤ) (hm : 1 ≤ m)
    (v : generatedFaceDomain (squareFaces (a + 1) (m - 1))) :
    v ∈ generatedFaceBoundary (squareFaces (a + 1) (m - 1)) ↔
      v.1 ∈ squarePerimeter a m := by
  have hv : v.1 ∈ squareFaces a m := generatedFaceDomain_innerSquare a m hm ▸ v.2
  change ¬ faceCorners v.1 ⊆ squareFaces (a + 1) (m - 1) ↔
    v.1 ∈ squarePerimeter a m
  constructor
  · intro h
    refine ⟨hv, ?_⟩
    by_contra hper
    apply h
    intro p hp
    simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp only [squareFaces, Set.mem_ofPred_eq, east, north] at hv ⊢ <;> omega
  · rintro ⟨_, hper⟩ h
    have h₁ := h (show v.1 ∈ faceCorners v.1 by simp [faceCorners])
    have h₂ := h (show north (east v.1) ∈ faceCorners v.1 by simp [faceCorners])
    simp only [squareFaces, Set.mem_ofPred_eq, east, north] at h₁ h₂
    omega

private lemma generatedFaceAdjacent_east_innerSquare (a m : ℤ) {v : Lattice}
    (hv : v ∈ squareFaces a m) (he : east v ∈ squareFaces a m) :
    generatedFaceAdjacent (squareFaces (a + 1) (m - 1)) v (east v) := by
  refine ⟨Or.inl rfl, ?_⟩
  simp only [squareFaces, Set.mem_ofPred_eq, east] at hv he
  by_cases hy : v.2 = a
  · exact ⟨north (east v), by simp [faceCorners], by simp [faceCorners], by
      simp only [squareFaces, Set.mem_ofPred_eq, east, north]; omega⟩
  · exact ⟨east v, by simp [faceCorners], by simp [faceCorners], by
      simp only [squareFaces, Set.mem_ofPred_eq, east]; omega⟩

private lemma generatedFaceAdjacent_north_innerSquare (a m : ℤ) {v : Lattice}
    (hv : v ∈ squareFaces a m) (hn : north v ∈ squareFaces a m) :
    generatedFaceAdjacent (squareFaces (a + 1) (m - 1)) v (north v) := by
  refine ⟨Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  simp only [squareFaces, Set.mem_ofPred_eq, north] at hv hn
  by_cases hx : v.1 = a
  · exact ⟨north (east v), by simp [faceCorners],
      by show east (north v) ∈ faceCorners (north v); simp [faceCorners], by
      simp only [squareFaces, Set.mem_ofPred_eq, east, north]; omega⟩
  · exact ⟨north v, by simp [faceCorners], by simp [faceCorners], by
      simp only [squareFaces, Set.mem_ofPred_eq, north]; omega⟩

private lemma generatedFaceAdjacent_symm {V : Set Lattice} {u v : Lattice}
    (h : generatedFaceAdjacent V u v) : generatedFaceAdjacent V v u := by
  obtain ⟨hadj, p, hpu, hpv, hpV⟩ := h
  exact ⟨(show RaySpinkaGeneralHeight.latticeGraph.Adj u v from hadj).symm,
    p, hpv, hpu, hpV⟩

/-- On this inner square the source dual edge set and the entire
nearest-neighbor edge set agree. -/
theorem generatedFaceAdjacent_innerSquare_iff (a m : ℤ) {u v : Lattice}
    (hu : u ∈ squareFaces a m) (hv : v ∈ squareFaces a m) :
    generatedFaceAdjacent (squareFaces (a + 1) (m - 1)) u v ↔ ColoringAdjacent u v := by
  refine ⟨And.left, ?_⟩
  rintro (rfl | huv | rfl | huv)
  · exact generatedFaceAdjacent_east_innerSquare a m hu hv
  · rw [← huv] at hu ⊢
    exact generatedFaceAdjacent_symm (generatedFaceAdjacent_east_innerSquare a m hv hu)
  · exact generatedFaceAdjacent_north_innerSquare a m hu hv
  · rw [← huv] at hu ⊢
    exact generatedFaceAdjacent_symm (generatedFaceAdjacent_north_innerSquare a m hv hu)

/-- Every additional even face on the sides has at most one neighbor in
the ordinary graph of the entire face domain. -/
theorem squareOuterEvenFaces_adjacent_unique (a m : ℤ) {v u w : Lattice}
    (hv : v ∈ squareOuterEvenFaces a m)
    (hu : u ∈ squareEvenDomainFaces a m) (hw : w ∈ squareEvenDomainFaces a m)
    (hvu : ColoringAdjacent v u) (hvw : ColoringAdjacent v w) : u = w := by
  have hui : u ∈ squareFaces a m :=
    hu.resolve_right (fun h => ((evenVertex_iff_not_of_adjacent hvu).mp hv.1) h.1)
  have hwi : w ∈ squareFaces a m :=
    hw.resolve_right (fun h => ((evenVertex_iff_not_of_adjacent hvw).mp hv.1) h.1)
  rcases u with ⟨ux, uy⟩
  rcases w with ⟨wx, wy⟩
  rcases v with ⟨vx, vy⟩
  simp only [squareOuterEvenFaces, squareFaces, Set.mem_ofPred_eq] at hv hui hwi
  simp only [ColoringAdjacent, east, north, Prod.mk.injEq] at hvu hvw
  apply Prod.ext <;> omega

/-- An ordinary simple circuit supported in the enlarged square stays in
the inner square, also when the ambient graph extends beyond the square. -/
theorem square_cycle_support_subset_innerSquare (a m : ℤ)
    {V : Set Lattice} {v : V} {p : (planarGraph V).Walk v v} (hp : p.IsCycle)
    (hE : ∀ u ∈ p.support, u.1 ∈ squareEvenDomainFaces a m) {u : V} (hu : u ∈ p.support) :
    u.1 ∈ squareFaces a m := by
  by_contra h
  have hu' : u.1 ∈ squareOuterEvenFaces a m := (hE u hu).resolve_left h
  let q := p.rotate u hu
  have hq : q.IsCycle := hp.rotate hu
  have hs := hE q.snd ((p.mem_support_rotate_iff u hu).mp
    (List.mem_of_mem_tail (q.snd_mem_tail_support hq.not_nil)))
  have ht := hE q.penultimate ((p.mem_support_rotate_iff u hu).mp
    (List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)))
  have he := squareOuterEvenFaces_adjacent_unique a m hu' hs ht
    (q.adj_snd hq.not_nil) (q.adj_penultimate hq.not_nil).symm
  exact hq.snd_ne_penultimate (Subtype.ext he)

/-- All vertices of an ordinary simple circuit in the enlarged square
belong to the inner square. -/
theorem squareEvenDomain_cycle_support_subset_innerSquare (a m : ℤ)
    {v : squareEvenDomainFaces a m}
    {p : (planarGraph (squareEvenDomainFaces a m)).Walk v v} (hp : p.IsCycle)
    {u : squareEvenDomainFaces a m} (hu : u ∈ p.support) :
    u.1 ∈ squareFaces a m :=
  square_cycle_support_subset_innerSquare a m hp (fun w _ => w.2) hu

/-- The inner perimeter separates the inner square from the added outer
faces in the ordinary nearest-neighbor graph. -/
theorem mem_squarePerimeter_of_adjacent_outside (a m : ℤ) {v w : Lattice}
    (hv : v ∈ squareFaces a m) (hw : w ∉ squareFaces a m)
    (hvw : ColoringAdjacent v w) : v ∈ squarePerimeter a m := by
  rcases v with ⟨vx, vy⟩
  rcases w with ⟨wx, wy⟩
  refine ⟨hv, ?_⟩
  simp only [squareFaces, Set.mem_ofPred_eq] at hv hw
  simp only [ColoringAdjacent, east, north, Prod.mk.injEq] at hvw
  omega

/-- On the inner perimeter, an even face is part of the zero boundary,
and an odd face has a nearest neighbor on the zero boundary. -/
theorem squarePerimeter_mem_evenBoundary_or_adjacent (a m : ℤ) {v : Lattice}
    (hv : v ∈ squarePerimeter a m) :
    v ∈ squareEvenBoundary a m ∨
      ∃ w ∈ squareEvenBoundary a m, ColoringAdjacent v w := by
  by_cases hev : EvenVertex v
  · exact Or.inl (Or.inr ⟨hv, hev⟩)
  · right
    rcases hv with ⟨hbox, hper⟩
    rcases v with ⟨x,y⟩
    simp only [squareFaces, Set.mem_ofPred_eq] at hbox
    change x = a ∨ x = a + m ∨ y = a ∨ y = a + m at hper
    rcases hper with hx | hx | hy | hy
    · let w : Lattice := (x - 1, y)
      have hadj : ColoringAdjacent (x,y) w := Or.inr (Or.inl (by simp [east, w]))
      refine ⟨w, Or.inl ⟨not_not.mp (mt (evenVertex_iff_not_of_adjacent hadj).mpr hev), ?_⟩,
        hadj⟩
      exact Or.inl ⟨Or.inl (by simp [w, hx]), hbox.2.2⟩
    · let w : Lattice := east (x,y)
      have hadj : ColoringAdjacent (x,y) w := Or.inl rfl
      refine ⟨w, Or.inl ⟨not_not.mp (mt (evenVertex_iff_not_of_adjacent hadj).mpr hev), ?_⟩,
        hadj⟩
      exact Or.inl ⟨Or.inr (by simp [w, east, hx]), hbox.2.2⟩
    · let w : Lattice := (x, y - 1)
      have hadj : ColoringAdjacent (x,y) w :=
        Or.inr (Or.inr (Or.inr (by simp [north, w])))
      refine ⟨w, Or.inl ⟨not_not.mp (mt (evenVertex_iff_not_of_adjacent hadj).mpr hev), ?_⟩,
        hadj⟩
      exact Or.inr ⟨Or.inl (by simp [w, hy]), hbox.1, hbox.2.1⟩
    · let w : Lattice := north (x,y)
      have hadj : ColoringAdjacent (x,y) w := Or.inr (Or.inr (Or.inl rfl))
      refine ⟨w, Or.inl ⟨not_not.mp (mt (evenVertex_iff_not_of_adjacent hadj).mpr hev), ?_⟩,
        hadj⟩
      exact Or.inr ⟨Or.inr (by simp [w, north, hy]), hbox.1, hbox.2.1⟩

/-- Zero height on the specified even boundary of the enlarged square. -/
def squareEvenZeroBoundary (a m : ℤ) : NonnegativeExactBoundary (squareEvenDomainFaces a m) where
  B := {v | v.1 ∈ squareEvenBoundary a m}
  ξ _ := 0
  nonneg _ _ := le_rfl

theorem squarePerimeter_abs_le_one (a m : ℤ)
    (g : SignedHom (squareEvenZeroBoundary a m).data)
    (v : squareEvenDomainFaces a m) (hv : v.1 ∈ squarePerimeter a m) : |g.1.1 v| ≤ 1 := by
  apply abs_le_one_on_boundary_or_adjacent (squareEvenZeroBoundary a m) (fun _ _ => rfl)
    {u | u.1 ∈ squarePerimeter a m} _ g v hv
  intro u hu
  rcases squarePerimeter_mem_evenBoundary_or_adjacent a m hu with h | ⟨w, hw, hadj⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨w, squareEvenBoundary_subset_squareEvenDomainFaces a m hw⟩, hw, hadj⟩

/-- The parity-compatible height with values zero and one is an outer sample. -/
def squareEvenZeroReference (a m : ℤ) : SignedHom (squareEvenZeroBoundary a m).data := by
  refine ⟨levelFloor 0, ?_⟩
  apply ((squareEvenZeroBoundary a m).signedCondition_data_iff _).mpr
  intro v hv
  have he : EvenVertex v.1 := hv.elim (fun h => h.1) (fun h => h.2)
  simp [squareEvenZeroBoundary, levelFloorValue, he]

private lemma abs_height_le_innerSquare_rightDistance (a m : ℤ)
    (g : SignedHom (squareEvenZeroBoundary a m).data) (i : ℕ)
    (v : squareEvenDomainFaces a m) (hv : v.1 ∈ squareFaces a m)
    (hi : a + m - v.1.1 = i) : |g.1.1 v| ≤ (i : ℤ) + 1 := by
  induction i generalizing v with
  | zero =>
    have he : v.1.1 = a + m := by omega
    exact squarePerimeter_abs_le_one a m g v ⟨hv, Or.inr (Or.inl he)⟩
  | succ i ih =>
    have hw : east v.1 ∈ squareFaces a m := by
      simp only [squareFaces, Set.mem_ofPred_eq, east] at hv ⊢
      omega
    let w : squareEvenDomainFaces a m :=
      ⟨east v.1, squareFaces_subset_squareEvenDomainFaces a m hw⟩
    have ha : ColoringAdjacent v.1 w.1 := Or.inl rfl
    have hwi : a + m - w.1.1 = i := by
      change a + m - (v.1.1 + 1) = i
      omega
    have hstep := g.1.2.1 ha
    have hwle := ih w hw hwi
    have htriangle : |g.1.1 v| ≤ |g.1.1 v - g.1.1 w| + |g.1.1 w| := by
      simpa only [sub_add_cancel] using abs_add_le (g.1.1 v - g.1.1 w) (g.1.1 w)
    omega

private lemma abs_height_le_squareEvenDomain (a m : ℤ) (hm : 0 ≤ m)
    (g : SignedHom (squareEvenZeroBoundary a m).data) (v : squareEvenDomainFaces a m) :
    |g.1.1 v| ≤ 2 * m + 1 := by
  rcases v.2 with hv | hv
  · have hv' : a ≤ v.1.1 ∧ v.1.1 ≤ a + m := ⟨hv.1, hv.2.1⟩
    let i := (a + m - v.1.1).toNat
    have hi : a + m - v.1.1 = i := by
      dsimp only [i]
      omega
    have h := abs_height_le_innerSquare_rightDistance a m g i v hv hi
    omega
  · have h := ((squareEvenZeroBoundary a m).signedCondition_data_iff _).mp g.2
      v (Or.inl hv)
    change g.1.1 v = 0 at h
    rw [h, abs_zero]
    omega

/-- The zero-boundary law on the enlarged square is an actual finite
nonempty law. A bound on the height of each face proves finiteness. -/
theorem squareEvenZeroBoundary_admissible (a m : ℤ) (hm : 0 ≤ m) :
    Admissible (squareEvenZeroBoundary a m).data where
  finite := by
    let _ : Finite (Set.Icc (-(2 * m + 1)) (2 * m + 1) : Set ℤ) :=
      (Set.finite_Icc (-(2 * m + 1)) (2 * m + 1)).to_subtype
    let f (g : SignedHom (squareEvenZeroBoundary a m).data)
        (v : squareEvenDomainFaces a m) : Set.Icc (-(2 * m + 1)) (2 * m + 1) :=
      ⟨g.1.1 v, abs_le.mp (abs_height_le_squareEvenDomain a m hm g v)⟩
    apply Finite.of_injective f
    intro g k he
    apply Subtype.ext
    apply Subtype.ext
    funext v
    exact congrArg (fun F => (F v).1) he
  nonempty := ⟨squareEvenZeroReference a m⟩

/-- The probability-one trace bound on the explicit square perimeter of
the finite uniform law. -/
theorem squarePerimeter_abs_le_one_real (a m : ℤ) (hm : 0 ≤ m) :
    letI : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
    letI : Admissible (squareEvenZeroBoundary a m).data :=
      squareEvenZeroBoundary_admissible a m hm
    (planarSignedUniformMeasure (squareEvenZeroBoundary a m).data).real
      {g | ∀ v : squareEvenDomainFaces a m, v.1 ∈ squarePerimeter a m → |g.1.1 v| ≤ 1} =
    1 := by
  let _ : Fintype (squareEvenDomainFaces a m) := Fintype.ofFinite _
  let _ := squareEvenZeroBoundary_admissible a m hm
  have hs : {g : SignedHom (squareEvenZeroBoundary a m).data |
      ∀ v : squareEvenDomainFaces a m, v.1 ∈ squarePerimeter a m → |g.1.1 v| ≤ 1} =
        Set.univ := Set.eq_univ_of_forall (squarePerimeter_abs_le_one a m)
  rw [hs]
  simp

/-- The vertex at distance `i` along the four sides of the square,
starting from the southwest corner and going counterclockwise. -/
def squarePerimeterVertex (a m i : ℤ) : Lattice :=
  if i < m then (a + i, a)
  else if i < 2 * m then (a + m, a + (i - m))
  else if i < 3 * m then (a + m - (i - 2 * m), a + m)
  else (a, a + m - (i - 3 * m))

private lemma squarePerimeterVertex_mem (a m i : ℤ) (hi : 0 ≤ i) (hup : i ≤ 4 * m) :
    squarePerimeterVertex a m i ∈ squarePerimeter a m := by
  simp only [squarePerimeterVertex]
  split_ifs <;> simp [squarePerimeter, squareFaces] <;> omega

private lemma squarePerimeterVertex_adjacent_succ (a m i : ℤ) (hm : 0 < m) :
    ColoringAdjacent (squarePerimeterVertex a m i) (squarePerimeterVertex a m (i + 1)) := by
  have adj_iff (u v : Lattice) : ColoringAdjacent u v ↔
      (v.1 = u.1 + 1 ∧ v.2 = u.2) ∨ (v.1 + 1 = u.1 ∧ v.2 = u.2) ∨
      (v.1 = u.1 ∧ v.2 = u.2 + 1) ∨ (v.1 = u.1 ∧ v.2 + 1 = u.2) := by
    rcases u with ⟨_,_⟩
    rcases v with ⟨_,_⟩
    simp only [ColoringAdjacent, east, north, Prod.mk.injEq]
  rw [adj_iff]
  simp only [squarePerimeterVertex]
  split_ifs <;> dsimp only <;> omega

private lemma squarePerimeterVertex_inj (a m : ℤ) (hm : 0 < m) {i j : ℤ}
    (hi' : i < 4 * m) (hj' : j < 4 * m)
    (h : squarePerimeterVertex a m i = squarePerimeterVertex a m j) : i = j := by
  simp only [squarePerimeterVertex] at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

/-- The closed list going once around all four sides. -/
def squarePerimeterWalk (a : ℤ) (m : ℕ) : List Lattice :=
  (List.range (4 * m + 1)).map (fun i : ℕ => squarePerimeterVertex a (m : ℤ) (i : ℤ))

theorem squarePerimeterWalk_isChain (a : ℤ) (m : ℕ) (hm : 0 < m) :
    (squarePerimeterWalk a m).IsChain ColoringAdjacent := by
  unfold squarePerimeterWalk
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, Nat.cast_add, Nat.cast_one]
  exact squarePerimeterVertex_adjacent_succ a (m : ℤ) (i : ℤ) (by omega)

theorem squarePerimeterWalk_endpoints (a : ℤ) (m : ℕ) (hm : 0 < m) :
    (squarePerimeterWalk a m).head? = some (a, a) ∧
      (squarePerimeterWalk a m).getLast? = some (a, a) := by
  have h0 : (0 : ℤ) < (m : ℤ) := by omega
  have h4 : squarePerimeterVertex a (m : ℤ) ((4 * m : ℕ) : ℤ) = (a, a) := by
    simp only [squarePerimeterVertex, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> apply Prod.ext <;> omega
  constructor
  · unfold squarePerimeterWalk
    rw [List.head?_map, List.head?_range, if_neg (by omega : 4 * m + 1 ≠ 0)]
    change some (squarePerimeterVertex a (m : ℤ) 0) = some (a, a)
    rw [squarePerimeterVertex, if_pos h0, add_zero]
  · simpa [squarePerimeterWalk, List.getLast?_range] using congrArg some h4

theorem squarePerimeterWalk_nodup_dropLast (a : ℤ) (m : ℕ) (hm : 0 < m) :
    (squarePerimeterWalk a m).dropLast.Nodup := by
  unfold squarePerimeterWalk
  rw [List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat]
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj he
  rw [List.mem_range] at hi hj
  have hij := squarePerimeterVertex_inj a (m : ℤ) (by omega)
    (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega) he
  exact Int.ofNat_inj.mp hij

private lemma exists_squarePerimeterVertex_eq (a m : ℤ) (hm : 0 < m)
    (v : Lattice) (hv : v ∈ squarePerimeter a m) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 4 * m ∧ squarePerimeterVertex a m i = v := by
  rcases v with ⟨x,y⟩
  rcases hv with ⟨hbox, hper⟩
  change a ≤ x ∧ x ≤ a + m ∧ a ≤ y ∧ y ≤ a + m at hbox
  change x = a ∨ x = a + m ∨ y = a ∨ y = a + m at hper
  rcases hper with hx | hx | hy | hy
  · refine ⟨4 * m - (y - a), by omega, by omega, ?_⟩
    simp only [squarePerimeterVertex]
    split_ifs <;> apply Prod.ext <;> omega
  · refine ⟨m + (y - a), by omega, by omega, ?_⟩
    simp only [squarePerimeterVertex]
    split_ifs <;> apply Prod.ext <;> omega
  · refine ⟨x - a, by omega, by omega, ?_⟩
    simp only [squarePerimeterVertex]
    split_ifs <;> apply Prod.ext <;> omega
  · refine ⟨2 * m + (a + m - x), by omega, by omega, ?_⟩
    simp only [squarePerimeterVertex]
    split_ifs <;> apply Prod.ext <;> omega

/-- The simple perimeter circuit visits exactly the specified trace faces. -/
theorem mem_squarePerimeterWalk_iff (a : ℤ) (m : ℕ) (hm : 0 < m) (v : Lattice) :
    v ∈ squarePerimeterWalk a m ↔ v ∈ squarePerimeter a (m : ℤ) := by
  simp only [squarePerimeterWalk, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact squarePerimeterVertex_mem a (m : ℤ) (i : ℤ) (by omega) (by omega)
  · intro hv
    obtain ⟨i, hlow, hup, he⟩ := exists_squarePerimeterVertex_eq a (m : ℤ) (by omega) v hv
    refine ⟨i.toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hlow]
    exact he

/-- The positions of the even circuit around an inner square of odd width.
An odd face of an ordinary side is replaced by its outward neighbor.
Both outward neighbors occur at each odd corner. -/
def squareEvenBoundaryVertex (a m i : ℤ) : Lattice :=
  if i < m + 1 then
    (a + i, if i % 2 = 0 then a else a - 1)
  else if i < 2 * m + 1 then
    let j := i - (m + 1)
    (if j % 2 = 0 then a + m + 1 else a + m, a + j)
  else if i < 3 * m + 2 then
    let j := i - (2 * m + 1)
    (a + m - j, if j % 2 = 0 then a + m else a + m + 1)
  else
    let j := i - (3 * m + 2)
    (if j % 2 = 0 then a - 1 else a, a + m - j)

private lemma squareEvenBoundaryVertex_mem (a m i : ℤ) (hm : 0 < m)
    (hodd : m % 2 = 1) (hi : 0 ≤ i) (hi' : i ≤ 4 * m + 2) :
    squareEvenBoundaryVertex a m i ∈ squareEvenBoundary a m := by
  simp only [squareEvenBoundaryVertex]
  split_ifs <;> simp [squareEvenBoundary, squareOuterEvenFaces, squarePerimeter,
    squareFaces, EvenVertex, Int.even_iff] <;> omega

set_option maxHeartbeats 2000000 in
private lemma squareEvenBoundaryVertex_adjacent_succ (a m i : ℤ)
    (hodd : m % 2 = 1) (hi' : i < 4 * m + 2) :
    let u := squareEvenBoundaryVertex a m i
    let v := squareEvenBoundaryVertex a m (i + 1)
    |v.1 - u.1| = 1 ∧ |v.2 - u.2| = 1 := by
  dsimp only [squareEvenBoundaryVertex]
  split_ifs <;> dsimp only <;> simp only [abs_eq (by decide : (0 : ℤ) ≤ 1)] <;> omega

private lemma squareEvenBoundaryVertex_inj (a m : ℤ)
    (hodd : m % 2 = 1) {i j : ℤ} (hi : 0 ≤ i) (hi' : i < 4 * m + 2)
    (hj : 0 ≤ j) (hj' : j < 4 * m + 2)
    (he : squareEvenBoundaryVertex a m i = squareEvenBoundaryVertex a m j) : i = j := by
  -- The side and its varying entry determine the index.
  let index (v : Lattice) : ℤ :=
    if v.2 ≤ a ∧ v.1 ≤ a + m then v.1 - a
    else if a + m ≤ v.1 ∧ v.2 < a + m then (m + 1) + (v.2 - a)
    else if a + m ≤ v.2 ∧ a ≤ v.1 then (2 * m + 1) + (a + m - v.1)
    else (3 * m + 2) + (a + m - v.2)
  have index_vertex (k : ℤ) (hk : 0 ≤ k) (hk' : k < 4 * m + 2) :
      index (squareEvenBoundaryVertex a m k) = k := by
    have hm : 0 < m := by omega
    dsimp only [squareEvenBoundaryVertex]
    split
    · simp only [index]
      rw [if_pos (by split <;> omega)]
      omega
    · split
      · simp only [index]
        rw [if_neg (by split <;> omega), if_pos (by split <;> omega)]
        omega
      · split
        · simp only [index]
          rw [if_neg (by split <;> omega), if_neg (by split <;> omega),
            if_pos (by split <;> omega)]
          omega
        · simp only [index]
          rw [if_neg (by split <;> omega), if_neg (by split <;> omega),
            if_neg (by split <;> omega)]
          omega
  simpa only [index_vertex i hi hi', index_vertex j hj hj'] using congrArg index he

/-- The explicit closed even circuit with diagonal unit steps. -/
def squareEvenBoundaryWalk (a : ℤ) (m : ℕ) : List Lattice :=
  (List.range (4 * m + 3)).map (fun i : ℕ => squareEvenBoundaryVertex a (m : ℤ) (i : ℤ))

private lemma int_mod_two_eq_one_of_odd {m : ℕ} (h : Odd m) : (m : ℤ) % 2 = 1 := by
  obtain ⟨k, hk⟩ := h
  omega

theorem squareEvenBoundaryWalk_isChain (a : ℤ) (m : ℕ) (hm : Odd m) :
    (squareEvenBoundaryWalk a m).IsChain
      (fun u v => |v.1 - u.1| = 1 ∧ |v.2 - u.2| = 1) := by
  have hodd := int_mod_two_eq_one_of_odd hm
  unfold squareEvenBoundaryWalk
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, Nat.cast_add, Nat.cast_one]
  exact squareEvenBoundaryVertex_adjacent_succ a (m : ℤ) (i : ℤ) hodd (by omega)

theorem squareEvenBoundaryWalk_endpoints (a : ℤ) (m : ℕ) (hm : Odd m) :
    (squareEvenBoundaryWalk a m).head? = some (a, a) ∧
      (squareEvenBoundaryWalk a m).getLast? = some (a, a) := by
  have hodd := int_mod_two_eq_one_of_odd hm
  have hstart : squareEvenBoundaryVertex a (m : ℤ) 0 = (a, a) := by
    simp only [squareEvenBoundaryVertex]
    split_ifs <;> apply Prod.ext <;> omega
  have hend : squareEvenBoundaryVertex a (m : ℤ) ((4 * m + 2 : ℕ) : ℤ) = (a, a) := by
    simp only [squareEvenBoundaryVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    split_ifs <;> apply Prod.ext <;> omega
  constructor
  · unfold squareEvenBoundaryWalk
    rw [List.head?_map, List.head?_range, if_neg (by omega : 4 * m + 3 ≠ 0)]
    change some (squareEvenBoundaryVertex a (m : ℤ) 0) = some (a, a)
    rw [hstart]
  · simpa [squareEvenBoundaryWalk, List.getLast?_range,
      show 4 * m + 3 - 1 = 4 * m + 2 by omega] using congrArg some hend

theorem squareEvenBoundaryWalk_nodup_dropLast (a : ℤ) (m : ℕ) (hm : Odd m) :
    (squareEvenBoundaryWalk a m).dropLast.Nodup := by
  have hodd := int_mod_two_eq_one_of_odd hm
  unfold squareEvenBoundaryWalk
  rw [show 4 * m + 3 = (4 * m + 2) + 1 by omega, List.range_succ,
    List.map_append, List.map_singleton, List.dropLast_concat]
  apply (List.nodup_map_iff_inj_on List.nodup_range).mpr
  intro i hi j hj he
  rw [List.mem_range] at hi hj
  have hij := squareEvenBoundaryVertex_inj a (m : ℤ) hodd
    (i := (i : ℤ)) (j := (j : ℤ)) (by omega) (by omega) (by omega) (by omega) he
  exact Int.ofNat_inj.mp hij

theorem mem_squareEvenBoundary_of_mem_walk (a : ℤ) (m : ℕ) (hm : Odd m) {v : Lattice}
    (hv : v ∈ squareEvenBoundaryWalk a m) : v ∈ squareEvenBoundary a (m : ℤ) := by
  have hodd := int_mod_two_eq_one_of_odd hm
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  rw [List.mem_range] at hi
  exact squareEvenBoundaryVertex_mem a (m : ℤ) (i : ℤ) (by omega) hodd (by omega) (by omega)

private lemma exists_squareEvenBoundaryVertex_eq (a m : ℤ) (hm : 0 < m) (hodd : m % 2 = 1)
    (v : Lattice) (hv : v ∈ squareEvenBoundary a m) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ 4 * m + 2 ∧ squareEvenBoundaryVertex a m i = v := by
  rcases v with ⟨x,y⟩
  rcases hv with hext | ⟨hper,he⟩
  · rcases hext with ⟨he, hside | hside⟩
    · rcases hside with ⟨hx | hx, hy₁, hy₂⟩
      · refine ⟨3 * m + 2 + (a + m - y), by omega, by omega, ?_⟩
        change Even (x + y) at he
        rw [Int.even_iff] at he
        simp only [squareEvenBoundaryVertex]
        split_ifs <;> apply Prod.ext <;> omega
      · refine ⟨m + 1 + (y - a), by omega, by omega, ?_⟩
        change Even (x + y) at he
        rw [Int.even_iff] at he
        simp only [squareEvenBoundaryVertex]
        split_ifs <;> apply Prod.ext <;> omega
    · rcases hside with ⟨hy | hy, hx₁, hx₂⟩
      · refine ⟨x - a, by omega, by omega, ?_⟩
        change Even (x + y) at he
        rw [Int.even_iff] at he
        simp only [squareEvenBoundaryVertex]
        split_ifs <;> apply Prod.ext <;> omega
      · refine ⟨2 * m + 1 + (a + m - x), by omega, by omega, ?_⟩
        change Even (x + y) at he
        rw [Int.even_iff] at he
        simp only [squareEvenBoundaryVertex]
        split_ifs <;> apply Prod.ext <;> omega
  · rcases hper with ⟨hbox, h⟩
    change a ≤ x ∧ x ≤ a + m ∧ a ≤ y ∧ y ≤ a + m at hbox
    change x = a ∨ x = a + m ∨ y = a ∨ y = a + m at h
    change Even (x + y) at he
    rw [Int.even_iff] at he
    rcases h with hx | hx | hy | hy
    · refine ⟨3 * m + 2 + (a + m - y), by omega, by omega, ?_⟩
      simp only [squareEvenBoundaryVertex]
      split_ifs <;> apply Prod.ext <;> omega
    · refine ⟨m + 1 + (y - a), by omega, by omega, ?_⟩
      simp only [squareEvenBoundaryVertex]
      split_ifs <;> apply Prod.ext <;> omega
    · refine ⟨x - a, by omega, by omega, ?_⟩
      simp only [squareEvenBoundaryVertex]
      split_ifs <;> apply Prod.ext <;> omega
    · refine ⟨2 * m + 1 + (a + m - x), by omega, by omega, ?_⟩
      simp only [squareEvenBoundaryVertex]
      split_ifs <;> apply Prod.ext <;> omega

theorem mem_squareEvenBoundaryWalk_iff (a : ℤ) (m : ℕ) (hm : Odd m) (v : Lattice) :
    v ∈ squareEvenBoundaryWalk a m ↔ v ∈ squareEvenBoundary a (m : ℤ) := by
  refine ⟨mem_squareEvenBoundary_of_mem_walk a m hm, ?_⟩
  intro hv
  have hodd := int_mod_two_eq_one_of_odd hm
  obtain ⟨i, hi, hi', h⟩ := exists_squareEvenBoundaryVertex_eq a (m : ℤ) (by omega) hodd v hv
  apply List.mem_map.mpr
  refine ⟨i.toNat, List.mem_range.mpr (by omega), ?_⟩
  simpa only [Int.toNat_of_nonneg hi] using h

/-- The southwest-corner indexing places the face centres in the square
of radius `2*n + 2` in the physical coordinates of the paper. -/
theorem dkklmSquare_faceCentres_in_ball (n : ℕ) (v : Lattice)
    (hv : v ∈ squareEvenDomainFaces (-(2 * (n : ℤ) + 1)) (4 * (n : ℤ) + 1)) :
    |(v.1 : ℝ) + 1 / 2| ≤ 2 * (n : ℝ) + 2 ∧
      |(v.2 : ℝ) + 1 / 2| ≤ 2 * (n : ℝ) + 2 := by
  have h := squareEvenDomainFaces_le_outerSquare (-(2 * (n : ℤ) + 1)) (4 * (n : ℤ) + 1) hv
  change -(2 * (n : ℤ) + 1) - 1 ≤ v.1 ∧
      v.1 ≤ -(2 * (n : ℤ) + 1) - 1 + (4 * (n : ℤ) + 1 + 2) ∧
      -(2 * (n : ℤ) + 1) - 1 ≤ v.2 ∧
      v.2 ≤ -(2 * (n : ℤ) + 1) - 1 + (4 * (n : ℤ) + 1 + 2) at h
  have h₁ : -(2 * (n : ℝ) + 1) - 1 ≤ (v.1 : ℝ) := by exact_mod_cast h.1
  have h₂ : (v.1 : ℝ) ≤ -(2 * (n : ℝ) + 1) - 1 + (4 * (n : ℝ) + 1 + 2) := by
    exact_mod_cast h.2.1
  have h₃ : -(2 * (n : ℝ) + 1) - 1 ≤ (v.2 : ℝ) := by exact_mod_cast h.2.2.1
  have h₄ : (v.2 : ℝ) ≤ -(2 * (n : ℝ) + 1) - 1 + (4 * (n : ℝ) + 1 + 2) := by
    exact_mod_cast h.2.2.2
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The rectangle bounded by the ordinary perimeter, in physical
face-centre coordinates, contains the entire square of radius `2*n`
in its interior. -/
theorem dkklmSquare_ball_inside_rectangle (n : ℕ) (x : ℝ × ℝ)
    (hx : |x.1| ≤ 2 * (n : ℝ)) (hy : |x.2| ≤ 2 * (n : ℝ)) :
    -(2 * (n : ℝ) + 1) + 1 / 2 < x.1 ∧ x.1 < 2 * (n : ℝ) + 1 / 2 ∧
      -(2 * (n : ℝ) + 1) + 1 / 2 < x.2 ∧ x.2 < 2 * (n : ℝ) + 1 / 2 := by
  obtain ⟨hxl, hxu⟩ := abs_le.mp hx
  obtain ⟨hyl, hyu⟩ := abs_le.mp hy
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma squareOuterCorner_diagonalAdjacent_unique (a m : ℤ)
    {v u w : Lattice}
    (hv : (v.1 = a - 1 ∨ v.1 = a + m + 1) ∧ (v.2 = a - 1 ∨ v.2 = a + m + 1))
    (hu : u ∈ squareFaces (a - 1) (m + 2)) (hw : w ∈ squareFaces (a - 1) (m + 2))
    (hvu : |u.1 - v.1| = 1 ∧ |u.2 - v.2| = 1)
    (hvw : |w.1 - v.1| = 1 ∧ |w.2 - v.2| = 1) : u = w := by
  simp only [squareFaces, Set.mem_ofPred_eq] at hu hw
  simp only [abs_eq (by decide : (0 : ℤ) ≤ 1)] at hvu hvw
  apply Prod.ext <;> omega

/-- Every even simple diagonal circuit with vertices in the outer square
uses only the proposed domain faces. The corner exclusion holds because an
outer corner has at most one diagonal neighbor in that square. -/
theorem mem_squareEvenDomainFaces_of_mem_diagonalCycle (a m : ℤ) (hm : 0 ≤ m)
    {V : Set Lattice} (hV : V ⊆ squareFaces (a - 1) (m + 2))
    (hEven : ∀ v ∈ V, EvenVertex v)
    (G : SimpleGraph V)
    (hDiag : ∀ (u v : V), G.Adj u v →
      |v.1.1 - u.1.1| = 1 ∧ |v.1.2 - u.1.2| = 1)
    {v : V} {p : G.Walk v v} (hp : p.IsCycle)
    {u : V} (hu : u ∈ p.support) : u.1 ∈ squareEvenDomainFaces a m := by
  have hnot : ¬ ((u.1.1 = a - 1 ∨ u.1.1 = a + m + 1) ∧
      (u.1.2 = a - 1 ∨ u.1.2 = a + m + 1)) := by
    intro hc
    let q := p.rotate u hu
    have hq : q.IsCycle := hp.rotate hu
    have h₁ := hDiag u q.snd (q.adj_snd hq.not_nil)
    have h₂ := hDiag u q.penultimate (q.adj_penultimate hq.not_nil).symm
    have he := squareOuterCorner_diagonalAdjacent_unique a m hc
      (hV q.snd.2) (hV q.penultimate.2) h₁ h₂
    exact hq.snd_ne_penultimate (Subtype.ext he)
  have hu₀ := hV u.2
  have hu₁ := hEven u.1 u.2
  by_cases hinner : u.1 ∈ squareFaces a m
  · exact Or.inl hinner
  · refine Or.inr ⟨hu₁, ?_⟩
    simp only [squareFaces, Set.mem_ofPred_eq] at hu₀ hinner
    by_cases hx : a ≤ u.1.1 ∧ u.1.1 ≤ a + m
    · exact Or.inr ⟨by omega, hx⟩
    · exact Or.inl ⟨by omega, by omega⟩

/-- The ordinary perimeter circuit has the bounded trace on the actual
finite uniform square law constructed above. -/
theorem squarePerimeterWalk_abs_le_one_real (a : ℤ) (m : ℕ) (hm : 0 < m) :
    letI : Fintype (squareEvenDomainFaces a (m : ℤ)) := Fintype.ofFinite _
    letI : Admissible (squareEvenZeroBoundary a (m : ℤ)).data :=
      squareEvenZeroBoundary_admissible a (m : ℤ) (by omega)
    (planarSignedUniformMeasure (squareEvenZeroBoundary a (m : ℤ)).data).real
      {g | ∀ v : squareEvenDomainFaces a (m : ℤ), v.1 ∈ squarePerimeterWalk a m → |g.1.1 v| ≤ 1} =
    1 := by
  simpa only [mem_squarePerimeterWalk_iff a m hm] using
    squarePerimeter_abs_le_one_real a (m : ℤ) (by omega)


end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
