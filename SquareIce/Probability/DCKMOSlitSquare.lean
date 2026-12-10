import SquareIce.Probability.DCKMOSlitExcursion
import SquareIce.Probability.DCKMORectangularQuad
import SquareIce.Probability.DCKMOHeightTransport

/-!
# The square comparison in DCKMO Lemma 3.5

The comparison square has its bottom and top on the two strip rows.
Reflection in its descending diagonal exchanges the vertical and
horizontal boundary arcs and preserves the parity of the faces.
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.RaySpinkaPlanarFKG
open SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private def squareDiagonalReflection (r : ℤ) (x : Lattice) : Lattice :=
  (r - x.2, r - x.1)

private theorem squareDiagonalReflection_involutive (r : ℤ) :
    Function.Involutive (squareDiagonalReflection r) := by
  intro x
  exact Prod.ext (sub_sub_cancel r x.1) (sub_sub_cancel r x.2)

private theorem squareDiagonalReflection_adj (r : ℤ) (x y : Lattice) :
    ColoringAdjacent (squareDiagonalReflection r x) (squareDiagonalReflection r y) ↔
      ColoringAdjacent x y := by
  simp only [ColoringAdjacent, squareDiagonalReflection, east, north, Prod.ext_iff]
  omega

private theorem squareDiagonalReflection_mem_corners (r : ℤ) (x p : Lattice) :
    squareDiagonalReflection (r + 1) p ∈ faceCorners (squareDiagonalReflection r x) ↔ p ∈ faceCorners x := by
  simp only [faceCorners, squareDiagonalReflection, east, north,
    Set.mem_insert_iff, Set.mem_singleton_iff, Prod.ext_iff]
  omega

private theorem squareDiagonalReflection_mem_primal (l : ℤ) (n : ℕ) (p : Lattice) :
    squareDiagonalReflection (l + n + 1) p ∈ rectangularPrimalCells l (l + n) 0 n ↔
      p ∈ rectangularPrimalCells l (l + n) 0 n := by
  simp only [rectangularPrimalCells, Set.mem_prod, Set.mem_Ioc, squareDiagonalReflection]
  omega

private def squareDiagonalIso (l : ℤ) (n : ℕ) :
    generatedFaceGraph (rectangularPrimalCells l (l + n) 0 n) ≃g
      generatedFaceGraph (rectangularPrimalCells l (l + n) 0 n) := by
  let W := rectangularPrimalCells l (l + n) 0 n
  let r : ℤ := l + n
  let f (u : generatedFaceDomain W) : generatedFaceDomain W :=
    ⟨squareDiagonalReflection r u.1, by
      obtain ⟨p, hp, hpW⟩ := u.2
      exact ⟨squareDiagonalReflection (r + 1) p, (squareDiagonalReflection_mem_corners r u.1 p).mpr hp,
        (squareDiagonalReflection_mem_primal l n p).mpr hpW⟩⟩
  have hi (u : generatedFaceDomain W) : f (f u) = u :=
    Subtype.ext (squareDiagonalReflection_involutive r u.1)
  refine ⟨⟨f, f, hi, hi⟩, ?_⟩
  intro u v
  change generatedFaceAdjacent W (f u).1 (f v).1 ↔ generatedFaceAdjacent W u.1 v.1
  have hm (x y : generatedFaceDomain W) (h : generatedFaceAdjacent W x.1 y.1) :
      generatedFaceAdjacent W (f x).1 (f y).1 := by
    obtain ⟨hxy, p, hpx, hpy, hp⟩ := h
    exact ⟨(squareDiagonalReflection_adj r x.1 y.1).mpr hxy, squareDiagonalReflection (r + 1) p,
      (squareDiagonalReflection_mem_corners r x.1 p).mpr hpx,
      (squareDiagonalReflection_mem_corners r y.1 p).mpr hpy,
      (squareDiagonalReflection_mem_primal l n p).mpr hp⟩
  constructor
  · intro h
    simpa only [hi] using hm (f u) (f v) h
  · exact hm u v

private theorem squareDiagonalIso_boundary (l : ℤ) (n : ℕ)
    (u : generatedFaceDomain (rectangularPrimalCells l (l + n) 0 n)) :
    squareDiagonalIso l n u ∈ generatedFaceBoundary _ ↔ u ∈ generatedFaceBoundary _ := by
  let r : ℤ := l + n
  change (¬ faceCorners (squareDiagonalReflection r u.1) ⊆ rectangularPrimalCells l r 0 n) ↔
    ¬ faceCorners u.1 ⊆ rectangularPrimalCells l r 0 n
  apply not_congr
  constructor
  · intro h p hp
    exact (squareDiagonalReflection_mem_primal l n p).mp
      (h ((squareDiagonalReflection_mem_corners r u.1 p).mpr hp))
  · intro h p hp
    have he := squareDiagonalReflection_involutive (r + 1) p
    have hp' : squareDiagonalReflection (r + 1) (squareDiagonalReflection (r + 1) p) ∈
        faceCorners (squareDiagonalReflection r u.1) := by rw [he]; exact hp
    exact (squareDiagonalReflection_mem_primal l n p).mp
      (h ((squareDiagonalReflection_mem_corners r u.1 _).mp hp'))

private theorem generatedFaceDomain_square_subset (l : ℤ) (n : ℕ) :
    generatedFaceDomain (rectangularPrimalCells l (l + n) 0 n) ⊆
      Set.Icc l (l + n) ×ˢ Set.Icc (0 : ℤ) n := by
  rintro x ⟨p, hp, h⟩
  simp only [rectangularPrimalCells, Set.mem_prod, Set.mem_Ioc] at h
  change (l ≤ x.1 ∧ x.1 ≤ l + n) ∧ (0 ≤ x.2 ∧ x.2 ≤ n)
  simp only [faceCorners, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> (try dsimp only [east, north] at h) <;> omega

private theorem ambientGeneratedFaceBoundaryEdges_congr {V W : Set Lattice}
    [v : Fintype V] [w : Fintype W] (h : V = W) :
    ambientGeneratedFaceBoundaryEdges V = ambientGeneratedFaceBoundaryEdges W := by
  subst W
  cases Subsingleton.elim v w
  rfl

private theorem square_horizontal_low_bound (l : ℤ) {n : ℕ} (hn : 1 < n)
    {W : Set Lattice} (hW : W = rectangularPrimalCells l (l + n) 0 n)
    [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) {K t : ℤ}
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K)
    (hsmall : ∀ x : generatedFaceDomain W, x.1.1 = l ∨ x.1.1 = l + n → X.ξ x ≤ 1)
    (ht : K + 1 ≤ 2 * t) :
    (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
      {g | Crossing Set.univ {x | x.1.1 = l} {x | x.1.1 = l + n}
        (generatedFaceGraph W).Adj (fun x => g.1.1 x ≤ t)} := by
  classical
  subst W
  let r : ℤ := l + n
  let W := rectangularPrimalCells l r 0 n
  let D := generatedFaceDomain W
  let ab : latticeGraph.Walk (l, 0) (l, (n : ℤ)) := (stripColumnCrossing l hn).walk
  let bc := stripRowPath (a := (l, (n : ℤ))) (b := (r, (n : ℤ))) (by omega : l ≤ r) rfl
  let cd : latticeGraph.Walk (r, (n : ℤ)) (r, 0) := (stripColumnCrossing r hn).walk.reverse
  let da := (stripRowPath (a := (l, (0 : ℤ))) (b := (r, (0 : ℤ))) (by omega : l ≤ r) rfl).reverse
  let γ := rectangleBoundaryWalk l r hn (by dsimp only [r]; omega)
  have hγ := rectangleBoundaryWalk_isCycle l r hn (by dsimp only [r]; omega)
  have hγW : latticeCycleInterior γ = W := rectangleBoundaryWalk_interior l r hn (by dsimp only [r]; omega)
  have heq : ab.append (bc.append (cd.append da)) = γ :=
    Walk.append_assoc ab bc (cd.append da)
  let _ : Fintype (latticeCycleInterior γ) := (latticeCycleInterior_finite γ).fintype
  have hE : (ab.append (bc.append (cd.append da))).edges.toFinset = ambientGeneratedFaceBoundaryEdges W := by
    rw [heq]
    exact (ambientGeneratedFaceBoundaryEdges_latticeCycleInterior γ hγ.isTrail).symm.trans
      (ambientGeneratedFaceBoundaryEdges_congr hγW)
  have hbox (x : D) : l ≤ x.1.1 ∧ x.1.1 ≤ r ∧ 0 ≤ x.1.2 ∧ x.1.2 ≤ n := by
    have h := generatedFaceDomain_square_subset l n x.2
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hab' (x : Lattice) : x ∈ ab.support ↔ x.1 = l ∧ x.2 ∈ Set.Icc (0 : ℤ) n :=
    stripColumnCrossing_support l hn x
  have hcd' (x : Lattice) : x ∈ cd.support ↔ x.1 = r ∧ x.2 ∈ Set.Icc (0 : ℤ) n := by
    let p : latticeGraph.Walk (r, 0) (r, (n : ℤ)) := (stripColumnCrossing r hn).walk
    change x ∈ p.reverse.support ↔ _
    rw [Walk.support_reverse, List.mem_reverse]
    exact stripColumnCrossing_support r hn x
  have hbc' (x : Lattice) : x ∈ bc.support ↔ x.1 ∈ Set.Icc l r ∧ x.2 = n :=
    mem_stripRowPath_support (a := (l, (n : ℤ))) (b := (r, (n : ℤ))) (by omega : l ≤ r) rfl x
  have hda' (x : Lattice) : x ∈ da.support ↔ x.1 ∈ Set.Icc l r ∧ x.2 = 0 := by
    unfold da
    rw [Walk.support_reverse, List.mem_reverse]
    exact mem_stripRowPath_support (a := (l, (0 : ℤ))) (b := (r, (0 : ℤ))) (by omega : l ≤ r) rfl x
  let R := squareDiagonalIso l n
  have hRab (x : D) : (R x).1 ∈ bc.support ↔ x.1 ∈ ab.support := by
    rw [hbc', hab']
    change (l ≤ r - x.1.2 ∧ r - x.1.2 ≤ r) ∧ (r - x.1.1 = n) ↔
      x.1.1 = l ∧ (0 ≤ x.1.2 ∧ x.1.2 ≤ n)
    dsimp only [r]
    omega
  have hRcd (x : D) : (R x).1 ∈ da.support ↔ x.1 ∈ cd.support := by
    rw [hda', hcd']
    change (l ≤ r - x.1.2 ∧ r - x.1.2 ≤ r) ∧ (r - x.1.1 = 0) ↔
      x.1.1 = r ∧ (0 ≤ x.1.2 ∧ x.1.2 ≤ n)
    dsimp only [r]
    omega
  have hξ (x : D) (hx : x ∈ generatedFaceBoundary W) : X.ξ x + X.ξ (R x) ≤ 2 * t := by
    have hRx := (squareDiagonalIso_boundary l n x).mpr hx
    have h1 := hcap x (hXB.symm ▸ hx)
    have h2 := hcap (R x) (hXB.symm ▸ hRx)
    let u : generatedFaceDomain (latticeCycleInterior γ) := ⟨x.1, hγW.symm ▸ x.2⟩
    have hu : u ∈ generatedFaceBoundary (latticeCycleInterior γ) := by
      change ¬ faceCorners x.1 ⊆ latticeCycleInterior γ
      rw [hγW]
      exact hx
    have hs : x.1 ∈ γ.support := (mem_generatedFaceBoundary_latticeCycleInterior_iff γ hγ u).mp hu
    have hs' := (congrArg Walk.support heq).symm ▸ hs
    change x.1 ∈ (ab.append (bc.append (cd.append da))).support at hs'
    simp only [Walk.mem_support_append_iff, hab', hbc', hcd', hda'] at hs'
    rcases hs' with h | h | h | h
    · exact (add_le_add (hsmall x (.inl h.1)) h2).trans (by omega)
    · have hR : (R x).1.1 = l := by
        change r - x.1.2 = l
        dsimp only [r]
        omega
      exact (add_le_add h1 (hsmall (R x) (.inl hR))).trans ht
    · exact (add_le_add (hsmall x (.inr h.1)) h2).trans (by omega)
    · have hR : (R x).1.1 = r := by
        change r - x.1.2 = r
        omega
      exact (add_le_add h1 (hsmall (R x) (.inr hR))).trans ht
  let C := ExactBoundaryHeight (generatedFaceGraph W) (fun x => x.1.1 + x.1.2)
    (generatedFaceBoundary W) X.ξ
  let e := generatedFaceExactBoundaryEquivSigned X hXB
  let _ : Finite C := Finite.of_equiv (SignedHom X.data) e.symm
  let _ : Nonempty C := Nonempty.map e.symm inferInstance
  have hA : {x : D | x.1 ∈ ab.support} = {x : D | x.1.1 = l} :=
    Set.ext (fun x => (hab' x.1).trans (and_iff_left ⟨(hbox x).2.2.1, (hbox x).2.2.2⟩))
  have hB : {x : D | x.1 ∈ cd.support} = {x : D | x.1.1 = r} :=
    Set.ext (fun x => (hcd' x.1).trans (and_iff_left ⟨(hbox x).2.2.1, (hbox x).2.2.2⟩))
  have hs := generatedFaceQuad_one_half_le_low_crossing_of_ambient ab bc cd da
    (by intro h; have h' := congrArg Prod.fst h; change l = r at h'; omega)
    (by intro h; have h' := congrArg Prod.fst h; change r = l at h'; omega)
    (heq.symm ▸ hγ) hE R hRab hRcd (by
      intro x
      change ((r - x.1.2) + (r - x.1.1)) % 2 = (x.1.1 + x.1.2) % 2
      omega) (squareDiagonalIso_boundary l n) X.ξ t hξ
  rw [hA, hB, generatedFace_exactBoundary_mass_eq_measureReal X hXB
    (fun g => Crossing Set.univ {x | x.1.1 = l} {x | x.1.1 = r}
      (generatedFaceGraph W).Adj (fun x => g x ≤ t))] at hs
  exact hs

/-- A capped boundary with low values on the two fixed rows gives
a low crossing between those rows with probability at least one half. -/
theorem square_vertical_low_probability_ge_half (l : ℤ) {n : ℕ} (hn : 1 < n)
    {W : Set Lattice} (hW : W = rectangularPrimalCells l (l + n) 0 n)
    [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) {K t : ℤ}
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K)
    (hsmall : ∀ x : generatedFaceDomain W, x.1.2 = 0 ∨ x.1.2 = (n : ℤ) → X.ξ x ≤ 1)
    (ht : K + 1 ≤ 2 * t) :
    (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
      {g | Crossing Set.univ {x | x.1.2 = (n : ℤ)} {x | x.1.2 = 0}
        (planarGraph (generatedFaceDomain W)).Adj (fun x => g.1.1 x ≤ t)} := by
  classical
  subst W
  let D := generatedFaceDomain (rectangularPrimalCells l (l + n) 0 n)
  let R := squareDiagonalIso l n
  let Y : NonnegativeExactBoundary D :=
    ⟨X.B, X.ξ ∘ R, fun x hx => X.nonneg (R x) (by
      rw [hXB] at hx ⊢
      exact (squareDiagonalIso_boundary l n x).2 hx)⟩
  have hadj (x y : D) : ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (R x).1 (R y).1 :=
    (squareDiagonalReflection_adj (l + n) x.1 y.1).symm
  have hpar (x : D) : EvenVertex x.1 ↔ EvenVertex (R x).1 := by
    change Even (x.1.1 + x.1.2) ↔ Even ((l + (n : ℤ) - x.1.2) + (l + (n : ℤ) - x.1.1))
    constructor <;> rintro ⟨m, hm⟩ <;> exact ⟨l + (n : ℤ) - m, by omega⟩
  have hB (x : D) : x ∈ Y.B ↔ R x ∈ X.B := by
    change x ∈ X.B ↔ R x ∈ X.B
    rw [hXB]
    exact (squareDiagonalIso_boundary l n x).symm
  let e := GeneratedApplication.signedHomTransport R.toEquiv Y X hadj hpar hB (fun _ => rfl)
  let _ : Admissible Y.data :=
    ⟨Finite.of_equiv (SignedHom X.data) e.symm, Nonempty.map e.symm inferInstance⟩
  let P : Set (SignedHom X.data) :=
    {g | Crossing Set.univ {x | x.1.2 = (n : ℤ)} {x | x.1.2 = 0}
      (planarGraph D).Adj (fun x => g.1.1 x ≤ t)}
  change (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real P
  rw [← planarSignedUniformMeasure_real_preimage_equiv e P]
  refine (square_horizontal_low_bound l hn rfl Y (show Y.B = generatedFaceBoundary _ from hXB)
    (fun x hx => hcap (R x) ((hB x).mp hx)) (fun x hx => hsmall (R x) ?_) ht).trans ?_
  · change x.1.1 = l ∨ x.1.1 = l + (n : ℤ) at hx
    change (l + (n : ℤ) - x.1.1 = 0 ∨ l + (n : ℤ) - x.1.1 = (n : ℤ))
    omega
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro g ⟨γ, hnγ, hfirst, hlast, hs, hchain⟩
    have hnmap : γ.map R.toEquiv ≠ [] := fun he => hnγ (List.map_eq_nil_iff.mp he)
    refine ⟨γ.map R.toEquiv, hnmap, ?_, ?_, ?_, ?_⟩
    · rw [List.head_map]
      have hfirst' : (γ.head hnγ).1.1 = l := hfirst
      change l + (n : ℤ) - (γ.head hnγ).1.1 = (n : ℤ)
      omega
    · rw [List.getLast_map]
      have hlast' : (γ.getLast hnγ).1.1 = l + (n : ℤ) := hlast
      change l + (n : ℤ) - (γ.getLast hnγ).1.1 = 0
      omega
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨Set.mem_univ _, by
        change (e g).1.1 (R.toEquiv y) ≤ t
        rw [GeneratedApplication.signedHomTransport_apply]
        exact (hs y hy).2⟩
    · apply (List.isChain_map _).mpr
      exact hchain.imp (fun x y hx => (hadj x y).mp hx.1)

/-- The reflected form of the side-square comparison. The top and bottom
boundary values lie within one unit of the even upper bound. -/
theorem square_vertical_high_probability_ge_half (l : ℤ) {n : ℕ} (hn : 1 < n)
    {W : Set Lattice} (hW : W = rectangularPrimalCells l (l + n) 0 n)
    [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) {K t b : ℤ} (hKe : Even K)
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K)
    (hrows : ∀ x : generatedFaceDomain W, x.1.2 = 0 ∨ x.1.2 = (n : ℤ) → K - 1 ≤ X.ξ x)
    (ht : K + 1 ≤ 2 * t) (hb : b ≤ K - t) :
    (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure X.data).real
      (posCrossingEvent Set.univ {x | x.1.2 = (n : ℤ)} {x | x.1.2 = 0}
        (planarGraph (generatedFaceDomain W)).Adj (fun (g : SignedHom X.data) x => g.1.1 x) b) := by
  let Y := X.reflect K hcap
  let _ : Admissible Y.data := reflectAdmissible X K hcap hKe
  let e := reflectEquiv X K hcap hKe
  let P : Set (SignedHom Y.data) := {g | Crossing Set.univ {x | x.1.2 = (n : ℤ)} {x | x.1.2 = 0}
    (planarGraph (generatedFaceDomain W)).Adj (fun x => g.1.1 x ≤ t)}
  have h := square_vertical_low_probability_ge_half l hn hW Y
    (show Y.B = generatedFaceBoundary W from hXB)
    (K := K) (t := t)
    (fun x hx => by
      have hnn := X.nonneg x hx
      change K - X.ξ x ≤ K
      omega)
    (fun x hx => by
      have h := hrows x hx
      change K - X.ξ x ≤ 1
      omega) ht
  change (1 / 2 : ℝ) ≤ (planarSignedUniformMeasure Y.data).real P at h
  rw [← planarSignedUniformMeasure_real_preimage_equiv e P] at h
  refine h.trans (measureReal_mono ?_)
  rintro g ⟨γ, hnγ, ha, hz, hs, hc⟩
  refine ⟨γ, hnγ, ha, hz, fun x hx => ⟨(hs x hx).1, ?_⟩, hc⟩
  have hxt := (hs x hx).2
  change K - g.1.1 x ≤ t at hxt
  change b ≤ g.1.1 x
  omega

/-- A capped law on the comparison square has at most one half
probability of a high vertical crossing if its left and right
boundary values are low. -/
theorem slit_square_high_probability_le_half (l : ℤ) {n : ℕ} (hn : 1 < n)
    {W : Set Lattice} (hW : W = rectangularPrimalCells l (l + n) 0 n)
    [Fintype (generatedFaceDomain W)]
    (X : NonnegativeExactBoundary (generatedFaceDomain W)) [Admissible X.data]
    (hXB : X.B = generatedFaceBoundary W) {K t hi : ℤ}
    (hcap : ∀ x ∈ X.B, X.ξ x ≤ K)
    (hsmall : ∀ x : generatedFaceDomain W, x.1.1 = l ∨ x.1.1 = l + n → X.ξ x ≤ 1)
    (ht : K + 1 ≤ 2 * t) (hhi : t < hi) (S A B : Set (generatedFaceDomain W))
    (hA : ∀ x ∈ A, x.1.2 = 0) (hB : ∀ x ∈ B, x.1.2 = n) :
    (planarSignedUniformMeasure X.data).real
      (posCrossingEvent S A B (planarGraph (generatedFaceDomain W)).Adj
        (fun (g : SignedHom X.data) x => g.1.1 x) hi) ≤ 1 / 2 := by
  subst W
  let r : ℤ := l + n
  let W := rectangularPrimalCells l r 0 n
  let D := generatedFaceDomain W
  let μ := planarSignedUniformMeasure X.data
  let H := posCrossingEvent S A B (planarGraph D).Adj (fun (g : SignedHom X.data) x => g.1.1 x) hi
  let L := {g : SignedHom X.data | Crossing Set.univ {x | x.1.1 = l} {x | x.1.1 = r}
    (generatedFaceGraph W).Adj (fun x => g.1.1 x ≤ t)}
  have hL : (1 / 2 : ℝ) ≤ μ.real L := square_horizontal_low_bound l hn rfl X hXB hcap hsmall ht
  have hseparate : H ⊆ Lᶜ := by
    intro g hgH hgL
    obtain ⟨a, ha, b, hb, p, hp⟩ := exists_lattice_walk_of_planarCrossing
      (show Crossing S A B (planarGraph D).Adj (fun u => hi ≤ g.1.1 u) from hgH)
    have hL' : Crossing Set.univ {x : D | x.1.1 = l} {x | x.1.1 = r}
        (planarGraph D).Adj (fun x => g.1.1 x ≤ t) := by
      obtain ⟨path, hn, ha, hb, hpts, hchain⟩ := hgL
      exact ⟨path, hn, ha, hb, hpts, hchain.imp (fun _ _ h => h.1)⟩
    obtain ⟨u, hu, v, hv, q, hq⟩ := exists_lattice_walk_of_planarCrossing hL'
    obtain ⟨z, hzp, hzq⟩ := rectCrossings_intersect (show (0 : ℤ) < n by omega)
      p.bypass p.bypass_isPath.isTrail q (hA a ha) (hB b hb) hu hv
      (fun x hx => by
        obtain ⟨y, rfl, _, _⟩ := hp x (p.support_bypass_subset_support hx)
        exact generatedFaceDomain_square_subset l n y.2)
      (fun x hx => by
        obtain ⟨y, rfl, _, _⟩ := hq x hx
        exact generatedFaceDomain_square_subset l n y.2)
    obtain ⟨x, hx, _, hxhi⟩ := hp z (p.support_bypass_subset_support hzp)
    obtain ⟨y, hy, _, hylo⟩ := hq z hzq
    have he : x = y := Subtype.ext (hx.trans hy.symm)
    exact (not_le_of_gt hhi) (hxhi.trans (he.symm ▸ hylo))
  calc
    μ.real H ≤ μ.real Lᶜ := measureReal_mono hseparate
    _ = 1 - μ.real L := by rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
    _ ≤ 1 / 2 := by linarith

/-- The conditional one-half bound when both low paths stay strictly
between the left and right sides of the comparison square. -/
theorem slit_bounded_excursion_high_probability_le_half {n : ℕ} (hn : 1 < n)
    {L R : ClippedStripCrossing n} (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support) (l : ℤ)
    (hL : ∀ x ∈ L.walk.support, l < x.1 ∧ x.1 < l + n)
    (hR : ∀ x ∈ R.walk.support, l < x.1 ∧ x.1 < l + n)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)]
    (g : PlanarHeight (generatedFaceDomain V))
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support → g.1 x ≤ 1)
    {K t : ℤ} (hK : 1 ≤ K) (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ K)
    (ht : 2 < t) (hmargin : K + 1 ≤ 2 * (t - 3))
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hA : ∀ u ∈ A, u.1.2 = 0) (hB : ∀ v ∈ B, v.1.2 = n) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj (fun u => t ≤ f.1 u)) ≤ 1 / 2 := by
  classical
  let D := generatedFaceDomain V
  let r : ℤ := l + n
  let W := rectangularPrimalCells l r 0 n
  let E := generatedFaceDomain W
  have hDbox : D ⊆ Set.Icc (l + 1) (r - 1) ×ˢ Set.Icc (0 : ℤ) n := by
    change generatedFaceDomain V ⊆ _
    rw [hV]
    exact generatedFaceDomain_stripBetweenCycle_subset L.walk R.walk h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      (fun x hx => ⟨⟨by have := hL x hx; omega, by have := hL x hx; omega⟩, L.rows x hx⟩)
      (fun x hx => ⟨⟨by have := hR x hx; omega, by have := hR x hx; omega⟩, R.rows x hx⟩)
  have hVW : V ⊆ W := by
    intro u hu
    let v : Lattice := (u.1, u.2 - 1)
    have hv : v ∈ D := ⟨u, by
      have he : north v = u := Prod.ext rfl (by change u.2 - 1 + 1 = u.2; omega)
      rw [← he]
      simp [faceCorners], hu⟩
    obtain ⟨⟨hl, hr⟩, hy, htop⟩ := hDbox (show u ∈ D from ⟨u, by simp [faceCorners], hu⟩)
    have hbot := (hDbox hv).2.1
    change 0 ≤ u.2 - 1 at hbot
    change (l < u.1 ∧ u.1 ≤ r) ∧ (0 < u.2 ∧ u.2 ≤ n)
    exact ⟨⟨by omega, by omega⟩, by omega, htop⟩
  let i := Set.inclusion (generatedFaceDomain_mono hVW)
  have hEbox : E ⊆ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n := generatedFaceDomain_square_subset l n
  let _ : Fintype E := (((Set.finite_Icc l r).prod (Set.finite_Icc (0 : ℤ) n)).subset hEbox).fintype
  have hrowsV (x : Lattice) (hx : x ∈ D) : L.start.2 ≤ x.2 ∧ x.2 ≤ L.finish.2 := by
    simpa only [L.start_row, L.finish_row] using Set.mem_Icc.mp (hDbox hx).2
  have hrowsW (x : Lattice) (hx : x ∈ E) : L.start.2 ≤ x.2 ∧ x.2 ≤ L.finish.2 := by
    simpa only [L.start_row, L.finish_row] using Set.mem_Icc.mp (hEbox hx).2
  obtain ⟨X, hX, hXB, hXcap, hXout, _, hpush⟩ :=
    exists_slit_pushed_high_comparison L.walk R.walk (V := V) (W := W) h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      (L.betweenCycle_isCycle (by omega) h₀ h₁ hLR) hV hVW hrowsV hrowsW g hlo hK hcap
  let _ : Admissible X.data := hX
  have hsmall (x : E) (hx : x.1.1 = l ∨ x.1.1 = r) : X.ξ x ≤ 1 := by
    have h : x.1 ∉ D := fun hxD => by
      have ho := Set.mem_Icc.mp (hDbox hxD).1
      rcases hx with hx | hx <;> omega
    rw [hXout x h]
    simpa using levelFloorValue_le_add_one 0 x
  refine (hpush S A B t ht (fun u hu => (hA u hu).trans L.start_row.symm)).trans ?_
  exact slit_square_high_probability_le_half l hn (W := W) rfl X hXB hXcap hsmall hmargin
    (by omega : t - 3 < t - 2) (i '' S) (i '' A) (i '' B)
    (by rintro _ ⟨u, hu, rfl⟩; exact hA u hu) (by rintro _ ⟨v, hv, rfl⟩; exact hB v hv)

/-- The square comparison in DCKMO (3.8) at the original integer
levels and the exact uniform law between the low paths. -/
theorem slit_bounded_excursion_probability_le_half {n : ℕ} (hn : 1 < n)
    {L R : ClippedStripCrossing n} (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support) (l : ℤ)
    (hL : ∀ x ∈ L.walk.support, l < x.1 ∧ x.1 < l + n)
    (hR : ∀ x ∈ R.walk.support, l < x.1 ∧ x.1 < l + n)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)] (g : PlanarHeight (generatedFaceDomain V))
    {k : ℤ} (hk : 44 ≤ k)
    (hlo : ∀ x : generatedFaceDomain V, x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support → g.1 x ≤ k / 4)
    (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ k)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (S A B : Set (generatedFaceDomain V))
    (hA : ∀ u ∈ A, u.1.2 = 0) (hB : ∀ v ∈ B, v.1.2 = n) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing S A B (planarGraph (generatedFaceDomain V)).Adj
        (fun u => (3 * k + 3) / 4 ≤ f.1 u)) ≤ 1 / 2 := by
  apply slit_high_probability_le_half_of_even_translation g
    {x | x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support} hk hlo hcap S A B
  intro g' K t _ hK ht _ hmargin hlo' hcap' _ _
  exact slit_bounded_excursion_high_probability_le_half hn h₀ h₁ hLR l hL hR hV
    g' hlo' hK hcap' (by omega) (by omega) S A B hA hB

end SquareIce.RaySpinka.DCKMOBoundaryPushing
