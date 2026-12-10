import SquareIce.Probability.DCKMOBridgeFinite
import SquareIce.Probability.DCKMOHeightTransport

/-!
# The bridge in the middle of the infinite strip

We transfer the finite comparison from rectangles with rows
`[-n,2n]` to the strip laws with rows `[0,3n]`. Only the fixed
middle window is observed, so the finite probabilities converge.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing
open GeneratedApplication

/-- The reference height fixed on the boundary of a flat strip. -/
def flatStripReference (n : ℕ) (x : stripFaces n) : ℤ := flatFaceHeight x.1

theorem flatStripReference_isHeight (n : ℕ) : IsHeightOn (stripFaces n) (flatStripReference n) :=
  fun {_ _} h => (isHeight_iff_adjacent _).mp flatFaceHeight_isHeight _ _ h

theorem flatStripReference_parity (n : ℕ) (x : stripFaces n) :
    flatStripReference n x ≡ x.1.1 + x.1.2 [ZMOD 2] := flatFaceHeight_modEq x.1

theorem flatStripReference_bound (n : ℕ) (x : stripFaces n) (_ : x.1.2 = 0) :
    |flatStripReference n x| ≤ (1 : ℤ) := by
  exact (abs_of_nonneg (flatFaceHeight_bounds x.1).1).trans_le (flatFaceHeight_bounds x.1).2

/-- The finite-height domains with the middle strip starting at row zero. -/
def bridgeTallRectangle (l r : ℤ) (n : ℕ) : Set Lattice :=
  Set.Icc l r ×ˢ Set.Icc (-(n : ℤ)) (2 * (n : ℤ))

/-- Move the lowest row to zero. -/
def bridgeTallRectangleShift (l r : ℤ) (n : ℕ) :
    bridgeTallRectangle l r n ≃ stripRectangle l r (3 * n) where
  toFun x := ⟨(x.1.1, x.1.2 + n), x.2.1, by
    have hx : -(n : ℤ) ≤ x.1.2 ∧ x.1.2 ≤ 2 * (n : ℤ) := x.2.2
    change (0 : ℤ) ≤ x.1.2 + (n : ℤ) ∧ x.1.2 + (n : ℤ) ≤ ((3 * n : ℕ) : ℤ)
    omega⟩
  invFun x := ⟨(x.1.1, x.1.2 - n), x.2.1, by
    have hx : 0 ≤ x.1.2 ∧ x.1.2 ≤ ((3 * n : ℕ) : ℤ) := x.2.2
    change -(n : ℤ) ≤ x.1.2 - (n : ℤ) ∧ x.1.2 - (n : ℤ) ≤ 2 * (n : ℤ)
    omega⟩
  left_inv x := Subtype.ext (Prod.ext rfl (by change x.1.2 + (n : ℤ) - n = x.1.2; omega))
  right_inv x := Subtype.ext (Prod.ext rfl (by change x.1.2 - (n : ℤ) + n = x.1.2; omega))

private theorem bridgeTallRectangleShift_adj {l r : ℤ} {n : ℕ} (x y : bridgeTallRectangle l r n) :
    ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (bridgeTallRectangleShift l r n x).1
      (bridgeTallRectangleShift l r n y).1 := by
  change ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (x.1.1, x.1.2 + n) (y.1.1, y.1.2 + n)
  simp only [ColoringAdjacent, east, north, Prod.ext_iff]
  omega

private theorem bridgeTallRectangleShift_flat {l r : ℤ} {n : ℕ} (hne : Even (n : ℤ))
    (x : bridgeTallRectangle l r n) :
    flatFaceHeight x.1 = flatFaceHeight (bridgeTallRectangleShift l r n x).1 := by
  have he := Int.even_iff.mp hne
  change (x.1.1 + x.1.2) % 2 = (x.1.1 + (x.1.2 + n)) % 2
  omega

private def bridgeTallBoundary (l r : ℤ) (n : ℕ) :
    NonnegativeExactBoundary (bridgeTallRectangle l r n) :=
  ⟨{x | x.1.2 = -(n : ℤ) ∨ x.1.2 = 2 * (n : ℤ) ∨ x.1.1 = l ∨ x.1.1 = r},
    fun x => flatFaceHeight x.1, fun x _ => (flatFaceHeight_bounds x.1).1⟩

/-- The flat checkerboard trace on all four sides of a strip rectangle. -/
def flatExactStripBoundary (l r : ℤ) (n : ℕ) :
    NonnegativeExactBoundary (stripRectangle l r n) :=
  ⟨stripRectangleBoundary l r n, fun x => flatFaceHeight x.1, fun x _ => (flatFaceHeight_bounds x.1).1⟩

private theorem bridgeTallRectangleShift_boundary {l r : ℤ} {n : ℕ} (x : bridgeTallRectangle l r n) :
    x ∈ (bridgeTallBoundary l r n).B ↔ (bridgeTallRectangleShift l r n x) ∈ (flatExactStripBoundary l r (3 * n)).B := by
  change (x.1.2 = -(n : ℤ) ∨ x.1.2 = 2 * (n : ℤ) ∨ x.1.1 = l ∨ x.1.1 = r) ↔
    ((x.1.2 + n = 0 ∨ x.1.2 + n = ((3 * n : ℕ) : ℤ)) ∨ x.1.1 = l ∨ x.1.1 = r)
  omega

private theorem bridgeTallRectangleShift_parity {l r : ℤ} {n : ℕ} (hne : Even (n : ℤ))
    (x : bridgeTallRectangle l r n) :
    EvenVertex x.1 ↔ EvenVertex (bridgeTallRectangleShift l r n x).1 := by
  change Even (x.1.1 + x.1.2) ↔ Even
    ((bridgeTallRectangleShift l r n x).1.1 + (bridgeTallRectangleShift l r n x).1.2)
  rw [Int.even_iff, Int.even_iff]
  change flatFaceHeight x.1 = 0 ↔ flatFaceHeight (bridgeTallRectangleShift l r n x).1 = 0
  rw [bridgeTallRectangleShift_flat hne]

private theorem oddParityPropagating_bridgeTallRectangle {l r : ℤ} {n : ℕ} (hn : 0 < n)
    (hne : Even (n : ℤ)) : OddParityPropagating (bridgeTallRectangle l r n) := by
  let e := bridgeTallRectangleShift l r n
  have he := bridgeTallRectangleShift_parity (l := l) (r := r) hne
  intro x hx
  obtain ⟨y, hy, hxy⟩ := oddParityPropagating_stripRectangle (by omega : 0 < 3 * n) (e x)
    (fun h => hx ((he x).mpr h))
  refine ⟨e.symm y, (he _).mpr ?_, ?_⟩
  · change EvenVertex (e (e.symm y)).1
    rwa [Equiv.apply_symm_apply]
  · exact (bridgeTallRectangleShift_adj x (e.symm y)).mpr (by simpa only [e, Equiv.apply_symm_apply] using hxy)

/-- The middle window, with rows numbered from zero. -/
noncomputable def bridgeWindowHeight {n : ℕ} {l r : ℤ}
    (g : stripRectangle l r (3 * n) → ℤ) : Lattice → ℤ :=
  heightOnLattice (fun x : bridgeTallRectangle l r n => g (bridgeTallRectangleShift l r n x))

theorem bridgeWindowHeight_mono {n : ℕ} {l r : ℤ} :
    Monotone (bridgeWindowHeight (n := n) (l := l) (r := r)) := by
  classical
  intro f g hfg x
  by_cases hx : x ∈ bridgeTallRectangle l r n
  · simp only [bridgeWindowHeight, heightOnLattice, dif_pos hx]
    exact hfg _
  · simp only [bridgeWindowHeight, heightOnLattice, dif_neg hx, le_refl]

/-- The absolute heights in the middle window. -/
noncomputable def bridgeWindowAbsoluteHeight {n : ℕ} {l r : ℤ}
    (g : stripRectangle l r (3 * n) → ℤ) : Lattice → ℤ :=
  bridgeWindowHeight (fun x => |g x|)

private theorem stripRectangle_subset_tall {l r L R : ℤ} {n : ℕ} (hl : L ≤ l) (hr : r ≤ R) :
    stripRectangle l r n ⊆ bridgeTallRectangle L R n := by
  intro x hx
  have h₁ : l ≤ x.1 ∧ x.1 ≤ r := hx.1
  have h₂ : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := hx.2
  change (L ≤ x.1 ∧ x.1 ≤ R) ∧ (-(n : ℤ) ≤ x.2 ∧ x.2 ≤ 2 * (n : ℤ))
  omega

private theorem bridgeWindow_height_congr {n : ℕ} {l r L R : ℤ}
    (hl : L ≤ l) (hr : r ≤ R) (g : stripRectangle L R (3 * n) → ℤ) :
    ∀ x ∈ stripRectangle l r n,
      bridgeWindowHeight (g ∘ Set.inclusion (stripRectangle_subset (3 * n) hl hr)) x =
        bridgeWindowHeight g x := by
  intro x hx
  let a : bridgeTallRectangle l r n := ⟨x, stripRectangle_subset_tall le_rfl le_rfl hx⟩
  let b : bridgeTallRectangle L R n := ⟨x, stripRectangle_subset_tall hl hr hx⟩
  change bridgeWindowHeight _ a.1 = bridgeWindowHeight g b.1
  simp only [bridgeWindowHeight, heightOnLattice_apply]
  rfl

theorem highWindowCrossing_congr {l r : ℤ} {n : ℕ} {I : Set ℤ} {h g : Lattice → ℤ} {k : ℤ}
    (he : ∀ x ∈ stripRectangle l r n, h x = g x) :
    highWindowCrossing l r n I h k ↔ highWindowCrossing l r n I g k := by
  have ho {f₁ f₂ : Lattice → ℤ} (hfg : ∀ x ∈ stripRectangle l r n, f₁ x = f₂ x) :
      highWindowCrossing l r n I f₁ k → highWindowCrossing l r n I f₂ k := by
    rintro ⟨p, hp, hq, hh⟩
    refine ⟨p, hp, hq, fun x hx => ⟨(hh x hx).1, ?_⟩⟩
    have hb := (hh x hx).1
    rw [← hfg x ⟨⟨hb.1.le, hb.2.le⟩, p.rows x hx⟩]
    exact (hh x hx).2
  exact ⟨ho he, ho (fun x hx => (he x hx).symm)⟩

theorem stripBridge_congr {l r : ℤ} {n : ℕ} {I J : Set ℤ} {h g : Lattice → ℤ} {b : ℤ}
    (he : ∀ x ∈ stripRectangle l r n, h x = g x) :
    StripBridge l r n I J h b ↔ StripBridge l r n I J g b := by
  have ho {f₁ f₂ : Lattice → ℤ} (hfg : ∀ x ∈ stripRectangle l r n, f₁ x = f₂ x) :
      StripBridge l r n I J f₁ b → StripBridge l r n I J f₂ b := by
    rintro ⟨a, d, p, ha, hd, haI, hdJ, hp⟩
    refine ⟨a, d, p, ha, hd, haI, hdJ, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
    rw [← hfg x (hp x hx).1]
    exact (hp x hx).2
  exact ⟨ho he, ho (fun x hx => (he x hx).symm)⟩

private noncomputable def bridgeTallSignedEquiv {L R : ℤ} {n : ℕ}
    (hn : 0 < n) (hne : Even (n : ℤ)) :
    SignedHom (bridgeTallBoundary L R n).data ≃
      heightsWithTrace (flatExactStripBoundary L R (3 * n)).B (flatExactStripBoundary L R (3 * n)).ξ :=
  (signedHomTransport (bridgeTallRectangleShift L R n) (bridgeTallBoundary L R n)
    (flatExactStripBoundary L R (3 * n)) bridgeTallRectangleShift_adj (bridgeTallRectangleShift_parity hne)
    bridgeTallRectangleShift_boundary (bridgeTallRectangleShift_flat hne)).trans
    (stripExactBoundaryEquivSigned (by omega : 0 < 3 * n) (flatExactStripBoundary L R (3 * n))).symm

private theorem bridgeTallSignedEquiv_apply {L R : ℤ} {n : ℕ} (hn : 0 < n) (hne : Even (n : ℤ))
    (g : SignedHom (bridgeTallBoundary L R n).data) (x : bridgeTallRectangle L R n) :
    (bridgeTallSignedEquiv hn hne g).1 (bridgeTallRectangleShift L R n x) = g.1.1 x :=
  signedHomTransport_apply (bridgeTallRectangleShift L R n) (bridgeTallBoundary L R n)
    (flatExactStripBoundary L R (3 * n)) bridgeTallRectangleShift_adj (bridgeTallRectangleShift_parity hne)
    bridgeTallRectangleShift_boundary (bridgeTallRectangleShift_flat hne) g x

private theorem admissible_bridgeTallBoundary {L R : ℤ} {n : ℕ} (hn : 0 < n) (hne : Even (n : ℤ)) :
    Admissible (bridgeTallBoundary L R n).data := by
  let f := flatStripReference (3 * n)
  let Z := restrictToStripRectangle (l := L) (r := R) f
  let B := heightsWithTrace (flatExactStripBoundary L R (3 * n)).B (flatExactStripBoundary L R (3 * n)).ξ
  have hZ : Z ∈ B := by
    refine ⟨?_, fun x => flatFaceHeight_modEq x.1, fun _ _ => rfl⟩
    intro x y h
    exact (isHeight_iff_adjacent _).mp flatFaceHeight_isHeight x.1 y.1 h
  let _ : Finite B := finite_heightsWithTrace_strip (M := 1)
    (S := (flatExactStripBoundary L R (3 * n)).B) (f := (flatExactStripBoundary L R (3 * n)).ξ)
    (fun _ hx => Or.inl (Or.inl hx))
    (fun x _ => (abs_of_nonneg (flatFaceHeight_bounds x.1).1).trans_le (flatFaceHeight_bounds x.1).2)
  let e := bridgeTallSignedEquiv (L := L) (R := R) hn hne
  exact ⟨Finite.of_equiv B e.symm, ⟨e.symm ⟨Z, hZ⟩⟩⟩

private theorem finiteRectangle_bridgeWindow_real {n : ℕ} (hn : 0 < n) (hne : Even (n : ℤ))
    {l r L R : ℤ} [Fintype (bridgeTallRectangle L R n)] (hl : L ≤ l) (hr : r ≤ R) (F : ℤ → ℤ)
    (P : (Lattice → ℤ) → Prop) (hP : ∀ h g : Lattice → ℤ,
      (∀ x ∈ stripRectangle l r n, h x = g x) → (P h ↔ P g)) :
    let f := flatStripReference (3 * n)
    let U := referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n)) L R
    let X := bridgeTallBoundary L R n
    let _ : Admissible X.data := admissible_bridgeTallBoundary hn hne
    (U : Measure (StripHeights f)).real
      {g | P (bridgeWindowHeight (F ∘ restrictToStripRectangle (l := l) (r := r) g.1))} =
      (planarSignedUniformMeasure X.data).real {g | P (heightOnLattice (F ∘ g.1.1))} := by
  classical
  intro f U X inst
  let e := bridgeTallSignedEquiv (L := L) (R := R) hn hne
  let B := heightsWithTrace (flatExactStripBoundary L R (3 * n)).B (flatExactStripBoundary L R (3 * n)).ξ
  let i := Set.inclusion (stripRectangle_subset (3 * n) hl hr)
  let E (g : stripRectangle l r (3 * n) → ℤ) := P (bridgeWindowHeight (F ∘ g))
  have hval (g : SignedHom X.data) (x : Lattice) (hx : x ∈ stripRectangle l r n) :
      bridgeWindowHeight (F ∘ (e g).1 ∘ i) x = heightOnLattice (F ∘ g.1.1) x := by
    change bridgeWindowHeight ((F ∘ (e g).1) ∘ i) x = _
    rw [bridgeWindow_height_congr hl hr _ x hx]
    let a : bridgeTallRectangle L R n := ⟨x, stripRectangle_subset_tall hl hr hx⟩
    change bridgeWindowHeight (F ∘ (e g).1) a.1 = heightOnLattice (F ∘ g.1.1) a.1
    simp only [bridgeWindowHeight, heightOnLattice_apply, Function.comp_apply, e, bridgeTallSignedEquiv_apply]
  let eP : {g : SignedHom X.data // P (heightOnLattice (F ∘ g.1.1))} ≃ {g : B // E (g.1 ∘ i)} :=
    e.subtypeEquiv (fun g => (hP _ _ (hval g)).symm)
  change (U : Measure (StripHeights f)).real {g | E (restrictToStripRectangle g.1)} = _
  rw [referenceStripProbability_window (flatStripReference_isHeight (3 * n))
    (flatStripReference_parity _) (flatStripReference_bound _) hl hr E,
    planarSignedUniformMeasure_real_eq_natCard_div]
  change (Nat.card {g : B // E (g.1 ∘ i)} : ℝ) / Nat.card B =
    (Nat.card {g : SignedHom X.data // P (heightOnLattice (F ∘ g.1.1))} : ℝ) / Nat.card (SignedHom X.data)
  rw [Nat.card_congr eP, Nat.card_congr e]

private theorem bridgeTall_boundary_distance {n : ℕ} {l r K L R : ℤ}
    (hKn : K ≤ (n : ℤ)) (hL : L + K ≤ l) (hR : r + K ≤ R)
    (x : bridgeTallRectangle L R n) (hx : x ∈ (bridgeTallBoundary L R n).B)
    (y : Lattice) (hy : y ∈ stripRectangle l r n) :
    K ≤ |x.1.1 - y.1| + |x.1.2 - y.2| := by
  have h₁ : l ≤ y.1 ∧ y.1 ≤ r := hy.1
  have h₂ : 0 ≤ y.2 ∧ y.2 ≤ (n : ℤ) := hy.2
  have hx' : x.1.2 = -(n : ℤ) ∨ x.1.2 = 2 * (n : ℤ) ∨ x.1.1 = L ∨ x.1.1 = R := hx
  rcases hx' with h | h | h | h
  · rw [abs_of_nonpos (by omega : x.1.2 - y.2 ≤ 0)]
    have := abs_nonneg (x.1.1 - y.1)
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ x.1.2 - y.2)]
    have := abs_nonneg (x.1.1 - y.1)
    omega
  · have := neg_le_abs (x.1.1 - y.1)
    have := abs_nonneg (x.1.2 - y.2)
    omega
  · have := le_abs_self (x.1.1 - y.1)
    have := abs_nonneg (x.1.2 - y.2)
    omega

private theorem finiteRectangle_middleBridge_probability_ge {n : ℕ} (hn : 1 < n) (hne : Even (n : ℤ))
    {l r w K b L R : ℤ} (hl : l < 0) (hr : 3 * w < r)
    (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K)
    (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b)
    (hL : L + K ≤ l) (hR : r + K ≤ R) :
    let I : Set ℤ := Set.Icc 0 w
    let J : Set ℤ := Set.Icc (2 * w) (3 * w)
    let f := flatStripReference (3 * n)
    let U := referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n)) L R
    let H (g : StripHeights f) := bridgeWindowAbsoluteHeight (restrictToStripRectangle (l := l) (r := r) g.1)
    let T := {g | highWindowCrossing l r n I (H g) (K - 1) ∧ highWindowCrossing l r n J (H g) (K - 1)}
    let G := {g | StripBridge l r n I J (H g) b}
    (1 / 31104 : ℝ) * (U : Measure (StripHeights f)).real T ≤ (U : Measure (StripHeights f)).real G := by
  classical
  intro I J f U H T G
  have hn' : 0 < n := by omega
  have hL' : L ≤ l := by omega
  have hR' : r ≤ R := by omega
  let P (h : Lattice → ℤ) :=
    highWindowCrossing l r n I h (K - 1) ∧ highWindowCrossing l r n J h (K - 1)
  let Q (h : Lattice → ℤ) := StripBridge l r n I J h b
  have _ : Finite (bridgeTallRectangle L R n) := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let _ : Fintype (bridgeTallRectangle L R n) := Fintype.ofFinite _
  let _ : Admissible (bridgeTallBoundary L R n).data := admissible_bridgeTallBoundary hn' hne
  change (1 / 31104 : ℝ) * (U : Measure (StripHeights f)).real
    {g | P (bridgeWindowHeight (abs ∘ restrictToStripRectangle (l := l) (r := r) g.1))} ≤
    (U : Measure (StripHeights f)).real
    {g | Q (bridgeWindowHeight (abs ∘ restrictToStripRectangle (l := l) (r := r) g.1))}
  rw [finiteRectangle_bridgeWindow_real hn' hne hL' hR' abs P
      (fun _ _ he => and_congr (highWindowCrossing_congr he) (highWindowCrossing_congr he)),
    finiteRectangle_bridgeWindow_real hn' hne hL' hR' abs Q (fun _ _ he => stripBridge_congr he)]
  exact @bridge_probability_ge_two_highWindowCrossings (Set.Icc L R)
    (Set.Icc (-(n : ℤ)) (2 * (n : ℤ))) inferInstance inferInstance inferInstance
    (bridgeTallBoundary L R n) (admissible_bridgeTallBoundary hn' hne)
    (oddParityPropagating_bridgeTallRectangle hn' hne) (fun _ _ => rfl)
    n hn l r w K b hl hr hw hwidth hKn hK hKe hlevel (stripRectangle_subset_tall hL' hR')
    (bridgeTall_boundary_distance hKn hL hR)

/-- The two absolute crossings in a fixed middle window give a
bridge under the infinite flat strip law. -/
theorem middleWindow_bridge_probability_ge {n : ℕ} (hn : 1 < n) (hne : Even (n : ℤ))
    {l r w K b : ℤ} (hl : l < 0) (hr : 3 * w < r)
    (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K)
    (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let I : Set ℤ := Set.Icc 0 w
    let J : Set ℤ := Set.Icc (2 * w) (3 * w)
    let H (g : StripHeights (flatStripReference (3 * n))) :=
      bridgeWindowAbsoluteHeight (restrictToStripRectangle (l := l) (r := r) g.1)
    let T := {g | highWindowCrossing l r n I (H g) (K - 1) ∧ highWindowCrossing l r n J (H g) (K - 1)}
    let G := {g | StripBridge l r n I J (H g) b}
    (1 / 31104 : ℝ) * (ν : Measure (StripHeights (flatStripReference (3 * n)))).real T ≤
      (ν : Measure (StripHeights (flatStripReference (3 * n)))).real G := by
  intro I J H T G
  have ht₀ : Tendsto (fun j : ℕ => -(j : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have ht₁ : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  let f := flatStripReference (3 * n)
  have ht (P : (stripRectangle l r (3 * n) → ℤ) → Prop) :=
    referenceStripProbability_tendsto_window_of_rows (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity _) (flatStripReference_bound _) hφ hν
      (flatStripReference_isHeight _) (flatStripReference_parity _) (fun _ _ => rfl) _ _ ht₀ ht₁
      (show l ≤ r by omega) P
  let P (h : stripRectangle l r (3 * n) → ℤ) :=
    highWindowCrossing l r n I (bridgeWindowAbsoluteHeight h) (K - 1) ∧
    highWindowCrossing l r n J (bridgeWindowAbsoluteHeight h) (K - 1)
  let Q (h : stripRectangle l r (3 * n) → ℤ) := StripBridge l r n I J (bridgeWindowAbsoluteHeight h) b
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht P)) (ht Q)
  filter_upwards [eventually_ge_atTop (l.natAbs + r.natAbs + K.toNat)] with j hj
  exact finiteRectangle_middleBridge_probability_ge hn hne hl hr hw hwidth hKn hK hKe hlevel (by omega) (by omega)

private theorem stripBridge_heightOnLattice_iff {D : Set Lattice} {l r : ℤ} {n : ℕ}
    (hD : stripRectangle l r n ⊆ D) (I J : Set ℤ) (h : D → ℤ) (b : ℤ) :
    StripBridge l r n I J (heightOnLattice h) b ↔
      Crossing {x : D | x.1 ∈ stripRectangle l r n}
        {x : D | x.1.2 = 0 ∧ x.1.1 ∈ I} {x : D | x.1.2 = 0 ∧ x.1.1 ∈ J}
        (planarGraph D).Adj (fun x => b ≤ h x) := by
  constructor
  · rintro ⟨a, z, p, ha, hz, haI, hzJ, hp⟩
    let hs (x : Lattice) (hx : x ∈ p.support) := hD (hp x hx).1
    let q := p.induce D hs
    refine ⟨q.support, q.support_ne_nil, ?_, ?_, ?_, q.isChain_adj_support⟩
    · rw [Walk.head_support]
      exact ⟨ha, haI⟩
    · rw [Walk.getLast_support]
      exact ⟨hz, hzJ⟩
    · intro x hx
      change x ∈ (p.induce D hs).support at hx
      rw [Walk.support_induce, List.mem_attachWith] at hx
      refine ⟨(hp x.1 hx).1, ?_⟩
      change b ≤ h x
      rw [← heightOnLattice_apply h x]
      exact (hp x.1 hx).2
  · rintro ⟨s, hs, ha, hz, hp, hc⟩
    let i : planarGraph D →g latticeGraph := ⟨Subtype.val, fun h => h⟩
    let q := (Walk.ofSupport s hs hc).map i
    refine ⟨(s.head hs).1, (s.getLast hs).1, q, ha.1, hz.1, ha.2, hz.2, ?_⟩
    intro x hx
    change x ∈ ((Walk.ofSupport s hs hc).map i).support at hx
    rw [Walk.support_map, Walk.support_ofSupport, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨(hp y hy).1, (heightOnLattice_apply h y).symm ▸ (hp y hy).2⟩

private theorem finiteRectangle_middleBridge_sign {n : ℕ} (hn : 0 < n) (hne : Even (n : ℤ))
    {l r L R b : ℤ} (hl : L ≤ l) (hr : r ≤ R) (hb : 0 < b) (I J : Set ℤ) :
    let f := flatStripReference (3 * n)
    let U := referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n)) L R
    (U : Measure (StripHeights f)).real {g | StripBridge l r n I J
      (bridgeWindowAbsoluteHeight (restrictToStripRectangle (l := l) (r := r) g.1)) b} ≤
      2 * (U : Measure (StripHeights f)).real {g | StripBridge l r n I J
        (bridgeWindowHeight (restrictToStripRectangle (l := l) (r := r) g.1)) b} := by
  classical
  intro f U
  let D := bridgeTallRectangle L R n
  have _ : Finite D := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let _ : Fintype D := Fintype.ofFinite D
  let X := bridgeTallBoundary L R n
  let _ : Admissible X.data := admissible_bridgeTallBoundary hn hne
  let Q (h : Lattice → ℤ) := StripBridge l r n I J h b
  change (U : Measure (StripHeights f)).real
    {g | Q (bridgeWindowHeight (abs ∘ restrictToStripRectangle (l := l) (r := r) g.1))} ≤
    2 * (U : Measure (StripHeights f)).real
      {g | Q (bridgeWindowHeight (id ∘ restrictToStripRectangle (l := l) (r := r) g.1))}
  rw [finiteRectangle_bridgeWindow_real hn hne hl hr abs Q (fun _ _ he => stripBridge_congr he),
    finiteRectangle_bridgeWindow_real hn hne hl hr id Q (fun _ _ he => stripBridge_congr he)]
  let S := {x : D | x.1 ∈ stripRectangle l r n}
  let A := {x : D | x.1.2 = 0 ∧ x.1.1 ∈ I}
  let B := {x : D | x.1.2 = 0 ∧ x.1.1 ∈ J}
  let hD : stripRectangle l r n ⊆ D := stripRectangle_subset_tall hl hr
  let μ := planarSignedUniformMeasure X.data
  have habs : {g : SignedHom X.data | Q (heightOnLattice (abs ∘ g.1.1))} =
      absCrossingEvent S A B (planarGraph D).Adj (fun g => g.1.1) b :=
    Set.ext fun g => stripBridge_heightOnLattice_iff hD I J (abs ∘ g.1.1) b
  have hpos : {g : SignedHom X.data | Q (heightOnLattice (id ∘ g.1.1))} =
      posCrossingEvent S A B (planarGraph D).Adj (fun g => g.1.1) b :=
    Set.ext fun g => stripBridge_heightOnLattice_iff hD I J g.1.1 b
  change μ.real _ ≤ 2 * μ.real _
  rw [habs, hpos]
  exact signedAbsAdjacentCrossing_measureReal_le_two_mul_pos_of_nonneg_exact X S A B b hb

/-- In a fixed middle window, the probability of a signed bridge is
at least half the probability of an absolute-height bridge. -/
theorem middleWindow_bridge_sign {n : ℕ} (hn : 0 < n) (hne : Even (n : ℤ))
    {l r b : ℤ} (hlr : l ≤ r) (hb : 0 < b) (I J : Set ℤ)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    μ.real {g | StripBridge l r n I J
      (bridgeWindowAbsoluteHeight (restrictToStripRectangle (l := l) (r := r) g.1)) b} ≤
      2 * μ.real {g | StripBridge l r n I J
        (bridgeWindowHeight (restrictToStripRectangle (l := l) (r := r) g.1)) b} := by
  intro μ
  have hl : Tendsto (fun j : ℕ => -(j : ℤ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun j : ℕ => (j : ℤ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht (P : (stripRectangle l r (3 * n) → ℤ) → Prop) :=
    referenceStripProbability_tendsto_window_of_rows (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity _) (flatStripReference_bound _) hφ hν
      (flatStripReference_isHeight _) (flatStripReference_parity _) (fun _ _ => rfl) _ _ hl hr hlr P
  let P (h : stripRectangle l r (3 * n) → ℤ) :=
    StripBridge l r n I J (bridgeWindowAbsoluteHeight h) b
  let Q (h : stripRectangle l r (3 * n) → ℤ) := StripBridge l r n I J (bridgeWindowHeight h) b
  apply le_of_tendsto_of_tendsto (ht P) (tendsto_const_nhds.mul (ht Q))
  filter_upwards [eventually_ge_atTop (l.natAbs + r.natAbs)] with j hj
  exact finiteRectangle_middleBridge_sign hn hne (by omega) (by omega) hb I J

end SquareIce.RaySpinka.DCKMOBoundaryPushing
