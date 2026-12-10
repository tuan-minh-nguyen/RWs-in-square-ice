import SquareIce.Probability.DCKMOStripFlatSquare
import SquareIce.Probability.DCKMOFourRectangleCircuit

/-!
# A high simple cycle under the flat square law

Rotation of the square preserves both the prescribed heights and
the crossing probability. Using association for the four rotated
crossings and the deterministic gluing argument, we obtain a high
simple cycle with odd ray parity at the centre of the square.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.SignedCrossingSign SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private def stripSquareQuarterTurn (n : ℕ) : Equiv.Perm (stripComparisonSquare n) where
  toFun x := ⟨(21 * (n : ℤ) - x.1.2, 3 * (n : ℤ) + x.1.1), by
    obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := x.2
    change (-(3 * (n : ℤ)) ≤ 21 * (n : ℤ) - x.1.2 ∧ 21 * (n : ℤ) - x.1.2 ≤ 21 * (n : ℤ)) ∧
      (0 ≤ 3 * (n : ℤ) + x.1.1 ∧ 3 * (n : ℤ) + x.1.1 ≤ ((24 * n : ℕ) : ℤ))
    omega⟩
  invFun x := ⟨(x.1.2 - 3 * (n : ℤ), 21 * (n : ℤ) - x.1.1), by
    obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := x.2
    change (-(3 * (n : ℤ)) ≤ x.1.2 - 3 * (n : ℤ) ∧ x.1.2 - 3 * (n : ℤ) ≤ 21 * (n : ℤ)) ∧
      (0 ≤ 21 * (n : ℤ) - x.1.1 ∧ 21 * (n : ℤ) - x.1.1 ≤ ((24 * n : ℕ) : ℤ))
    omega⟩
  left_inv x := Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv x := Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private theorem stripSquareQuarterTurn_adj (n : ℕ) (x y : stripComparisonSquare n) :
    ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (stripSquareQuarterTurn n x).1 (stripSquareQuarterTurn n y).1 := by
  simp only [stripSquareQuarterTurn, Equiv.coe_fn_mk, ColoringAdjacent, north, east, Prod.ext_iff]
  omega

private theorem stripSquareQuarterTurn_boundary (n : ℕ) (x : stripComparisonSquare n) :
    x ∈ (stripComparisonSquareBoundary n).B ↔ (stripSquareQuarterTurn n x) ∈ (stripComparisonSquareBoundary n).B := by
  change ((x.1.2 = 0 ∨ x.1.2 = ((24 * n : ℕ) : ℤ)) ∨ x.1.1 = -(3 * (n : ℤ)) ∨ x.1.1 = 21 * (n : ℤ)) ↔
    ((3 * (n : ℤ) + x.1.1 = 0 ∨ 3 * (n : ℤ) + x.1.1 = ((24 * n : ℕ) : ℤ)) ∨
      21 * (n : ℤ) - x.1.2 = -(3 * (n : ℤ)) ∨ 21 * (n : ℤ) - x.1.2 = 21 * (n : ℤ))
  omega

private theorem stripSquareQuarterTurn_flat (n : ℕ) (x : stripComparisonSquare n) :
    flatFaceHeight x.1 = flatFaceHeight (stripSquareQuarterTurn n x).1 := by
  change (x.1.1 + x.1.2) % 2 = ((21 * (n : ℤ) - x.1.2) + (3 * (n : ℤ) + x.1.1)) % 2
  omega

private theorem stripSquareRotation_adj (n i : ℕ) (x y : stripComparisonSquare n) :
    ColoringAdjacent x.1 y.1 ↔ ColoringAdjacent (((stripSquareQuarterTurn n) ^ i) x).1
      (((stripSquareQuarterTurn n) ^ i) y).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    exact ih.trans (stripSquareQuarterTurn_adj _ _ _)

private theorem stripSquareRotation_boundary (n i : ℕ) (x : stripComparisonSquare n) :
    x ∈ (stripComparisonSquareBoundary n).B ↔ ((stripSquareQuarterTurn n) ^ i) x ∈ (stripComparisonSquareBoundary n).B := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (stripSquareQuarterTurn_boundary _ _)

private theorem stripSquareRotation_flat (n i : ℕ) (x : stripComparisonSquare n) :
    flatFaceHeight x.1 = flatFaceHeight (((stripSquareQuarterTurn n) ^ i) x).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (stripSquareQuarterTurn_flat _ _)

private def rotatedNorthCrossing {n : ℕ} (i : ℕ) (h : stripComparisonSquare n → ℤ) (t : ℤ) : Prop :=
  faceCrossing (stripComparisonNorth n) Prod.fst 0 (18 * (n : ℤ))
    (fun x => t ≤ h (((stripSquareQuarterTurn n) ^ i) x))

private theorem rotatedNorthCrossing_walk {n i : ℕ} {h : stripComparisonSquare n → ℤ} {t : ℤ}
    (hc : rotatedNorthCrossing i h t) :
    let R := (stripSquareQuarterTurn n) ^ i
    ∃ (a b : stripComparisonSquare n), a.1.1 = 0 ∧ b.1.1 = 18 * (n : ℤ) ∧
      ∃ p : latticeGraph.Walk (R a).1 (R b).1,
        ∀ u ∈ p.support, ∃ y : stripComparisonSquare n,
          y.1 ∈ stripComparisonNorth n ∧ (R y).1 = u ∧ t ≤ h (R y) := by
  intro R
  obtain ⟨γ, hnγ, ha, hb, hm, hchain⟩ := hc
  let p : (planarGraph (stripComparisonSquare n)).Walk (γ.head hnγ) (γ.getLast hnγ) :=
    Walk.ofSupport γ hnγ hchain
  let f : planarGraph (stripComparisonSquare n) →g latticeGraph :=
    ⟨fun x => (R x).1, fun {x y} hx => (stripSquareRotation_adj n i x y).mp hx⟩
  refine ⟨γ.head hnγ, γ.getLast hnγ, ha.2, hb.2, p.map f, ?_⟩
  intro u hu
  rw [Walk.support_map, List.mem_map] at hu
  obtain ⟨y, hy, rfl⟩ := hu
  change y ∈ (Walk.ofSupport γ hnγ hchain).support at hy
  rw [Walk.support_ofSupport] at hy
  exact ⟨y, (hm y hy).1, rfl, (hm y hy).2⟩

/-- A high simple cycle in the four annular rectangles, with odd
ray parity at the centre of the inner square. -/
def stripSquareHighCircuit {n : ℕ} (h : stripComparisonSquare n → ℤ) (t : ℤ) : Prop :=
  let o : Lattice := (9 * (n : ℤ), 12 * (n : ℤ))
  ∃ a : Lattice, ∃ p : latticeGraph.Walk a a, p.IsCycle ∧ o ∈ latticeCycleInterior p ∧
    ∀ x ∈ p.support, (6 * (n : ℤ) ≤ max |x.1 - o.1| |x.2 - o.2| ∧
      max |x.1 - o.1| |x.2 - o.2| ≤ 9 * (n : ℤ)) ∧
      ∃ hx : x ∈ stripComparisonSquare n, t ≤ h ⟨x, hx⟩

private theorem stripSquareHighCircuit_of_rotated_crossings {n : ℕ} (hn : 0 < n)
    {h : stripComparisonSquare n → ℤ} {t : ℤ}
    (h₀ : rotatedNorthCrossing 0 h t) (h₁ : rotatedNorthCrossing 1 h t)
    (h₂ : rotatedNorthCrossing 2 h t) (h₃ : rotatedNorthCrossing 3 h t) : stripSquareHighCircuit h t := by
  obtain ⟨an, bn, han, hbn, pN, hpN⟩ := rotatedNorthCrossing_walk h₀
  obtain ⟨aw, bw, haw, hbw, pW, hpW⟩ := rotatedNorthCrossing_walk h₁
  obtain ⟨as, bs, has, hbs, pS, hpS⟩ := rotatedNorthCrossing_walk h₂
  obtain ⟨ae, be, hae, hbe, pE, hpE⟩ := rotatedNorthCrossing_walk h₃
  let o : Lattice := (9 * (n : ℤ), 12 * (n : ℤ))
  let r : ℤ := 6 * (n : ℤ)
  let R : ℤ := 9 * (n : ℤ)
  have hturn (x : stripComparisonSquare n) : (stripSquareQuarterTurn n x).1 =
      (21 * (n : ℤ) - x.1.2, 3 * (n : ℤ) + x.1.1) := rfl
  have hN (x : Lattice) (hx : x ∈ pN.support) :
      x ∈ Set.Icc (o.1 - R) (o.1 + R) ×ˢ Set.Icc (o.2 + r) (o.2 + R) := by
    obtain ⟨y, hy, he, _⟩ := hpN x hx
    rw [pow_zero, Equiv.Perm.one_apply] at he
    rw [← he]
    obtain ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩ := hy
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only [o, r, R] <;> omega
  have hW (x : Lattice) (hx : x ∈ pW.support) :
      x ∈ Set.Icc (o.1 - R) (o.1 - r) ×ˢ Set.Icc (o.2 - R) (o.2 + R) := by
    obtain ⟨y, ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩, he, _⟩ := hpW x hx
    rw [pow_one, hturn] at he
    rw [← he]
    change (9 * (n : ℤ) - 9 * (n : ℤ) ≤ _ ∧ _ ≤ 9 * (n : ℤ) - 6 * (n : ℤ)) ∧
      (12 * (n : ℤ) - 9 * (n : ℤ) ≤ _ ∧ _ ≤ 12 * (n : ℤ) + 9 * (n : ℤ))
    dsimp only
    omega
  have hS (x : Lattice) (hx : x ∈ pS.support) :
      x ∈ Set.Icc (o.1 - R) (o.1 + R) ×ˢ Set.Icc (o.2 - R) (o.2 - r) := by
    obtain ⟨y, ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩, he, _⟩ := hpS x hx
    rw [← he]
    simp only [Set.mem_prod, Set.mem_Icc, pow_succ, pow_zero, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, hturn, o, r, R]
    omega
  have hE (x : Lattice) (hx : x ∈ pE.support) :
      x ∈ Set.Icc (o.1 + r) (o.1 + R) ×ˢ Set.Icc (o.2 - R) (o.2 + R) := by
    obtain ⟨y, ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩, he, _⟩ := hpE x hx
    rw [← he]
    simp only [Set.mem_prod, Set.mem_Icc, pow_succ, pow_zero, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, hturn, o, r, R]
    omega
  obtain ⟨a, p, hc, ho, hp⟩ := exists_cycle_of_four_rectangle_crossings o
    (by dsimp only [r]; omega) (by dsimp only [r, R]; omega) pN pE.reverse pS.reverse pW
    (by simpa only [pow_zero, Equiv.Perm.one_apply, o, R, sub_self] using han)
    (by simp only [pow_zero, Equiv.Perm.one_apply, o, R]; omega)
    (by simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hturn, o, R]; omega)
    (by simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hturn, o, R]; omega)
    (by simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hturn, o, R]; omega)
    (by simp only [pow_succ, pow_zero, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hturn, o, R]; omega)
    (by simp only [pow_one, hturn, o, R]; omega)
    (by simp only [pow_one, hturn, o, R]; omega)
    hN (fun x hx => hE x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx))
    (fun x hx => hS x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx)) hW
  refine ⟨a, p, hc, ho, fun x hx => ?_⟩
  have high (i : ℕ) (hwit : ∃ y : stripComparisonSquare n, y.1 ∈ stripComparisonNorth n ∧
      (((stripSquareQuarterTurn n) ^ i) y).1 = x ∧ t ≤ h (((stripSquareQuarterTurn n) ^ i) y)) :
      ∃ hx : x ∈ stripComparisonSquare n, t ≤ h ⟨x, hx⟩ := by
    obtain ⟨y, _, rfl, hy⟩ := hwit
    exact ⟨(((stripSquareQuarterTurn n) ^ i) y).2, hy⟩
  have hh := hp x hx
  simp only [Walk.support_reverse, List.mem_reverse] at hh
  rcases hh with hxN | hxE | hxS | hxW
  · obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hN x hxN
    have hlow : 6 * (n : ℤ) ≤ x.2 - o.2 := by dsimp only [o, r] at *; omega
    exact ⟨⟨hlow.trans ((le_abs_self _).trans (le_max_right _ _)),
      by rw [max_le_iff, abs_le, abs_le]; dsimp only [o, r, R] at *; omega⟩, high 0 (hpN x hxN)⟩
  · obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hE x hxE
    have hlow : 6 * (n : ℤ) ≤ x.1 - o.1 := by dsimp only [o, r] at *; omega
    exact ⟨⟨hlow.trans ((le_abs_self _).trans (le_max_left _ _)),
      by rw [max_le_iff, abs_le, abs_le]; dsimp only [o, r, R] at *; omega⟩, high 3 (hpE x hxE)⟩
  · obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hS x hxS
    have hlow : 6 * (n : ℤ) ≤ -(x.2 - o.2) := by dsimp only [o, r] at *; omega
    exact ⟨⟨hlow.trans ((neg_le_abs _).trans (le_max_right _ _)),
      by rw [max_le_iff, abs_le, abs_le]; dsimp only [o, r, R] at *; omega⟩, high 2 (hpS x hxS)⟩
  · obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hW x hxW
    have hlow : 6 * (n : ℤ) ≤ -(x.1 - o.1) := by dsimp only [o, r] at *; omega
    exact ⟨⟨hlow.trans ((neg_le_abs _).trans (le_max_left _ _)),
      by rw [max_le_iff, abs_le, abs_le]; dsimp only [o, r, R] at *; omega⟩, high 1 (hpW x hxW)⟩

/-- Probability of a high simple cycle around the centre of the flat square. -/
def flatStripSquareHighCircuitProbability {n : ℕ} (hn : 0 < n) (t : ℤ) : ℝ :=
  let _ : Fintype (stripComparisonSquare n) := (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible (stripComparisonSquareBoundary n).data := flatExactStripBoundary_admissible (by omega)
  (planarSignedUniformMeasure (stripComparisonSquareBoundary n).data).real
    {g | stripSquareHighCircuit g.1.1 t}

/-- Applying association to the four rotated north crossings bounds
the high-circuit probability by the fourth power of the north bound. -/
theorem flatStripSquareHighCircuitProbability_ge_north {n : ℕ} (hn : 0 < n) (t : ℤ) :
    flatSquareNorthCrossingProbability hn t ^ 4 ≤ flatStripSquareHighCircuitProbability hn t := by
  let E := stripComparisonSquare n
  let X := stripComparisonSquareBoundary n
  let _ : Fintype E := (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible X.data := flatExactStripBoundary_admissible (by omega : 0 < 24 * n)
  let μ := planarSignedUniformMeasure X.data
  let N : Set (SignedHom X.data) := {g | faceCrossing (stripComparisonNorth n) Prod.fst 0
    (18 * (n : ℤ)) (fun x => t ≤ g.1.1 x)}
  let H (i : ℕ) : Set (SignedHom X.data) := {g | rotatedNorthCrossing i g.1.1 t}
  let q := flatSquareNorthCrossingProbability hn t
  have hq : 0 ≤ q := measureReal_nonneg
  have hmass (i : ℕ) : μ.real (H i) = q := by
    let e := (stripSquareQuarterTurn n) ^ i
    have heven (x : E) : EvenVertex x.1 ↔ EvenVertex (e x).1 := by
      change Even (x.1.1 + x.1.2) ↔ Even ((e x).1.1 + (e x).1.2)
      rw [Int.even_iff, Int.even_iff]
      exact (congrArg (· = 0) (stripSquareRotation_flat n i x)).to_iff
    let f := GeneratedApplication.signedHomTransport e X X (stripSquareRotation_adj n i) heven
      (stripSquareRotation_boundary n i) (stripSquareRotation_flat n i)
    exact planarSignedUniformMeasure_real_preimage_equiv f.symm N
  have hmono (i : ℕ) : IncreasingEvent (H i) := by
    rintro g g' hgg' ⟨γ, hnγ, ha, hb, hm, hc⟩
    exact ⟨γ, hnγ, ha, hb, fun x hx => ⟨(hm x hx).1, (hm x hx).2.trans (hgg' _)⟩, hc⟩
  have hpair (i j : ℕ) : q * q ≤ μ.real (H i ∩ H j) := by
    have h := planarSignedUniformMeasure_real_mul_le_inter X.data (H i) (H j) (hmono i) (hmono j)
    change μ.real (H i) * μ.real (H j) ≤ μ.real (H i ∩ H j) at h
    rwa [hmass i, hmass j] at h
  have hall : (q * q) * (q * q) ≤ μ.real ((H 0 ∩ H 1) ∩ (H 2 ∩ H 3)) := by
    refine (mul_le_mul (hpair 0 1) (hpair 2 3) (mul_nonneg hq hq) measureReal_nonneg).trans ?_
    exact planarSignedUniformMeasure_real_mul_le_inter X.data _ _
      (fun _ _ he hg => ⟨hmono 0 he hg.1, hmono 1 he hg.2⟩)
      (fun _ _ he hg => ⟨hmono 2 he hg.1, hmono 3 he hg.2⟩)
  change q ^ 4 ≤ μ.real {g | stripSquareHighCircuit g.1.1 t}
  have hpow : q ^ 4 = (q * q) * (q * q) := by ring
  rw [hpow]
  exact hall.trans (measureReal_mono (fun _ g =>
    stripSquareHighCircuit_of_rotated_crossings hn g.1.1 g.1.2 g.2.1 g.2.2))

/-- The middle-strip crossing estimate gives a high simple cycle
around the centre of the flat square for the even scales used here. -/
theorem flatStripSquareHighCircuitProbability_ge_middleStrip {n : ℕ} (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 186624 ≤ K) (hKe : Even K)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) (K - 1))
    let m := K / 15552 / 2
    let c := 2 * ((m + 3) / 2)
    ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
      flatStripSquareHighCircuitProbability (by omega : 0 < n) (2 * m - 3 - c) := by
  intro μ p m c
  have h := flatSquareNorthCrossingProbability_ge_middleStrip hne hKn hK hKe hφ hν
  have hn : 0 < n := by omega
  exact (pow_le_pow_left₀ (by positivity) h 4).trans (flatStripSquareHighCircuitProbability_ge_north hn _)

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
