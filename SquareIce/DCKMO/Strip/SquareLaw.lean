import SquareIce.DCKMO.Circuit.FlatStripAnnulus
import SquareIce.DCKMO.Circuit.SquareScaleComparison

/-!
# Translation to the centred flat square

At even strip scales the translation to the origin preserves the
checkerboard boundary. The same translation preserves lattice ray parity
and turns the high strip circuit into an ordinary circuit of the
centred square used in DKKLM, Lemma 16.5 (arXiv:2603.06268v1).
-/

set_option autoImplicit false
set_option warningAsError true

open Filter MeasureTheory Set SimpleGraph SquareIce Environment InfiniteVolume Topology
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

private def recenterFace (o x : Lattice) : Lattice :=
  (x.1 - o.1, x.2 - o.2)

private theorem recenterFace_adj (o x y : Lattice) :
    ColoringAdjacent x y ↔ ColoringAdjacent (recenterFace o x) (recenterFace o y) := by
  simp only [ColoringAdjacent, recenterFace, east, north, Prod.ext_iff]
  omega

private theorem recenterFace_injective (o : Lattice) : Function.Injective (recenterFace o) := by
  intro x y h
  simp only [recenterFace, Prod.ext_iff] at h ⊢
  omega

private def recenterLatticeGraph (o : Lattice) : latticeGraph →g latticeGraph :=
  ⟨recenterFace o, fun {x y} h => (recenterFace_adj o x y).mp h⟩

private theorem latticeWalkRayParity_recenter {a b : Lattice} (p : latticeGraph.Walk a b)
    (o x : Lattice) :
    latticeWalkRayParity (p.map (recenterLatticeGraph o)) (recenterFace o x) =
      latticeWalkRayParity p x := by
  have hweight : verticalRayWeight (recenterFace o x) ∘ Sym2.map (recenterLatticeGraph o) =
      verticalRayWeight x := by
    funext e
    induction e using Sym2.inductionOn with
    | hf u v =>
      simp only [Function.comp_apply, Sym2.map_mk]
      change verticalRayWeight (recenterFace o x) s(recenterFace o u, recenterFace o v) =
        verticalRayWeight x s(u, v)
      have hrow : x.2 - o.2 - 1 = x.2 - 1 - o.2 := by omega
      simp only [verticalRayWeight, Sym2.lift_mk, recenterFace, hrow, Int.sub_left_inj,
        sub_lt_sub_iff_right]
  simp only [latticeWalkRayParity, Walk.edges_map, List.map_map, hweight]

private def stripSquareCentre (n : ℕ) : Lattice :=
  (9 * (n : ℤ), 12 * (n : ℤ))

private def stripSquareCentredEquiv (n : ℕ) :
    stripComparisonSquare n ≃ squareFaces (-(12 * (n : ℤ))) (24 * (n : ℤ)) where
  toFun x := ⟨recenterFace (stripSquareCentre n) x.1, by
    obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := x.2
    simp only [squareFaces, Set.mem_ofPred_eq, recenterFace, stripSquareCentre]
    omega⟩
  invFun x := ⟨(x.1.1 + 9 * (n : ℤ), x.1.2 + 12 * (n : ℤ)), by
    have hx := x.2
    simp only [squareFaces, Set.mem_ofPred_eq] at hx
    change (-(3 * (n : ℤ)) ≤ x.1.1 + 9 * (n : ℤ) ∧
      x.1.1 + 9 * (n : ℤ) ≤ 21 * (n : ℤ)) ∧
      (0 ≤ x.1.2 + 12 * (n : ℤ) ∧ x.1.2 + 12 * (n : ℤ) ≤ ((24 * n : ℕ) : ℤ))
    omega⟩
  left_inv x := Subtype.ext (Prod.ext (by dsimp [recenterFace, stripSquareCentre]; omega)
    (by dsimp [recenterFace, stripSquareCentre]; omega))
  right_inv x := Subtype.ext (Prod.ext (by dsimp [recenterFace, stripSquareCentre]; omega)
    (by dsimp [recenterFace, stripSquareCentre]; omega))

private theorem stripSquareCentredEquiv_boundary (n : ℕ) (x : stripComparisonSquare n) :
    x ∈ (stripComparisonSquareBoundary n).B ↔
      stripSquareCentredEquiv n x ∈ (squareFlatBoundary (-(12 * (n : ℤ))) (24 * (n : ℤ))).B := by
  change ((x.1.2 = 0 ∨ x.1.2 = ((24 * n : ℕ) : ℤ)) ∨
      x.1.1 = -(3 * (n : ℤ)) ∨ x.1.1 = 21 * (n : ℤ)) ↔
    (stripSquareCentredEquiv n x).1 ∈ squarePerimeter (-(12 * (n : ℤ))) (24 * (n : ℤ))
  simp only [squarePerimeter, Set.mem_ofPred_eq, and_iff_right (stripSquareCentredEquiv n x).2]
  change _ ↔
    x.1.1 - 9 * (n : ℤ) = -(12 * (n : ℤ)) ∨
    x.1.1 - 9 * (n : ℤ) = -(12 * (n : ℤ)) + 24 * (n : ℤ) ∨
    x.1.2 - 12 * (n : ℤ) = -(12 * (n : ℤ)) ∨
    x.1.2 - 12 * (n : ℤ) = -(12 * (n : ℤ)) + 24 * (n : ℤ)
  omega

private theorem stripSquareCentredEquiv_flat {n : ℕ} (hne : Even (n : ℤ))
    (x : stripComparisonSquare n) :
    flatFaceHeight x.1 = flatFaceHeight (stripSquareCentredEquiv n x).1 := by
  obtain ⟨b, hb⟩ := hne
  change (x.1.1 + x.1.2) % 2 =
    ((x.1.1 - 9 * (n : ℤ)) + (x.1.2 - 12 * (n : ℤ))) % 2
  omega

private def stripSquareSignedHomEquiv {n : ℕ} (hne : Even (n : ℤ)) :
    SignedHom (stripComparisonSquareBoundary n).data ≃
      SignedHom (squareFlatBoundary (-(12 * (n : ℤ))) (24 * (n : ℤ))).data := by
  let e := stripSquareCentredEquiv n
  refine GeneratedApplication.signedHomTransport e _ _
    (fun x y => recenterFace_adj _ x.1 y.1) ?_ (stripSquareCentredEquiv_boundary n) ?_
  · intro x
    change Even (x.1.1 + x.1.2) ↔ Even ((e x).1.1 + (e x).1.2)
    rw [Int.even_iff, Int.even_iff]
    change flatFaceHeight x.1 = 0 ↔ flatFaceHeight (e x).1 = 0
    rw [stripSquareCentredEquiv_flat hne]
  · intro x
    change flatFaceHeight x.1 = levelFloorValue 0 (e x)
    rw [stripSquareCentredEquiv_flat hne]
    change flatFaceHeight (e x).1 = levelFloorValue 0 (e x)
    by_cases h : EvenVertex (e x).1
    · have hz : flatFaceHeight (e x).1 = 0 := Int.even_iff.mp h
      simp [levelFloorValue, hz, h]
    · have hne' : flatFaceHeight (e x).1 ≠ 0 := fun hz => h (Int.even_iff.mpr hz)
      have hb := flatFaceHeight_bounds (e x).1
      have ho : flatFaceHeight (e x).1 = 1 := by omega
      simp [levelFloorValue, ho, h]

private theorem closedSquare_mono_radius {r R : ℝ} (h : r ≤ R) :
    closedSquare r ⊆ closedSquare R :=
  Set.prod_mono (Set.Icc_subset_Icc (neg_le_neg h) h) (Set.Icc_subset_Icc (neg_le_neg h) h)

private theorem stripSquareHighCircuit_mem_centred {n : ℕ} (hn : 0 < n)
    (hne : Even (n : ℤ)) {r R : ℝ} (hr : r ≤ 6 * (n : ℝ) - 1)
    (hR : 9 * (n : ℝ) + 1 ≤ R) {t : ℤ} {g : SignedHom (stripComparisonSquareBoundary n).data}
    (hg : stripSquareHighCircuit g.1.1 t) :
    (stripSquareSignedHomEquiv hne g).1 ∈
      positiveSquareAnnulusCircuitEvent (squareFaces (-(12 * (n : ℤ))) (24 * (n : ℤ))) r R t := by
  obtain ⟨a, p, hp, ho, hbox⟩ := hg
  let o := stripSquareCentre n
  let q := p.map (recenterLatticeGraph o)
  have hq : q.IsCycle := hp.map (recenterFace_injective o)
  have hqo : (0 : Lattice) ∈ latticeCycleInterior q := by
    have hz : recenterFace o o = 0 := by simp [recenterFace]
    change latticeWalkRayParity q 0 = 1
    rw [← hz, latticeWalkRayParity_recenter]
    exact ho
  have hqmem (x : Lattice) (hx : x ∈ q.support) :
      ∃ y ∈ p.support, recenterFace o y = x := by
    change ∃ y ∈ p.support, (recenterLatticeGraph o) y = x
    simpa only [q, Walk.support_map, List.mem_map] using hx
  have hqbox (x : Lattice) (hx : x ∈ q.support) :
      6 * (n : ℤ) ≤ max |x.1 - (0 : Lattice).1| |x.2 - (0 : Lattice).2| ∧
        max |x.1 - (0 : Lattice).1| |x.2 - (0 : Lattice).2| ≤ 9 * (n : ℤ) := by
    obtain ⟨y, hy, rfl⟩ := hqmem x hx
    simpa only [recenterFace, Prod.fst_zero, Prod.snd_zero, sub_zero, o, stripSquareCentre] using
      (hbox y hy).1
  have hann := centredAnnulusCircuit_of_rayParity q hq hqo
    (r := 6 * (n : ℤ)) (R := 9 * (n : ℤ)) (by omega) hqbox
  have hann' : ordinarySquareAnnulusCircuit (6 * (n : ℝ) - 1) (9 * (n : ℝ) + 1)
      (latticeWalkOnFaces q) := by
    simpa only [centredAnnulusCircuit, ordinarySquareAnnulusCircuit, centredClosedSquare,
      closedSquare, Pick.toReal, Prod.fst_zero, Prod.snd_zero, Int.cast_zero, zero_sub, zero_add,
      Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hann
  refine ⟨_, latticeWalkOnFaces q, ⟨hann'.1, ?_, (closedSquare_mono_radius hr).trans hann'.2.2⟩,
    fun x hx => ?_⟩
  · intro x hx
    exact ⟨closedSquare_mono_radius hR (hann'.2.1 x hx).1,
      fun h => (hann'.2.1 x hx).2 (closedSquare_mono_radius hr h)⟩
  · obtain ⟨y, hy, hxy⟩ := hqmem x.1 (mem_support_of_latticeWalkOnFaces q hx)
    obtain ⟨hyD, hhigh⟩ := (hbox y hy).2
    let v : stripComparisonSquare n := ⟨y, hyD⟩
    let w := stripSquareCentredEquiv n v
    have hw : w.1 = x.1 := hxy
    refine ⟨hw ▸ w.2, ?_⟩
    have he : (stripSquareSignedHomEquiv hne g).1.1 w = g.1.1 v := by
      dsimp only [stripSquareSignedHomEquiv, w]
      exact GeneratedApplication.signedHomTransport_apply _ _ _ _ _ _ _ g v
    rwa [← show w = ⟨x.1, hw ▸ w.2⟩ from Subtype.ext hw, he]

/-- The flat strip square and the centred source square have the same signed
height law after translation. In the indicated radii the circuit event on
the centred square contains the translated strip circuit event. -/
theorem flatStripSquareHighCircuitProbability_le_flatSquare {n : ℕ} (hn : 0 < n)
    (hne : Even (n : ℤ)) {r R : ℝ} (hr : r ≤ 6 * (n : ℝ) - 1) (hR : 9 * (n : ℝ) + 1 ≤ R)
    (t : ℤ) :
    flatStripSquareHighCircuitProbability hn t ≤
      flatSquareCircuitProbability (-(12 * (n : ℤ))) (24 * (n : ℤ)) (by omega) r R t := by
  let _ : Fintype (stripComparisonSquare n) :=
    (Set.finite_Icc _ _ |>.prod (Set.finite_Icc _ _)).fintype
  let _ : Admissible (stripComparisonSquareBoundary n).data :=
    flatExactStripBoundary_admissible (by omega)
  let _ : Fintype (squareFaces (-(12 * (n : ℤ))) (24 * (n : ℤ))) := Fintype.ofFinite _
  let _ : Admissible (squareFlatBoundary (-(12 * (n : ℤ))) (24 * (n : ℤ))).data :=
    squareFlatBoundary_admissible _ _ (by omega)
  unfold flatStripSquareHighCircuitProbability flatSquareCircuitProbability
  rw [← planarSignedUniformMeasure_real_preimage_equiv (stripSquareSignedHomEquiv hne)]
  exact measureReal_mono (fun _ => stripSquareHighCircuit_mem_centred hn hne hr hR)
    (measure_ne_top _ _)

private theorem middleStripHeight_step {n : ℕ} (g : StripHeights (flatStripReference (3 * n)))
    {x y : Lattice} (hx : x ∈ stripFaces n) (hy : y ∈ stripFaces n)
    (hxy : ColoringAdjacent x y) :
    |middleStripHeight g.1 x - middleStripHeight g.1 y| = 1 := by
  have ht (z : Lattice) (hz : z ∈ stripFaces n) :
      (z.1, z.2 + (n : ℤ)) ∈ stripFaces (3 * n) := by
    obtain ⟨_, hlo, hhi⟩ := hz
    exact ⟨mem_univ _, by omega, by push_cast; omega⟩
  unfold middleStripHeight stripHeightExtension
  rw [dif_pos (ht _ hx), dif_pos (ht _ hy)]
  apply g.2.1
  simp only [ColoringAdjacent, east, north, Prod.ext_iff] at hxy ⊢
  omega

/-- Replacing each diagonal step by two ordinary steps leaves the path
in the middle strip and lowers its guaranteed height by at most one.
Repeated successive faces are allowed in the diagonal crossing. -/
theorem middleStripVerticalEvent_of_diagonalCrossing {n l : ℕ} {I : Set ℤ} {k : ℤ}
    {g : StripHeights (flatStripReference (3 * n))} (v : Fin (l + 1) → Lattice)
    (hbot : (v 0).2 = 0) (htop : (v (Fin.last l)).2 = (n : ℤ)) (hI : (v 0).1 ∈ I)
    (hrows : ∀ i, v i ∈ stripFaces n) (hheight : ∀ i, k ≤ middleStripHeight g.1 (v i))
    (hdiag : ∀ i : Fin l, v i.castSucc = v i.succ ∨
      DiagonalAdjacent (v i.castSucc) (v i.succ)) :
    g ∈ middleStripVerticalEvent I (k - 1) := by
  let D : Set Lattice := {x | x ∈ stripFaces n ∧ k - 1 ≤ middleStripHeight g.1 x}
  let w (i : Fin (l + 1)) : D := ⟨v i, hrows i, (by omega : k - 1 ≤ k).trans (hheight i)⟩
  have hnext (i : Fin l) : (planarGraph D).Reachable (w i.castSucc) (w i.succ) := by
    rcases hdiag i with he | hd
    · rw [show w i.castSucc = w i.succ from Subtype.ext he]
    · let a := v i.castSucc
      let b := v i.succ
      let z : Lattice := (b.1, a.2)
      have hz : z ∈ stripFaces n := ⟨mem_univ _, (hrows i.castSucc).2⟩
      change DiagonalAdjacent a b at hd
      have hcol : b.1 = a.1 + 1 ∨ a.1 = b.1 + 1 := by
        rcases hd with hd | hd | hd | hd <;>
          have h := congrArg Prod.fst hd <;> dsimp at h <;> omega
      have hrow : b.2 = a.2 + 1 ∨ a.2 = b.2 + 1 := by
        rcases hd with hd | hd | hd | hd <;>
          have h := congrArg Prod.snd hd <;> dsimp at h <;> omega
      have haz : ColoringAdjacent a z := by
        rcases hcol with h | h
        · exact Or.inl (Prod.ext h rfl)
        · exact Or.inr (Or.inl (Prod.ext h.symm rfl))
      have hzb : ColoringAdjacent z b := by
        rcases hrow with h | h
        · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext rfl h.symm)))
      have hstep := middleStripHeight_step g (hrows i.castSucc) hz haz
      have hhigh : k - 1 ≤ middleStripHeight g.1 z := by
        have h : k ≤ middleStripHeight g.1 a := hheight i.castSucc
        have he := le_abs_self (middleStripHeight g.1 a - middleStripHeight g.1 z)
        rw [hstep] at he
        omega
      let z' : D := ⟨z, hz, hhigh⟩
      have ha : (planarGraph D).Adj (w i.castSucc) z' := haz
      have hb : (planarGraph D).Adj z' (w i.succ) := hzb
      exact ha.reachable.trans hb.reachable
  have hwalk := Fin.induction (motive := fun i => (planarGraph D).Reachable (w 0) (w i))
    (Reachable.refl (w 0)) (fun i hi => hi.trans (hnext i)) (Fin.last l)
  obtain ⟨p⟩ := hwalk
  let f : planarGraph D →g latticeGraph := ⟨Subtype.val, fun h => h⟩
  refine ⟨v 0, v (Fin.last l), p.map f, hbot, htop, hI, fun x hx => ?_⟩
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

/-- At every sufficiently large radius, the circuit at height `102` on
the DKKLM square has the stated lower bound in terms of the middle-strip
crossing probability. Rounding to an even strip scale costs at most
`26` in the height comparison. -/
theorem flatSquareCircuitProbability_height102_ge_middleStrip {r : ℕ}
    (hr : 6 * 4167936 ≤ r) :
    let n := 2 * ((r + 12) / 12)
    ∀ {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))} {φ : ℕ → ℕ},
      StrictMono φ →
      Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
        (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
        (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν) →
      let p := (ν : Measure (StripHeights (flatStripReference (3 * n)))).real
        (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) 4167935)
      ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
        flatSquareCircuitProbability (-2 * (r : ℤ) - 1) (4 * (r : ℤ) + 1) (by omega)
          ((r : ℝ) - 1 / 2) (2 * (r : ℝ)) 102 := by
  intro n ν φ hφ hν p
  have hnear : (r : ℤ) + 1 ≤ 6 * (n : ℤ) ∧ 6 * (n : ℤ) ≤ (r : ℤ) + 12 := by
    dsimp only [n]
    omega
  have hne : Even (n : ℤ) := ⟨((r + 12) / 12 : ℕ), by dsimp only [n]; omega⟩
  have hnK : (4167936 : ℤ) ≤ (n : ℤ) := by omega
  have hn : 0 < n := by omega
  have hnear₁ : (r : ℝ) + 1 ≤ 6 * (n : ℝ) := by exact_mod_cast hnear.1
  have hnear₂ : 6 * (n : ℝ) ≤ (r : ℝ) + 12 := by exact_mod_cast hnear.2
  have hr' : (38 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 38 ≤ r by omega)
  have hbase := flatStripSquareHighCircuitProbability_ge_middleStrip hne hnK (by norm_num)
    (show Even (4167936 : ℤ) from ⟨2083968, by norm_num⟩) hφ hν
  change ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4 ≤
    flatStripSquareHighCircuitProbability hn 129 at hbase
  refine hbase.trans ((flatStripSquareHighCircuitProbability_le_flatSquare hn hne
    (r := (r : ℝ) - 1 / 2) (R := 2 * (r : ℝ)) (by linarith) (by linarith) 129).trans ?_)
  have hnested := flatSquareCircuitProbability_le_of_nested_squares
    (a := -2 * (r : ℤ) - 1) (m := 4 * (r : ℤ) + 1)
    (b := -(12 * (n : ℤ))) (M := 24 * (n : ℤ)) (s := 26)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((r : ℝ) - 1 / 2) (2 * (r : ℝ)) (by push_cast; linarith) (by push_cast; linarith) 103
  have hanti := flatSquareCircuitProbability_antitone (-2 * (r : ℤ) - 1)
    (4 * (r : ℤ) + 1) (by omega) ((r : ℝ) - 1 / 2) (2 * (r : ℝ))
  exact hnested.trans (hanti (show (102 : ℤ) ≤ 103 by decide))

/-- A single positive lower bound for the middle-strip crossing at all
large even scales supplies the flat-square bound used for the plane
circuit estimate. One strip limit at each scale suffices. -/
theorem exists_pos_flatSquareCircuitProbability_height102_of_uniform_middleStrip {p : ℝ}
    (hp : 0 < p) {N : ℕ}
    (hstrip : ∀ (n : ℕ), N ≤ n → Even (n : ℤ) →
      ∃ (ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))) (φ : ℕ → ℕ),
        StrictMono φ ∧
        Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
          (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
          (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν) ∧
        p ≤ (ν : Measure (StripHeights (flatStripReference (3 * n)))).real
          (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) 4167935)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      c ≤ flatSquareCircuitProbability (-2 * (r : ℤ) - 1) (4 * (r : ℤ) + 1) (by omega)
        ((r : ℝ) - 1 / 2) (2 * (r : ℝ)) 102 := by
  let c := ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000) ^ 4
  refine ⟨c, by dsimp [c]; positivity, 6 * max N 4167936, fun r hr => ?_⟩
  let n := 2 * ((r + 12) / 12)
  have hr₁ : 6 * N ≤ r := (Nat.mul_le_mul_left 6 (le_max_left N 4167936)).trans hr
  have hr₂ : 6 * 4167936 ≤ r := (Nat.mul_le_mul_left 6 (le_max_right N 4167936)).trans hr
  have hn : N ≤ n := by dsimp [n]; omega
  have hne : Even (n : ℤ) := ⟨((r + 12) / 12 : ℕ), by dsimp [n]; omega⟩
  obtain ⟨ν, φ, hφ, hν, hpν⟩ := hstrip n hn hne
  let q := (ν : Measure (StripHeights (flatStripReference (3 * n)))).real
    (middleStripVerticalEvent (Set.Icc 0 (2 * ((n : ℤ) / 408))) 4167935)
  have hq : p ≤ q := hpν
  have hbound : c ≤ ((1 / 8 : ℝ) * ((1 / 62208 : ℝ) * (q / 48012) ^ 4) ^ 4000) ^ 4 := by
    dsimp only [c]
    gcongr
  exact hbound.trans (flatSquareCircuitProbability_height102_ge_middleStrip hr₂ hφ hν)

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
