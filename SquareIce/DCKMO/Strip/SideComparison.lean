import SquareIce.DCKMO.Comparison.FiniteSideComparison
import SquareIce.DCKMO.Comparison.UntrimmedCrossing

/-!
# The joint side-square crossing estimate in the strip

All three crossings are events in a fixed window. The finite
side-square estimate passes to the flat strip law along the
exhausting rectangles and therefore has the same factor one quarter.
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory Topology SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinkaPlanarFKG SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary SquareIce.RaySpinkaGeneralHeight

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The exact flat strip rectangle has a finite nonempty height space. -/
theorem flatExactStripBoundary_admissible {L R : ℤ} {n : ℕ} (hn : 0 < n) :
    Admissible (flatExactStripBoundary L R n).data := by
  let X := flatExactStripBoundary L R n
  let H := heightsWithTrace X.B X.ξ
  let _ : Finite H := finite_heightsWithTrace_strip (M := 1)
    (fun _ hx => Or.inl (Or.inl hx)) (fun x _ => by
      change |flatFaceHeight x.1| ≤ (1 : ℤ)
      rw [abs_of_nonneg (flatFaceHeight_bounds x.1).1]
      exact (flatFaceHeight_bounds x.1).2)
  have hx : X.ξ ∈ H := by
    refine ⟨?_, fun x => flatFaceHeight_modEq x.1, fun _ _ => rfl⟩
    intro x y hxy
    exact (isHeight_iff_adjacent _).mp flatFaceHeight_isHeight _ _ hxy
  let e := stripExactBoundaryEquivSigned hn X
  exact ⟨Finite.of_equiv H e, Nonempty.map e ⟨⟨X.ξ, hx⟩⟩⟩

/-- A finite-window event has the same mass under the reference strip
law and the uniform signed law on its defining rectangle. -/
theorem referenceFlatStripProbability_window_signed {L R u v : ℤ} {n : ℕ}
    (hn : 0 < n) [Fintype (stripRectangle L R n)] [Admissible (flatExactStripBoundary L R n).data]
    (hu : L ≤ u) (hv : v ≤ R) (P : (stripRectangle u v n → ℤ) → Prop) :
    (referenceStripProbability (flatStripReference_isHeight n) (flatStripReference_parity n)
        (flatStripReference_bound n) L R : Measure (StripHeights (flatStripReference n))).real
      {g | P (restrictToStripRectangle g.1)} =
    (planarSignedUniformMeasure (flatExactStripBoundary L R n).data).real
      {g | P (g.1.1 ∘ Set.inclusion (stripRectangle_subset n hu hv))} := by
  let X := flatExactStripBoundary L R n
  let e := stripExactBoundaryEquivSigned hn X
  let i := Set.inclusion (stripRectangle_subset n hu hv)
  let e' : {g : heightsWithTrace X.B X.ξ // P (g.1 ∘ i)} ≃
      {g : SignedHom X.data // P (g.1.1 ∘ i)} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  rw [referenceStripProbability_window (flatStripReference_isHeight n) (flatStripReference_parity n)
    (flatStripReference_bound n) hu hv P, planarSignedUniformMeasure_real_eq_natCard_div]
  change (Nat.card {g : heightsWithTrace X.B X.ξ // P (g.1 ∘ i)} : ℝ) /
      Nat.card (heightsWithTrace X.B X.ξ) =
    (Nat.card {g : SignedHom X.data // P (g.1.1 ∘ i)} : ℝ) / Nat.card (SignedHom X.data)
  rw [Nat.card_congr e', Nat.card_congr e]

/-- A crossing in the smaller rectangle has the same paths when the
height is restricted to any intermediate domain. -/
theorem faceCrossing_iff_window {D W E : Set Lattice}
    (hDW : D ⊆ W) (hWE : W ⊆ E) (axis : Lattice → ℤ) (a b : ℤ) (P : E → Prop) :
    faceCrossing D axis a b (P ∘ Set.inclusion hWE) ↔ faceCrossing D axis a b P := by
  rw [faceCrossing_iff_restrict hDW, faceCrossing_iff_restrict (hDW.trans hWE)]
  rfl

private theorem stripHorizontalHighCrossing_iff_window {W E : Set Lattice}
    {a b : ℤ} {n : ℕ} (hDW : stripRectangle a b n ⊆ W) (hWE : W ⊆ E)
    (h : E → ℤ) (k : ℤ) :
    stripHorizontalHighCrossing a b n (h ∘ Set.inclusion hWE) k ↔
      stripHorizontalHighCrossing a b n h k :=
  faceCrossing_iff_window hDW hWE Prod.fst a b (fun x => k ≤ h x)

private theorem stripJointSideCrossings_iff_window {W E : Set Lattice}
    {a b : ℤ} {n : ℕ} (hab : a ≤ b) (hDW : stripRectangle (a - n) (b + n) n ⊆ W) (hWE : W ⊆ E)
    (h : E → ℤ) (m : ℤ) :
    stripJointSideCrossings a b n (h ∘ Set.inclusion hWE) m ↔
      stripJointSideCrossings a b n h m :=
  and_congr (stripHorizontalHighCrossing_iff_window
    ((stripRectangle_subset n (by omega) (by omega)).trans hDW) hWE h _)
    (and_congr
      (faceCrossing_iff_window ((stripRectangle_subset n le_rfl (by omega)).trans hDW)
        hWE Prod.snd _ _ (fun x => h x ≤ m + 2))
      (faceCrossing_iff_window ((stripRectangle_subset n (by omega) le_rfl).trans hDW)
        hWE Prod.snd _ _ (fun x => h x ≤ m + 2)))

/-- The side-square comparison in the flat strip. The central crossing
loses one unit of height and the two low side crossings are simultaneous. -/
theorem strip_joint_side_crossings {n : ℕ} (hn : 1 < n) {a b : ℤ} (hab : a < b)
    {m : ℤ} (hm : 2 < m) {ν : ProbabilityMeasure (StripHeights (flatStripReference n))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight n)
      (flatStripReference_parity n) (flatStripReference_bound n)
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    (1 / 4 : ℝ) * (ν : Measure (StripHeights (flatStripReference n))).real
      {g | stripHorizontalHighCrossing a b n g.1 (2 * m)} ≤
    (ν : Measure (StripHeights (flatStripReference n))).real
      {g | stripJointSideCrossings a b n g.1 m} := by
  let u : ℤ := a - n
  let v : ℤ := b + n
  let W := stripRectangle u v n
  have hW : stripRectangle a b n ⊆ W := stripRectangle_subset n (by dsimp only [u]; omega)
    (by dsimp only [v]; omega)
  let H (f : W → ℤ) := stripHorizontalHighCrossing a b n f (2 * m)
  let J (f : W → ℤ) := stripJointSideCrossings a b n f m
  let μ := (ν : Measure (StripHeights (flatStripReference n)))
  have hH : {g : StripHeights (flatStripReference n) | H (restrictToStripRectangle g.1)} =
      {g | stripHorizontalHighCrossing a b n g.1 (2 * m)} :=
    Set.ext fun g => stripHorizontalHighCrossing_iff_window hW (stripRectangle_subset_stripFaces u v n) g.1 _
  have hJ : {g : StripHeights (flatStripReference n) | J (restrictToStripRectangle g.1)} =
      {g | stripJointSideCrossings a b n g.1 m} :=
    Set.ext fun g => stripJointSideCrossings_iff_window hab.le (W := W) Subset.rfl
      (stripRectangle_subset_stripFaces u v n) g.1 _
  change (1 / 4 : ℝ) * μ.real _ ≤ μ.real _
  rw [← hH, ← hJ]
  have ht (P : (W → ℤ) → Prop) :=
    referenceStripProbability_tendsto_window_of_rows
      (flatStripReference_isHeight n) (flatStripReference_parity n) (flatStripReference_bound n)
      hφ hν (flatStripReference_isHeight n) (flatStripReference_parity n) (fun _ _ => rfl)
      (fun j => -(φ j : ℤ)) (fun j => (φ j : ℤ))
      ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop)
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      (show u ≤ v by dsimp only [u, v]; omega) P
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul (ht H)) (ht J)
  filter_upwards [eventually_ge_atTop (u.natAbs + v.natAbs)] with j hj
  have hj' : j ≤ φ j := hφ.id_le j
  have hL : -(φ j : ℤ) ≤ u := by omega
  have hR : v ≤ (φ j : ℤ) := by omega
  let E := stripRectangle (-(φ j : ℤ)) (φ j : ℤ) n
  let _ : Fintype E := Fintype.ofFinite E
  let X := flatExactStripBoundary (-(φ j : ℤ)) (φ j : ℤ) n
  let _ : Admissible X.data := flatExactStripBoundary_admissible (by omega : 0 < n)
  rw [referenceFlatStripProbability_window_signed (by omega) hL hR H,
    referenceFlatStripProbability_window_signed (by omega) hL hR J]
  have heW := stripRectangle_subset n hL hR
  have heH : {g : SignedHom X.data | H (g.1.1 ∘ Set.inclusion heW)} =
      {g | stripHorizontalHighCrossing a b n g.1.1 (2 * m)} :=
    Set.ext fun g => stripHorizontalHighCrossing_iff_window hW heW g.1.1 _
  have heJ : {g : SignedHom X.data | J (g.1.1 ∘ Set.inclusion heW)} =
      {g | stripJointSideCrossings a b n g.1.1 m} :=
    Set.ext fun g => stripJointSideCrossings_iff_window hab.le (W := W) Subset.rfl heW g.1.1 _
  rw [heH, heJ]
  exact finite_strip_joint_side_crossings (-(φ j : ℤ)) a b (φ j : ℤ) hn hab hL hR hm


private theorem middleStrip_crossing_in_tallRectangle {n : ℕ} {l r k k' : ℤ}
    (g : stripFaces (3 * n) → ℤ) (hk : k' ≤ k) :
    StripLongCrossing l r n (middleStripHeight g) k →
      stripHorizontalHighCrossing l r (3 * n) g k' := by
  rintro ⟨u, v, p, hu, hv, hpts⟩
  let shift (x : Lattice) : Lattice := (x.1, x.2 + n)
  let ψ : latticeGraph →g latticeGraph := ⟨shift, by
    intro x y h
    change ColoringAdjacent x y at h
    change ColoringAdjacent (shift x) (shift y)
    rcases h with h | h | h | h
    · exact Or.inl (h ▸ rfl)
    · exact Or.inr (Or.inl (h ▸ rfl))
    · exact Or.inr (Or.inr (Or.inl (h ▸ Prod.ext rfl (by
        change x.2 + 1 + (n : ℤ) = x.2 + n + 1
        omega))))
    · exact Or.inr (Or.inr (Or.inr (h ▸ Prod.ext rfl (by
        change y.2 + (n : ℤ) + 1 = y.2 + 1 + n
        omega))))⟩
  let q := p.map ψ
  have hq (x : Lattice) (hx : x ∈ q.support) :
      x ∈ stripRectangle l r (3 * n) ∧ k ≤ stripHeightExtension g x := by
    change x ∈ (p.map ψ).support at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyR := (hpts y hy).1
    have hy_row : 0 ≤ y.2 ∧ y.2 ≤ (n : ℤ) := hyR.2
    refine ⟨⟨hyR.1, ?_⟩, (hpts y hy).2⟩
    change 0 ≤ y.2 + (n : ℤ) ∧ y.2 + (n : ℤ) ≤ ((3 * n : ℕ) : ℤ)
    omega
  let hE (x : Lattice) (hx : x ∈ q.support) :=
    stripRectangle_subset_stripFaces l r (3 * n) (hq x hx).1
  let w := q.induce (stripFaces (3 * n)) hE
  refine ⟨w.support, w.support_ne_nil, ?_, ?_, ?_, w.isChain_adj_support⟩
  · rw [Walk.head_support]
    exact ⟨(hq _ q.start_mem_support).1, hu⟩
  · rw [Walk.getLast_support]
    exact ⟨(hq _ q.end_mem_support).1, hv⟩
  · intro x hx
    have hmap : x.1 ∈ w.support.map
        (SimpleGraph.Embedding.induce (G := latticeGraph) (stripFaces (3 * n))).toHom :=
      List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [← Walk.support_map] at hmap
    change x.1 ∈ ((q.induce (stripFaces (3 * n)) hE).map _).support at hmap
    rw [Walk.map_induce] at hmap
    have h := hq x.1 hmap
    exact ⟨h.1, hk.trans (by simpa only [stripHeightExtension, dif_pos x.2] using h.2)⟩

/-- The strip vertical event bounds the joint side-square probability
for the (18n)-wide rectangle in the RSW argument. -/
theorem strip_eighteen_joint_side_crossings {n : ℕ} (hne : Even (n : ℤ))
    {K : ℤ} (hKn : K ≤ (n : ℤ)) (hK : 124416 ≤ K) (hKe : Even K)
    {ν : ProbabilityMeasure (StripHeights (flatStripReference (3 * n)))}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : Tendsto (fun j => referenceStripProbability (flatStripReference_isHeight (3 * n))
      (flatStripReference_parity (3 * n)) (flatStripReference_bound (3 * n))
      (-(φ j : ℤ)) (φ j : ℤ)) atTop (𝓝 ν)) :
    let μ := (ν : Measure (StripHeights (flatStripReference (3 * n))))
    let w := 2 * ((n : ℤ) / 408)
    let p := μ.real (middleStripVerticalEvent (Set.Icc 0 w) (K - 1))
    let m := K / 15552 / 2
    (1 / 4 : ℝ) * ((1 / 62208 : ℝ) * (p / 48012) ^ 4) ^ 4000 ≤
      μ.real {g | stripJointSideCrossings 0 (18 * (n : ℤ)) (3 * n) g.1 m} := by
  intro μ w p m
  have hlong := middleStrip_eighteen_crossing_probability_ge hφ hν hne hKn hK hKe
  refine (mul_le_mul_of_nonneg_left hlong (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans ?_
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (fun g hg => middleStrip_crossing_in_tallRectangle g.1 (by dsimp only [m]; omega) hg))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
      (strip_joint_side_crossings (by omega) (show (0 : ℤ) < 18 * (n : ℤ) by omega)
        (by dsimp only [m]; omega : 2 < m) hφ hν)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
