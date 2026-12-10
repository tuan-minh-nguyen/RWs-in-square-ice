import SquareIce.Probability.DCKMOBridgeSelection
import SquareIce.Probability.DCKMOBridgeConditional

/-!
# Averaging the conditional bridge estimate

We partition the simultaneous-crossing event by the two extremal
walks. If their clipped paths intersect, the bridge already exists.
Otherwise the absolute exterior of their quad determines the
selection. We sum the conditional bridge estimate over these
observations and over the selected walks.
-/

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators Function
open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem real_mul_le_inter_of_disjoint_cover {Ω ι : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Set Ω) (A : ι → Set Ω)
    (hcover : (⋃ i, A i) = F) (hdisj : Pairwise (Disjoint on A)) {c : ℝ}
    (h : ∀ i, c * μ.real (A i) ≤ μ.real (A i ∩ G)) :
    c * μ.real F ≤ μ.real (F ∩ G) := by
  rw [← hcover, Set.iUnion_inter, measureReal_iUnion_fintype hdisj (fun _ => MeasurableSet.of_discrete),
    Finset.mul_sum, measureReal_iUnion_fintype
      (fun i j hij => (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun _ => MeasurableSet.of_discrete)]
  exact Finset.sum_le_sum (fun i _ => h i)

private theorem real_mul_le_inter_of_fibres {Ω ι : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Finite Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F G : Set Ω) (f : Ω → ι) {c : ℝ}
    (h : ∀ x ∈ F, c * μ.real (F ∩ f ⁻¹' {f x}) ≤ μ.real ((F ∩ f ⁻¹' {f x}) ∩ G)) :
    c * μ.real F ≤ μ.real (F ∩ G) := by
  classical
  let I := Set.range (fun x : F => f x.1)
  let _ : Fintype I := Fintype.ofFinite I
  let A (i : I) : Set Ω := F ∩ f ⁻¹' {i.1}
  apply real_mul_le_inter_of_disjoint_cover μ F G A
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact hi.1
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨f x, ⟨⟨x, hx⟩, rfl⟩⟩, hx, rfl⟩
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hne (Subtype.ext ((show f x = i.1 from hi.2).symm.trans hj.2))
  · intro i
    obtain ⟨x, hx⟩ := i.2
    change f x.1 = i.1 at hx
    simpa only [A, hx] using h x.1 x.2

/-- Restricting an exterior height to the observation window gives its
values on every supported face. The value outside the ambient domain
is immaterial to paths in that window. -/
noncomputable def heightOnLattice {D : Set Lattice} (g : D → ℤ) (x : Lattice) : ℤ := by
  classical
  exact if hx : x ∈ D then g ⟨x, hx⟩ else 0

@[simp] theorem heightOnLattice_apply {D : Set Lattice} (g : D → ℤ) (x : D) :
    heightOnLattice g x.1 = g x := by
  classical
  simp only [heightOnLattice, dif_pos x.2]

/-- A clipped high crossing with both ends in the prescribed slit and
with all faces strictly inside the artificial vertical sides. -/
def highWindowCrossing (l r : ℤ) (n : ℕ) (I : Set ℤ) (h : Lattice → ℤ) (k : ℤ) : Prop :=
  ∃ p : ClippedStripCrossing n, p.start.1 ∈ I ∧ p.finish.1 ∈ I ∧
    ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioo l r ∧ k ≤ h x

/-- In a finite rectangle with flat exterior, two high crossings in
the central strip give a bridge between their lower slits. The
exterior boundary can be placed arbitrarily far from the window. -/
theorem bridge_probability_ge_two_highWindowCrossings {R S : Set ℤ}
    [R.OrdConnected] [S.OrdConnected] [Fintype (R ×ˢ S : Set Lattice)]
    (C : NonnegativeExactBoundary (R ×ˢ S)) [Admissible C.data] (hE : OddParityPropagating (R ×ˢ S))
    (hflat : ∀ x ∈ C.B, C.ξ x = flatFaceHeight x.1)
    {n : ℕ} (hn : 1 < n) {l r w K b : ℤ} (hl : l < 0) (hr : 3 * w < r)
    (hw : 0 < w) (hwidth : 68 * (3 * w) ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K)
    (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b)
    (hD : stripRectangle l r n ⊆ R ×ˢ S)
    (hfar : ∀ x ∈ C.B, ∀ a ∈ stripRectangle l r n,
      K ≤ |x.1.1 - a.1| + |x.1.2 - a.2|) :
    let I : Set ℤ := Set.Icc 0 w
    let J : Set ℤ := Set.Icc (2 * w) (3 * w)
    let absHeight (g : SignedHom C.data) := heightOnLattice (fun x => |g.1.1 x|)
    let T := {g | highWindowCrossing l r n I (absHeight g) (K - 1) ∧
      highWindowCrossing l r n J (absHeight g) (K - 1)}
    let G := {g | StripBridge l r n I J (absHeight g) b}
    let μ := planarSignedUniformMeasure C.data
    (1 / 31104 : ℝ) * μ.real T ≤ μ.real G := by
  classical
  intro I J H T G μ
  let E := R ×ˢ S
  let m := K - 1
  let N (g : SignedHom C.data) (x : Lattice) := -(H g x)
  let Pair := latticeGraph.Walk (r, 0) (r, (n : ℤ)) × latticeGraph.Walk (-l, 0) (-l, (n : ℤ))
  let EI (g : SignedHom C.data) := stripBridgeEntrances l r I (N g) (-m)
  let EJ (g : SignedHom C.data) := stripBridgeEntrances l r J (N g) (-m)
  let Select (g : SignedHom C.data) (s : Pair) :=
    IsLeftmostStripCrossing l r n (EI g 0) (EI g n) (N g) (-m) s.1 ∧
    IsRightmostStripCrossing l r n (EJ g 0) (EJ g n) (N g) (-m) s.2
  let W := {g | ∃ s, Select g s}
  have hlr : l < r := by omega
  have hTW : T ⊆ W := by
    rintro g ⟨⟨p, hp₀, hp₁, hp⟩, ⟨q, hq₀, hq₁, hq⟩⟩
    obtain ⟨L, hL⟩ := exists_leftmost_bridgePath hlr hn hp₀ hp₁ (p := p)
      (h := N g) (k := -m) (fun x hx => ⟨(hp x hx).1, neg_le_neg (hp x hx).2⟩)
    obtain ⟨R, hR⟩ := exists_rightmost_bridgePath hlr hn hq₀ hq₁ (p := q)
      (h := N g) (k := -m) (fun x hx => ⟨(hq x hx).1, neg_le_neg (hq x hx).2⟩)
    exact ⟨(L, R), hL, hR⟩
  let key (g : W) : Pair := Classical.choose g.2
  have hkey (g : W) : Select g.1 (key g) := Classical.choose_spec g.2
  let Sels := Set.range key
  let _ : Fintype Sels := Fintype.ofFinite _
  let F (s : Sels) := {g | Select g s.1}
  have hcover : (⋃ s, F s) = W := by
    ext g
    constructor
    · intro hh
      obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hh
      exact ⟨s.1, hs⟩
    · intro hg
      exact Set.mem_iUnion.mpr ⟨⟨key ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩, hkey ⟨g, hg⟩⟩
  have hdisj : Pairwise (Disjoint on F) := by
    intro s t hne
    refine Set.disjoint_left.mpr (fun g hg hg' => hne (Subtype.ext (Prod.ext ?_ ?_)))
    · exact isLeftmostStripCrossing_unique hlr hn hg.1 hg'.1
    · exact isRightmostStripCrossing_unique hlr hn hg.2 hg'.2
  have hbound (s : Sels) : (1 / 31104 : ℝ) * μ.real (F s) ≤ μ.real (F s ∩ G) := by
    obtain ⟨g₀, h₀⟩ := s.2
    have hg₀ : Select g₀.1 s.1 := h₀ ▸ hkey g₀
    obtain ⟨p, hp⟩ := exists_clipped_portion_of_leftmost_for_any_entrances hn hg₀.1
    obtain ⟨q, hq⟩ := exists_clipped_portion_of_rightmost_for_any_entrances hn hg₀.2
    have hp' (g : SignedHom C.data) (hg : g ∈ F s) :=
      hp (EI g 0) (EI g n) (N g) (fun _ hx => ⟨hx.2.1.2, hx.2.2⟩)
        (fun _ hx => ⟨hx.2.1.2, hx.2.2⟩) hg.1
    have hq' (g : SignedHom C.data) (hg : g ∈ F s) :=
      hq (EJ g 0) (EJ g n) (N g) (fun _ hx => ⟨hx.2.1.1, hx.2.2⟩)
        (fun _ hx => ⟨hx.2.1.1, hx.2.2⟩) hg.2
    have hp₀ : p.start.1 ∈ I := (hp' g₀.1 hg₀).1.1
    have hp₁ : p.finish.1 ∈ I := (hp' g₀.1 hg₀).2.1.1
    have hq₀ : q.start.1 ∈ J := (hq' g₀.1 hg₀).1.1
    have hq₁ : q.finish.1 ∈ J := (hq' g₀.1 hg₀).2.1.1
    have hs₀ : p.start.1 < q.start.1 := by have := hp₀.2; have := hq₀.1; omega
    have hs₁ : p.finish.1 ≤ q.finish.1 := by have := hp₁.2; have := hq₁.1; omega
    have hPK (g : SignedHom C.data) (hg : g ∈ F s) (x : Lattice) (hx : x ∈ p.walk.support) :
        x ∈ stripRectangle l r n ∧ m ≤ H g x := by
      have h := (hp' g hg).2.2 x hx
      exact ⟨⟨⟨h.1.1, h.1.2.le⟩, p.rows x hx⟩, le_of_neg_le_neg h.2⟩
    have hQK (g : SignedHom C.data) (hg : g ∈ F s) (x : Lattice) (hx : x ∈ q.walk.support) :
        x ∈ stripRectangle l r n ∧ m ≤ H g x := by
      have h := (hq' g hg).2.2 x hx
      exact ⟨⟨⟨h.1.1.le, h.1.2⟩, q.rows x hx⟩, le_of_neg_le_neg h.2⟩
    have hbm : b ≤ m := by dsimp only [m]; omega
    by_cases hd : p.walk.support.Disjoint q.walk.support
    swap
    · have hmeet : ∃ x ∈ p.walk.support, x ∈ q.walk.support := by
        by_contra! hn
        exact hd (List.disjoint_left.mpr hn)
      obtain ⟨x, hx, hx'⟩ := hmeet
      have hFG : F s ⊆ G := by
        intro g hg
        have hP' (y : Lattice) (hy : y ∈ p.walk.support) : y ∈ stripRectangle l r n ∧ b ≤ H g y :=
          ⟨(hPK g hg y hy).1, hbm.trans (hPK g hg y hy).2⟩
        have hQ' (y : Lattice) (hy : y ∈ q.walk.support) : y ∈ stripRectangle l r n ∧ b ≤ H g y :=
          ⟨(hQK g hg y hy).1, hbm.trans (hQK g hg y hy).2⟩
        exact stripBridge_of_connecting_walk p q hp₀ hq₀ hP' hQ' hx hx' (Walk.nil' x)
          (fun y hy => by
            change y ∈ [x] at hy
            exact (List.mem_singleton.mp hy).symm ▸ hP' x hx)
      rw [Set.inter_eq_left.mpr hFG]
      exact mul_le_of_le_one_left measureReal_nonneg (by norm_num)
    have hγ := p.betweenCycle_isCycle (by omega) hs₀ hs₁ hd
    let V := latticeCycleInterior (p.betweenCycle q hs₀.le hs₁)
    let D := generatedFaceDomain V
    obtain ⟨hV, hR, hrect⟩ := betweenCycle_subset_selected_domains hlr hn hg₀.1 hg₀.2 p q
      hs₀ hs₁ hd (hp' g₀.1 hg₀) (hq' g₀.1 hg₀)
    let hDE : D ⊆ E := hrect.trans hD
    let B := generatedFaceBoundary V
    let Obs := NonnegativeExactBoundary.fixedExteriorFaces hDE B
    let obs (g : SignedHom C.data) (x : Obs) := |g.1.1 x.1|
    have hrow (x : Lattice) (hx : x ∈ D) : 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ) := (hrect hx).2
    have houter (x : D) (hx : Set.inclusion hDE x ∈ C.B) : x ∈ B := by
      have h := hfar (Set.inclusion hDE x) hx x.1 (hrect x.2)
      change K ≤ |x.1.1 - x.1.1| + |x.1.2 - x.1.2| at h
      simp only [sub_self, abs_zero, add_zero] at h
      omega
    apply real_mul_le_inter_of_fibres μ (F s) G obs
    intro f hf
    let fₐ := absoluteOfSignedHom C.data f
    let O := absoluteOfSignedHom C.data ⁻¹' absoluteTraceEvent C.data Obs fₐ
    have hO (g : SignedHom C.data) : g ∈ O ↔ obs g = obs f := by
      constructor
      · intro hg
        funext x
        exact hg x.1 x.2
      · intro hg x hx
        exact congrFun hg ⟨x, hx⟩
    have hsel (g : SignedHom C.data) (hg : g ∈ O) : g ∈ F s := by
      have hagree (x : Lattice) (hx : ¬ faceCorners x ⊆ V) : N f x = N g x := by
        by_cases he : x ∈ E
        · let y : E := ⟨x, he⟩
          have hy : y ∈ Obs := by
            by_cases hyD : x ∈ D
            · exact Or.inl ⟨⟨x, hyD⟩, hx, rfl⟩
            · exact Or.inr hyD
          have hh := congrFun ((hO g).mp hg).symm ⟨y, hy⟩
          change |f.1.1 y| = |g.1.1 y| at hh
          change -heightOnLattice (fun v => |f.1.1 v|) y.1 = -heightOnLattice (fun v => |g.1.1 v|) y.1
          simp only [heightOnLattice_apply, hh]
        · have he' : x ∉ R ×ˢ S := he
          simp only [N, H, heightOnLattice, dif_neg he']
      exact (bridgePath_extrema_congr_of_agree hlr hn I J s.1.1 s.1.2 hrow hV hR hagree).mp hf
    have hslice : F s ∩ obs ⁻¹' {obs f} = O := by
      ext g
      exact ⟨fun hg => (hO g).mpr hg.2, fun hg => ⟨hsel g hg, (hO g).mp hg⟩⟩
    have habs (x : E) (hx : x.1 ∈ p.walk.support ∨ x.1 ∈ q.walk.support) :
        m ≤ fₐ.1.1 x := by
      change m ≤ |f.1.1 x|
      exact hx.elim (fun he => by simpa only [H, heightOnLattice_apply] using (hPK f hf x.1 he).2)
        (fun he => by simpa only [H, heightOnLattice_apply] using (hQK f hf x.1 he).2)
    have hfar' (x : E) (hx : x ∈ C.B) (a : Lattice)
        (ha : a ∈ p.walk.support ∨ a ∈ q.walk.support) :
        K ≤ |x.1.1 - a.1| + |x.1.2 - a.2| :=
      hfar x hx a (ha.elim (fun ha => (hPK f hf a ha).1) (fun ha => (hQK f hf a ha).1))
    have hestimate := stripBetween_bridge_on_absoluteTrace_ge C hE hflat (by omega) p q
      hs₀.le hs₁ hγ (by omega) hwidth hKn hK hKe hlevel
      ⟨hp₀.1, by have := hp₀.2; omega⟩ ⟨by have := hq₀.1; omega, hq₀.2⟩
      ⟨hp₁.1, by have := hp₁.2; omega⟩ ⟨by have := hq₁.1; omega, hq₁.2⟩
      hlr.le (fun x hx => (hPK f hf x hx).1) (fun x hx => (hQK f hf x hx).1)
      hfar' hDE houter fₐ habs
    rw [hslice]
    refine hestimate.trans (measureReal_mono ?_)
    rintro g ⟨hg, path, hne, ha, hb, hm, hchain⟩
    have hgf := hsel g hg
    have hP' (x : Lattice) (hx : x ∈ p.walk.support) : x ∈ stripRectangle l r n ∧ b ≤ H g x :=
      ⟨(hPK g hgf x hx).1, hbm.trans (hPK g hgf x hx).2⟩
    have hQ' (x : Lattice) (hx : x ∈ q.walk.support) : x ∈ stripRectangle l r n ∧ b ≤ H g x :=
      ⟨(hQK g hgf x hx).1, hbm.trans (hQK g hgf x hx).2⟩
    let p' := Walk.ofSupport path hne hchain
    let i : planarGraph D →g latticeGraph := ⟨Subtype.val, fun h => h⟩
    have hp' (x : Lattice) (hx : x ∈ (p'.map i).support) : x ∈ stripRectangle l r n ∧ b ≤ H g x := by
      rw [Walk.support_map, List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      have ha' : a ∈ path := by simpa only [p', Walk.support_ofSupport] using ha
      refine ⟨hrect a.2, ?_⟩
      change b ≤ heightOnLattice (fun x => |g.1.1 x|) (Set.inclusion hDE a).1
      rw [heightOnLattice_apply]
      exact (hm a ha').2
    exact ⟨hg, stripBridge_of_connecting_walk p q hp₀ hq₀ hP' hQ' hb ha (p'.map i).reverse
      (fun x hx => hp' x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx))⟩
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hTW) (by norm_num)).trans
    ((real_mul_le_inter_of_disjoint_cover μ W G F hcover hdisj hbound).trans
      (measureReal_mono Set.inter_subset_right))

end SquareIce.RaySpinka.DCKMOBoundaryPushing
