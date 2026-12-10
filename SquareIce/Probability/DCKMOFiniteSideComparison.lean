import SquareIce.Probability.DCKMOBridgeStripLimit
import SquareIce.Probability.DCKMOFiniteObservation
import SquareIce.Probability.DCKMOSideSquareBound
import SquareIce.Probability.DCKMOSublevelObservation

/-!
# The joint crossing estimate in a finite strip rectangle

For the central rectangle we explore the low vertices reachable from
the top row and reveal their neighbours. The absence of a low vertical
crossing is determined by this observation. It lies between two high
horizontal crossing events with consecutive thresholds. On each
observation the reflected boundary permits the two side-square
comparisons. This proves the joint bound used in DCKMO Section 3.5
(DOI 10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.AbsoluteCrossingSelection

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- A crossing in a specified set of faces with endpoints on two
prescribed rows or columns. -/
def faceCrossing {E : Set Lattice} (D : Set Lattice) (axis : Lattice → ℤ)
    (a b : ℤ) (P : E → Prop) : Prop :=
  Crossing {x | x.1 ∈ D} {x | x.1 ∈ D ∧ axis x.1 = a} {x | x.1 ∈ D ∧ axis x.1 = b}
    (planarGraph E).Adj P

theorem faceCrossing_iff_restrict {D E : Set Lattice} (hDE : D ⊆ E)
    (axis : Lattice → ℤ) (a b : ℤ) (P : E → Prop) :
    faceCrossing D axis a b P ↔
      Crossing Set.univ {x : D | axis x.1 = a} {x : D | axis x.1 = b}
        (planarGraph D).Adj (P ∘ Set.inclusion hDE) := by
  have hside (z : ℤ) :
      Set.inclusion hDE '' {x : D | axis x.1 = z} = {x : E | x.1 ∈ D ∧ axis x.1 = z} := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.2, hu⟩
    · rintro ⟨hx, hz⟩
      exact ⟨⟨x.1, hx⟩, hz, Subtype.ext rfl⟩
  have hdom :
      Set.inclusion hDE '' (Set.univ : Set D) = {x : E | x.1 ∈ D} := by
    ext x
    constructor
    · rintro ⟨u, _, rfl⟩
      exact u.2
    · intro hx
      exact ⟨⟨x.1, hx⟩, Set.mem_univ _, Subtype.ext rfl⟩
  rw [faceCrossing, ← hdom, ← hside a, ← hside b, crossing_image_inclusion_iff]

private theorem rectangle_low_crossing_iff_reach {D E : Set Lattice}
    (hDE : D ⊆ E) (n : ℕ) (h : E → ℤ) (k : ℤ) :
    faceCrossing D Prod.snd (n : ℤ) 0 (fun x => h x ≤ k) ↔
      ∃ z : D, z.1.2 = 0 ∧ SublevelReach (planarGraph D) {x | x.1.2 = (n : ℤ)}
        (h ∘ Set.inclusion hDE) k z := by
  rw [faceCrossing_iff_restrict hDE]
  constructor
  · rintro ⟨γ, hn, ha, hz, hh, hc⟩
    let p : (planarGraph D).Walk (γ.head hn) (γ.getLast hn) := Walk.ofSupport γ hn hc
    refine ⟨γ.getLast hn, hz, SublevelReach.of_walk p ?_ (.start ha (hh _ (List.head_mem hn)).2)⟩
    intro v hv
    change v ∈ (Walk.ofSupport γ hn hc).support at hv
    rw [Walk.support_ofSupport] at hv
    exact (hh v hv).2
  · rintro ⟨z, hz, hreach⟩
    obtain ⟨a, ha, p, hp⟩ := hreach.exists_walk
    exact ⟨p.support, p.support_ne_nil, by simpa only [Walk.head_support] using ha,
      by simpa only [Walk.getLast_support, Set.mem_ofPred_eq] using hz,
      fun x hx => ⟨Set.mem_univ _, hp x hx⟩, p.isChain_adj_support⟩

private theorem rectangle_high_succ_excludes_low_vertical
    {a b : ℤ} {n : ℕ} (hn : 0 < n) {E : Set Lattice} (hDE : stripRectangle a b n ⊆ E)
    (h : E → ℤ) (k : ℤ) :
    faceCrossing (stripRectangle a b n) Prod.fst a b (fun x => k + 1 ≤ h x) →
      ¬ faceCrossing (stripRectangle a b n) Prod.snd (n : ℤ) 0 (fun x => h x ≤ k) := by
  rw [faceCrossing_iff_restrict hDE, faceCrossing_iff_restrict hDE]
  intro hh hl
  obtain ⟨u, hu, v, hv, p, hp⟩ := exists_lattice_walk_of_planarCrossing hh
  obtain ⟨s, hs, s', hs', q, hq⟩ := exists_lattice_walk_of_planarCrossing hl
  let w := q.reverse.bypass
  have hq' (x : Lattice) (hx : x ∈ w.support) := hq x (by
    have h := q.reverse.support_bypass_subset_support hx
    simpa only [Walk.support_reverse, List.mem_reverse] using h)
  obtain ⟨x, hxw, hxp⟩ := rectCrossings_intersect (show (0 : ℤ) < (n : ℤ) by omega)
    w q.reverse.bypass_isPath.isTrail p hs' hs hu hv
    (fun x hx => by obtain ⟨y, rfl, _, _⟩ := hq' x hx; exact y.2)
    (fun x hx => by obtain ⟨y, rfl, _, _⟩ := hp x hx; exact y.2)
  obtain ⟨y, hy, _, hyh⟩ := hq' x hxw
  obtain ⟨z, hz, _, hzh⟩ := hp x hxp
  have he : y = z := Subtype.ext (hy.trans hz.symm)
  rw [← he] at hzh
  exact (not_le_of_gt (lt_add_one k)) (hzh.trans hyh)

private theorem rectangle_high_of_no_low_vertical {a b : ℤ} {n : ℕ}
    (hn : 1 < n) (hab : a < b) {E : Set Lattice} (hDE : stripRectangle a b n ⊆ E)
    (h : E → ℤ) (hstep : ∀ x y, (planarGraph E).Adj x y → |h x - h y| = 1) (k : ℤ) :
    (¬ faceCrossing (stripRectangle a b n) Prod.snd (n : ℤ) 0 (fun x => h x ≤ k)) →
      faceCrossing (stripRectangle a b n) Prod.fst a b (fun x => k ≤ h x) := by
  let W := rectangularPrimalCells a b 0 n
  have hWt : generatedFaceDomain W = stripRectangle a b n :=
    generatedFaceDomain_rectangle_eq hab (by omega)
  let hi : generatedFaceDomain W ⊆ E := fun _ hx => hDE (hWt ▸ hx)
  have hstep' (x y : generatedFaceDomain W) (hxy : ColoringAdjacent x.1 y.1) :
      |(h ∘ Set.inclusion hi) x - (h ∘ Set.inclusion hi) y| = 1 :=
    hstep _ _ hxy
  rw [← hWt, faceCrossing_iff_restrict hi, faceCrossing_iff_restrict hi]
  intro hl
  by_contra hh
  exact hl (rectangle_vertical_low_of_no_horizontal_high a b hn hab _ k hstep' hh)


/-- High left-to-right crossing, with the vertical extent of the
rectangle equal to that of the strip. -/
def stripHorizontalHighCrossing {E : Set Lattice} (a b : ℤ) (n : ℕ)
    (h : E → ℤ) (k : ℤ) : Prop :=
  faceCrossing (stripRectangle a b n) Prod.fst a b (fun x => k ≤ h x)

/-- Low top-to-bottom crossing of the indicated part of the strip. -/
def stripVerticalLowCrossing {E : Set Lattice} (a b : ℤ) (n : ℕ)
    (h : E → ℤ) (k : ℤ) : Prop :=
  faceCrossing (stripRectangle a b n) Prod.snd (n : ℤ) 0 (fun x => h x ≤ k)

/-- The joint event for the central rectangle and the two adjacent
squares, under the unreflected heights. -/
def stripJointSideCrossings {E : Set Lattice} (a b : ℤ) (n : ℕ)
    (h : E → ℤ) (m : ℤ) : Prop :=
  stripHorizontalHighCrossing a b n h (2 * m - 1) ∧
    stripVerticalLowCrossing (a - n) a n h (m + 2) ∧
    stripVerticalLowCrossing b (b + n) n h (m + 2)

/-- In a rectangle with flat boundary, an ordinary high horizontal
crossing gives a joint high crossing and two low side crossings
with a factor of at least one quarter in probability. -/
theorem finite_strip_joint_side_crossings (L a b R : ℤ) {n : ℕ}
    [Fintype (stripRectangle L R n)] [Admissible (flatExactStripBoundary L R n).data]
    (hn : 1 < n) (hab : a < b) (hL : L ≤ a - (n : ℤ)) (hR : b + (n : ℤ) ≤ R)
    {m : ℤ} (hm : 2 < m) :
    let X := flatExactStripBoundary L R n
    let μ := planarSignedUniformMeasure X.data
    (1 / 4 : ℝ) * μ.real {g | stripHorizontalHighCrossing a b n g.1.1 (2 * m)} ≤
      μ.real {g | stripJointSideCrossings a b n g.1.1 m} := by
  classical
  intro X μ
  let E := stripRectangle L R n
  let D := stripRectangle a b n
  have hDE : D ⊆ E := stripRectangle_subset n (by omega) (by omega)
  let i := Set.inclusion hDE
  let S := {x : D | x.1.2 = (n : ℤ)}
  let G := planarGraph D
  let h (g : SignedHom X.data) : D → ℤ := g.1.1 ∘ i
  let k := 2 * m - 1
  let obs (g : SignedHom X.data) := sublevelObservationValues G S (h g) k
  let F : Set (SignedHom X.data) :=
    {g | ¬ ∃ z : D, z.1.2 = 0 ∧ SublevelReach G S (h g) k z}
  let V : Set (SignedHom X.data) :=
    {g | stripVerticalLowCrossing (a - n) a n g.1.1 (m + 2) ∧
      stripVerticalLowCrossing b (b + n) n g.1.1 (m + 2)}
  have hrows (x : E) (hx : x.1.2 = (n : ℤ) ∨ x.1.2 = 0) : x ∈ X.B := by
    exact Or.inl (hx.elim Or.inr Or.inl)
  have hflat (g : SignedHom X.data) (x : E) (hx : x ∈ X.B) :
      g.1.1 x = flatFaceHeight x.1 := (X.signedCondition_data_iff g.1).mp g.2 x hx
  have hF (g : SignedHom X.data) : g ∈ F ↔ ¬ stripVerticalLowCrossing a b n g.1.1 k :=
    not_congr (rectangle_low_crossing_iff_reach hDE n g.1.1 k).symm
  have hHighF : {g | stripHorizontalHighCrossing a b n g.1.1 (2 * m)} ⊆ F := by
    intro g hg
    change stripHorizontalHighCrossing a b n g.1.1 (2 * m) at hg
    exact (hF g).mpr (rectangle_high_succ_excludes_low_vertical (by omega) hDE g.1.1 k
      (by simpa only [stripHorizontalHighCrossing, k, sub_add_cancel] using hg))
  have hFHigh (g : SignedHom X.data) (hg : g ∈ F) :
      stripHorizontalHighCrossing a b n g.1.1 k :=
    rectangle_high_of_no_low_vertical hn hab hDE g.1.1 (fun _ _ hxy => g.1.2.1 hxy) k ((hF g).mp hg)
  have hjoint : (1 / 4 : ℝ) * μ.real F ≤ μ.real (F ∩ V) := by
    apply real_mul_le_inter_of_fibres μ F V obs
    intro g hg
    let O := sublevelObservation G S (h g) k
    let B : Set E := X.B ∪ i '' O
    have hXB : X.B ⊆ B := Set.subset_union_left
    let C := exactObservationEvent X B g
    have hmem (f : SignedHom X.data) : f ∈ C ↔ obs f = obs g := by
      change (∀ x ∈ B, f.1.1 x = g.1.1 x) ↔ obs f = obs g
      rw [sublevelObservationValues_eq_iff]
      constructor
      · intro hf x hx
        exact hf (i x) (Or.inr ⟨x, hx, rfl⟩)
      · intro hf x hx
        rcases hx with hx | ⟨y, hy, rfl⟩
        · exact (hflat f x hx).trans (hflat g x hx).symm
        · exact hf y hy
    have hC : F ∩ obs ⁻¹' {obs g} = C := by
      ext f
      constructor
      · exact fun hf => (hmem f).mpr hf.2
      · intro hf
        have he := (hmem f).mp hf
        have ha : ∀ x ∈ O, h f x = h g x := sublevelObservationValues_eq_iff.mp he
        refine ⟨?_, he⟩
        rintro ⟨z, hz, hr⟩
        exact hg ⟨z, hz, (sublevelReach_iff_of_agree_on_observation ha z).mpr hr⟩
    have hcap (x : E) (hx : x ∈ B) : g.1.1 x ≤ 2 * m := by
      rcases hx with hx | ⟨y, hy, rfl⟩
      · rw [hflat g x hx]
        have h := (flatFaceHeight_bounds x.1).2
        omega
      · have hS (v : D) (hv : v ∈ S) : h g v ≤ k := by
          have he := hflat g (i v) (hrows _ (Or.inl hv))
          change g.1.1 (i v) = flatFaceHeight v.1 at he
          have hh := (flatFaceHeight_bounds v.1).2
          change g.1.1 (i v) ≤ k
          dsimp only [k]
          omega
        have hstep (x y : D) (hxy : G.Adj x y) : h g y ≤ h g x + 1 := by
          have he := g.1.2.1 (v := i x) (w := i y) hxy
          have hl := (abs_le.mp he.le).1
          change g.1.1 (i y) ≤ g.1.1 (i x) + 1
          omega
        simpa only [h, Function.comp_apply, k, sub_add_cancel] using
          sublevelObservation_height_le hS (fun {_ _} hxy => hstep _ _ hxy) hy
    let Y := reflectedObservationBoundary X B g (2 * m) hcap
    let hEven : Even (2 * m) := even_two_mul m
    let _ : Admissible Y.data := reflectedObservationBoundary_admissible X B hXB g _ hEven hcap
    let P (l : ℤ) (f : E → ℤ) :=
      faceCrossing (stripRectangle l (l + n) n) Prod.snd (n : ℤ) 0 (fun x => m - 2 ≤ f x)
    let Ql : Set (SignedHom Y.data) := {f | P (a - n) f.1.1}
    let Qr : Set (SignedHom Y.data) := {f | P b f.1.1}
    let μY := planarSignedUniformMeasure Y.data
    have hYrows (x : E) (hx : x.1.2 = (n : ℤ) ∨ x.1.2 = 0) :
        x ∈ Y.B ∧ 2 * m - 1 ≤ Y.ξ x := by
      refine ⟨Or.inl (hrows x hx), ?_⟩
      change _ ≤ 2 * m - g.1.1 x
      rw [hflat g x (hrows x hx)]
      have hh := (flatFaceHeight_bounds x.1).2
      omega
    have half (l : ℤ) (hl : L ≤ l) (hr : l + (n : ℤ) ≤ R)
        (hout : l + (n : ℤ) ≤ a ∨ b ≤ l) :
        (1 / 2 : ℝ) ≤ μY.real {f | P l f.1.1} := by
      let W := rectangularPrimalCells l (l + n) 0 n
      let U := generatedFaceDomain W
      have hlr : l < l + (n : ℤ) := by omega
      have hU : U = stripRectangle l (l + n) n :=
        generatedFaceDomain_rectangle_eq hlr (by omega)
      have hUE : U ⊆ E := hU.symm ▸ stripRectangle_subset n hl hr
      have hfin : (stripRectangle l (l + n) n).Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
      let _ : Fintype U := (hU.symm ▸ hfin : U.Finite).fintype
      have hshared (x : U) (hx : Set.inclusion hUE x ∈ Y.B) :
          x ∈ generatedFaceBoundary W := by
        have hxd := (le_of_eq hU) x.2
        change (l ≤ x.1.1 ∧ x.1.1 ≤ l + (n : ℤ)) ∧ (0 ≤ x.1.2 ∧ x.1.2 ≤ (n : ℤ)) at hxd
        apply (generatedFaceBoundary_rectangle_iff hlr (by omega) x).mpr
        change Set.inclusion hUE x ∈ X.B ∪ i '' O at hx
        rcases hx with hx | ⟨y, _, heq⟩
        · change (x.1.2 = 0 ∨ x.1.2 = (n : ℤ)) ∨ x.1.1 = L ∨ x.1.1 = R at hx
          omega
        · have hy := y.2
          change (a ≤ y.1.1 ∧ y.1.1 ≤ b) ∧ (0 ≤ y.1.2 ∧ y.1.2 ≤ (n : ℤ)) at hy
          have heq' : y.1.1 = x.1.1 := congrArg (fun z : E => z.1.1) heq
          omega
      have hhalf := sideSquare_crossingProbability_ge_half Y
        (oddParityPropagating_stripRectangle (by omega)) l hn rfl hUE hm
        (fun x hx => hYrows (Set.inclusion hUE x) hx) hshared
      refine hhalf.trans (measureReal_mono ?_)
      intro f hf
      change faceCrossing (stripRectangle l (l + n) n) Prod.snd (n : ℤ) 0 (fun x => m - 2 ≤ f.1.1 x)
      rw [← hU, faceCrossing_iff_restrict hUE]
      exact (crossing_image_inclusion_iff hUE _ _ _ _).mp hf
    have hQl : (1 / 2 : ℝ) ≤ μY.real Ql := by
      have he : a - (n : ℤ) + n = a := by omega
      exact half (a - n) hL (by rw [he]; omega) (Or.inl he.le)
    have hQr : (1 / 2 : ℝ) ≤ μY.real Qr := half b (by omega) (by omega) (Or.inr le_rfl)
    have hpmono (l : ℤ) : IncreasingEvent {f : SignedHom Y.data | P l f.1.1} := by
      rintro f f' hle ⟨γ, hnγ, ha, hz, hmem, hchain⟩
      exact ⟨γ, hnγ, ha, hz, fun x hx => ⟨(hmem x hx).1, (hmem x hx).2.trans (hle x)⟩, hchain⟩
    have hprod : (1 / 4 : ℝ) ≤ μY.real (Ql ∩ Qr) := by
      have h := (mul_le_mul hQl hQr (by norm_num) measureReal_nonneg).trans
        (planarSignedUniformMeasure_real_mul_le_inter Y.data Ql Qr (hpmono _) (hpmono _))
      norm_num at h
      exact h
    have heV : {f : SignedHom X.data | P (a - n) (fun x => 2 * m - f.1.1 x) ∧
        P b (fun x => 2 * m - f.1.1 x)} = V := by
      ext f
      have he : (fun x : E => m - 2 ≤ 2 * m - f.1.1 x) = (fun x => f.1.1 x ≤ m + 2) := by
        funext x
        exact propext (by omega)
      simp only [P, V, stripVerticalLowCrossing, Set.mem_ofPred_eq, he, sub_add_cancel]
    have hmass := real_inter_exactObservation_eq_mul X B hXB g (2 * m) hEven hcap
      (fun f => P (a - n) f ∧ P b f)
    change μ.real (C ∩ {f | P (a - n) (fun x => 2 * m - f.1.1 x) ∧
      P b (fun x => 2 * m - f.1.1 x)}) = μ.real C * μY.real (Ql ∩ Qr) at hmass
    rw [hC, ← heV, hmass, mul_comm (1 / 4 : ℝ)]
    exact mul_le_mul_of_nonneg_left hprod measureReal_nonneg
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hHighF) (by norm_num)).trans
    (hjoint.trans (measureReal_mono ?_))
  exact fun g hg => ⟨hFHigh g hg.1, hg.2⟩

end SquareIce.RaySpinka.DCKMOBoundaryPushing
