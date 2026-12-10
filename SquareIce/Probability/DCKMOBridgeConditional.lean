import SquareIce.Probability.DCKMOAbsoluteTrace
import SquareIce.Probability.DCKMOBridgeSigns
import SquareIce.Probability.DCKMOBridgeInner
import SquareIce.Probability.DCKMOBridgeExteriorLaw

/-!
# The conditional bridge estimate

For two fixed high absolute-height paths, use the least compatible
absolute observation. Positive signs on the two paths give the
signed boundary comparison. The spatial Markov law and the ordered
absolute traces then give the estimate for each realized observation.
-/

set_option autoImplicit false
set_option warningAsError true

open Set MeasureTheory SimpleGraph
open SquareIce Environment InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinkaPlanarFKG
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.SignedCrossingSign
open SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity
open SquareIce.RaySpinka.DCKMOBoundaryPushing.SlitCrossingFamilies

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem flatFaceHeight_le_nonnegative {E : Set Lattice} (hE : OddParityPropagating E)
    (h : PlanarProfile E) (x : E) : flatFaceHeight x.1 ≤ h.1 x := by
  have h₀ := h.2.2 x
  by_cases he : EvenVertex x.1
  · have hF : flatFaceHeight x.1 = 0 := Int.even_iff.mp he
    exact hF.symm ▸ h₀
  · have hh := Int.odd_iff.mp (odd_height_value_of_oddParityPropagating hE ⟨h.1, h.2.1⟩ x he)
    have hF : flatFaceHeight x.1 ≤ 1 := (flatFaceHeight_bounds x.1).2
    change h.1 x % 2 = 1 at hh
    omega

private theorem topTwo_le_of_high {E : Set Lattice} (h : PlanarHeight E) (x : E)
    {K : ℤ} (hKe : Even K) (hhigh : K - 1 ≤ h.1 x) :
    K - flatFaceHeight x.1 ≤ h.1 x := by
  have hk := Int.even_iff.mp hKe
  by_cases he : EvenVertex x.1
  · have hh := Int.even_iff.mp (h.2.2 x he)
    change h.1 x % 2 = 0 at hh
    unfold flatFaceHeight
    omega
  · have hne : (x.1.1 + x.1.2) % 2 ≠ 0 := fun h => he (Int.even_iff.mpr h)
    unfold flatFaceHeight
    omega

private theorem positive_on_walk_of_abs_level {E : Set Lattice} (h : PlanarHeight E)
    {a d : Lattice} (p : latticeGraph.Walk a d) (hp : ∀ x ∈ p.support, x ∈ E)
    {m : ℤ} (hm : 0 < m)
    (habs : ∀ x (hx : x ∈ p.support), m ≤ |h.1 ⟨x, hp x hx⟩|)
    (ha : 0 < h.1 ⟨a, hp a p.start_mem_support⟩) (x : Lattice) (hx : x ∈ p.support) :
    0 < h.1 ⟨x, hp x hx⟩ := by
  let q := p.induce E hp
  have hmem (y : E) : y ∈ q.support ↔ y.1 ∈ p.support := by
    rw [Walk.support_induce]
    simp
  have hstep {v w : E} (hvw : (planarGraph E).Adj v w) : |h.1 v - h.1 w| < 2 * m := by
    rw [h.2.1 hvw]
    omega
  have haq : m ≤ h.1 ⟨a, hp a p.start_mem_support⟩ := by
    have hh := habs a p.start_mem_support
    rwa [abs_of_pos ha] at hh
  have hchain : (⟨a, hp a p.start_mem_support⟩ :: q.support.tail).IsChain (planarGraph E).Adj := by
    rw [q.cons_tail_support]
    exact q.isChain_adj_support
  have hlevels : ∀ y ∈ ⟨a, hp a p.start_mem_support⟩ :: q.support.tail, m ≤ |h.1 y| := by
    rw [q.cons_tail_support]
    exact fun y hy => habs y.1 ((hmem y).mp hy)
  have hx' : (⟨x, hp x hx⟩ : E) ∈ ⟨a, hp a p.start_mem_support⟩ :: q.support.tail := by
    rw [q.cons_tail_support]
    exact (hmem _).mpr hx
  exact hm.trans_le ((positive_head_iff_of_isChain (r := (planarGraph E).Adj) (h := h.1)
    hm hstep (a := ⟨a, hp a p.start_mem_support⟩) (l := q.support.tail) hchain hlevels _ hx').mp haq)

private theorem shifted_inner_count_ge {D E : Set Lattice} [Fintype D] [Fintype E]
    {C : PlanarBoundaryData E} [Admissible C] (hDE : D ⊆ E) (B : Set D)
    (H : SignedHom C)
    (hsep : ∀ (u : D) (v : E), v.1 ∉ D → ColoringAdjacent u.1 v.1 → u ∈ B)
    (houter : ∀ u : D, Set.inclusion hDE u ∈ C.boundary → u ∈ B)
    (Z : NonnegativeExactBoundary D) [Admissible Z.data] (hZB : Z.B = B)
    (horder : ∀ x ∈ Z.B, Z.ξ x ≤ H.1.1 (Set.inclusion hDE x) + 2)
    (A T : Set D) (b : ℤ) :
    (planarSignedUniformMeasure Z.data).real
      (posCrossingEvent Set.univ A T (planarGraph D).Adj (fun (g : SignedHom Z.data) x => g.1.1 x)
        (b + 2)) ≤
      (Nat.card {g : BoundaryTraceHom hDE B H.1 //
        Crossing Set.univ A T (planarGraph D).Adj (fun x => b ≤ g.1.1 x)} : ℝ) /
        Nat.card (BoundaryTraceHom hDE B H.1) := by
  have h₂ : Even (2 : ℤ) := by decide
  have hnonneg (u : D) (hu : u ∈ B) : 0 ≤ H.1.1 (Set.inclusion hDE u) + 2 :=
    (Z.nonneg u (hZB.symm ▸ hu)).trans (horder u (hZB.symm ▸ hu))
  let Z' := shiftedBoundaryTrace hDE B H 2 hnonneg
  let _ : Admissible Z'.data := shiftedBoundaryTrace_admissible hDE B H hsep houter 2 h₂ hnonneg
  let F (g : PlanarHeight D) : Prop := Crossing Set.univ A T (planarGraph D).Adj (fun x => b + 2 ≤ g.1 x)
  have hc : (planarSignedUniformMeasure Z.data).real {g | F g.1} ≤
      (planarSignedUniformMeasure Z'.data).real {g | F g.1} := by
    rw [planarSignedUniformMeasure_real, planarSignedUniformMeasure_real]
    exact signedHom_cbc Z.data Z'.data (Z.data_mono hZB horder) (eventIndicator {g | F g})
      (monotone_eventIndicator (increasing_posCrossingEvent_planarHeight Set.univ A T _ (b + 2)))
  refine hc.trans_eq ?_
  rw [planarSignedUniformMeasure_real_eq_natCard_div]
  let e : BoundaryTraceHom hDE B H.1 ≃ SignedHom Z'.data := shiftedBoundaryTraceEquiv hDE B H 2 h₂ hnonneg
  have hz (g : BoundaryTraceHom hDE B H.1) : (fun x : D => b + 2 ≤ (e g).1.1 x) =
      fun x => b ≤ g.1.1 x := by
    funext x
    change (b + 2 ≤ g.1.1 x + 2) = (b ≤ g.1.1 x)
    exact propext (by omega)
  have eA : {g : BoundaryTraceHom hDE B H.1 //
      Crossing Set.univ A T (planarGraph D).Adj (fun x => b ≤ g.1.1 x)} ≃ {g : SignedHom Z'.data // F g.1} :=
    e.subtypeEquiv (fun g => by change _ ↔ Crossing Set.univ A T _ (fun x => b + 2 ≤ (e g).1.1 x); rw [hz])
  have hcard : Nat.card ({g : SignedHom Z'.data | F g.1} : Set (SignedHom Z'.data)) =
      Nat.card {g : BoundaryTraceHom hDE B H.1 //
        Crossing Set.univ A T (planarGraph D).Adj (fun x => b ≤ g.1.1 x)} :=
    (Nat.card_congr eA).symm
  rw [hcard, ← Nat.card_congr e]

private theorem absoluteTrace_joint_lower_of_order {E : Set Lattice} [Fintype E]
    (C : PlanarBoundaryData E) [Admissible C] (B : Set E)
    (ζ η : AbsoluteHom C) (hle : ∀ x ∈ B, ζ.1.1 x ≤ η.1.1 x)
    (A : Set (AbsoluteHom C)) (hA : IncreasingEvent A) {c : ℝ} :
    let μ := planarSignedUniformMeasure C
    let O (z : AbsoluteHom C) := absoluteOfSignedHom C ⁻¹' absoluteTraceEvent C B z
    let G := absoluteOfSignedHom C ⁻¹' A
    c * μ.real (O ζ) ≤ μ.real (O ζ ∩ G) →
    c * μ.real (O η) ≤ μ.real (O η ∩ G) := by
  intro μ O G hc
  have hpos (z : AbsoluteHom C) : 0 < μ.real (O z) := by
    obtain ⟨h, hh⟩ := absoluteOfSignedHom_surjective C z
    let _ : Nonempty (O z) := ⟨⟨h, fun u _ => by rw [hh]⟩⟩
    rw [planarSignedUniformMeasure_real_eq_natCard_div]
    exact div_pos (by exact_mod_cast (Nat.card_pos (α := O z)))
      (by exact_mod_cast (Nat.card_pos (α := SignedHom C)))
  exact (le_div_iff₀ (hpos η)).mp
    (((le_div_iff₀ (hpos ζ)).mpr hc).trans (absoluteTrace_probability_le_of_le C B ζ η hle A hA))

/-- On a realized absolute observation of the exterior of the quad,
the two fixed high paths have an absolute bridge with probability at
least one quarter of the strip deficit. -/
theorem stripBetween_bridge_on_absoluteTrace_ge {R S : Set ℤ} [R.OrdConnected] [S.OrdConnected]
    [Fintype (R ×ˢ S : Set Lattice)]
    (C : NonnegativeExactBoundary (R ×ˢ S)) [Admissible C.data] (hE : OddParityPropagating (R ×ˢ S))
    (hflat : ∀ x ∈ C.B, C.ξ x = flatFaceHeight x.1)
    {n : ℕ} (hn : 0 < n)
    (p q : ClippedStripCrossing n) (hbot : p.start.1 ≤ q.start.1) (htop : p.finish.1 ≤ q.finish.1)
    (hγ : (p.betweenCycle q hbot htop).IsCycle)
    {w K b : ℤ} (hw : 0 ≤ w) (hwidth : 68 * w ≤ (n : ℤ)) (hKn : K ≤ (n : ℤ))
    (hK : 7776 ≤ K) (hKe : Even K)
    (hlevel : (7775 * K + 7775) / 7776 ≤ K - 4 - b)
    (hp0 : p.start.1 ∈ Set.Icc 0 w) (hq0 : q.start.1 ∈ Set.Icc 0 w)
    (hp1 : p.finish.1 ∈ Set.Icc 0 w) (hq1 : q.finish.1 ∈ Set.Icc 0 w)
    {u v : ℤ} (huv : u ≤ v)
    (hP : ∀ x ∈ p.walk.support, x ∈ stripRectangle u v n)
    (hQ : ∀ x ∈ q.walk.support, x ∈ stripRectangle u v n)
    (hfar : ∀ x ∈ C.B, ∀ a, a ∈ p.walk.support ∨ a ∈ q.walk.support →
      K ≤ |x.1.1 - a.1| + |x.1.2 - a.2|) :
    let V := latticeCycleInterior (p.betweenCycle q hbot htop)
    let D := generatedFaceDomain V
    ∀ (hDE : D ⊆ R ×ˢ S),
      (∀ x : D, Set.inclusion hDE x ∈ C.B → x ∈ generatedFaceBoundary V) →
      ∀ (f : AbsoluteHom C.data),
        (∀ x : R ×ˢ S, x.1 ∈ p.walk.support ∨ x.1 ∈ q.walk.support → K - 1 ≤ f.1.1 x) →
        let O := absoluteOfSignedHom C.data ⁻¹'
          absoluteTraceEvent C.data (NonnegativeExactBoundary.fixedExteriorFaces hDE (generatedFaceBoundary V)) f
        let G := {g : SignedHom C.data | Crossing Set.univ {x : D | x.1 ∈ q.walk.support}
          {x : D | x.1 ∈ p.walk.support} (planarGraph D).Adj
          (fun x => b ≤ |g.1.1 (Set.inclusion hDE x)|)}
        let μ := planarSignedUniformMeasure C.data
        (1 / 31104 : ℝ) * μ.real O ≤ μ.real (O ∩ G) := by
  classical
  intro V D hDE houter f hf O G μ
  let A : Set Lattice := {x | x ∈ p.walk.support ∨ x ∈ q.walk.support}
  let B := generatedFaceBoundary V
  let Q := NonnegativeExactBoundary.fixedExteriorFaces hDE B
  have hface (x : Lattice) (hx : x ∈ A) : ∃ y : D, y.1 = x ∧ y ∈ B :=
    stripBetween_path_mem_boundary p.walk q.walk hbot htop (p.start_row.trans q.start_row.symm)
      (p.finish_row.trans q.finish_row.symm) hγ x hx
  have hAE : A ⊆ R ×ˢ S := by
    intro x hx
    obtain ⟨y, rfl, _⟩ := hface x hx
    exact hDE y.2
  have hAQ (x : R ×ˢ S) (hx : x.1 ∈ A) : x ∈ Q := by
    obtain ⟨y, hy, hyB⟩ := hface x.1 hx
    exact Or.inl ⟨y, hyB, Subtype.ext hy⟩
  have hAnn : A.Nonempty := ⟨p.start, Or.inl p.walk.start_mem_support⟩
  obtain ⟨z, hz, hzpar, hzc, hzpath, hcone, hform⟩ := exists_bridgeHeight hAnn (by omega) hKe
  let Z : PlanarHeight (R ×ˢ S) := ⟨fun x => z x.1,
    fun {_ _} h => (isHeight_iff_adjacent _).mp hz _ _ h,
    fun x hx => Int.even_iff.mpr ((show z x.1 % 2 = _ from hzpar x.1).trans (Int.even_iff.mp hx))⟩
  let Zs : SignedHom C.data := ⟨Z, (C.signedCondition_data_iff Z).mpr fun x hx =>
    (bridgeHeight_eq_flat_of_far (hform x.1) (hfar x hx)).trans (hflat x hx).symm⟩
  let ζ := absoluteOfSignedHom C.data Zs
  have hζ (x : R ×ˢ S) : ζ.1.1 x = z x.1 := abs_of_nonneg (hzc x.1).1
  have hζle (x : R ×ˢ S) : ζ.1.1 x ≤ f.1.1 x := by
    rw [hζ]
    refine (bridgeHeight_le_max_flat hAE f.1.2.1.1
      (fun a ha => topTwo_le_of_high ⟨f.1.1, f.1.2.1⟩ ⟨a, hAE ha⟩ hKe (hf _ ha)) x
      (hform x.1)).trans ?_
    rw [max_eq_right (flatFaceHeight_le_nonnegative hE f.1 x)]
  let Oζ := absoluteOfSignedHom C.data ⁻¹' absoluteTraceEvent C.data Q ζ
  let a : R ×ˢ S := ⟨p.start, hAE (Or.inl p.walk.start_mem_support)⟩
  let d : R ×ˢ S := ⟨q.start, hAE (Or.inr q.walk.start_mem_support)⟩
  let F : Set (SignedHom C.data) := Oζ ∩ {g | 0 < g.1.1 a ∧ 0 < g.1.1 d}
  have hsign : μ.real Oζ ≤ 4 * μ.real F := by
    apply signedMeasure_preimage_le_four_mul_positive_pair
    intro x hx
    have ha := hx a (hAQ a (Or.inl p.walk.start_mem_support))
    have hd := hx d (hAQ d (Or.inr q.walk.start_mem_support))
    rw [hζ, hzpath _ (Or.inl p.walk.start_mem_support)] at ha
    rw [hζ, hzpath _ (Or.inr q.walk.start_mem_support)] at hd
    have ha' := (flatFaceHeight_bounds p.start).2
    have hd' := (flatFaceHeight_bounds q.start).2
    exact ⟨by omega, by omega⟩
  let hD : D ⊆ stripRectangle u v n := generatedFaceDomain_stripBetweenCycle_subset p.walk q.walk
    hbot htop (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm) hP hQ
  let _ : Fintype D := (((Set.finite_Icc u v).prod (Set.finite_Icc (0 : ℤ) (n : ℤ))).subset hD).fintype
  let Y : NonnegativeExactBoundary D := ⟨B, Z.1 ∘ Set.inclusion hDE, fun x _ => (hzc x.1).1⟩
  let _ : Admissible Y.data := generatedFace_exactBoundary_admissible (planarHeightRestrict hDE Z)
    (fun x _ => (hzc x.1).1)
  have hY := stripBetween_bridge_probability_ge hn p q hbot htop hγ hw hwidth hKn hK hKe
    hlevel hp0 hq0 hp1 hq1 huv hP hQ (fun x => (hzc x).2) hzpath hcone Y rfl (fun _ _ => rfl)
  let L : Set D := {x | x.1 ∈ q.walk.support}
  let T : Set D := {x | x.1 ∈ p.walk.support}
  let P (height : D → ℤ) := Crossing Set.univ L T (planarGraph D).Adj (fun x => b ≤ height x)
  have hsep (x : D) (y : R ×ˢ S) (hy : y.1 ∉ D) (hxy : ColoringAdjacent x.1 y.1) : x ∈ B :=
    mem_generatedFaceBoundary_of_adjacent_outside x hy hxy
  have hout (x : D) (hx : Set.inclusion hDE x ∈ C.data.boundary) : x ∈ B :=
    houter x (C.data_boundary ▸ hx)
  have hagree (g j : SignedHom C.data) (he : ∀ x : R ×ˢ S, x.1 ∉ D → g.1.1 x = j.1.1 x)
      (hb : ∀ x ∈ B, g.1.1 (Set.inclusion hDE x) = j.1.1 (Set.inclusion hDE x)) :
      g ∈ F ↔ j ∈ F := by
    have heq (x : R ×ˢ S) (hx : x ∈ Q) : g.1.1 x = j.1.1 x := by
      rcases hx with ⟨y, hy, rfl⟩ | hx
      · exact hb y hy
      · exact he x hx
    have hva := heq a (hAQ a (Or.inl p.walk.start_mem_support))
    have hvd := heq d (hAQ d (Or.inr q.walk.start_mem_support))
    change ((∀ x ∈ Q, |g.1.1 x| = ζ.1.1 x) ∧ 0 < g.1.1 a ∧ 0 < g.1.1 d) ↔
      ((∀ x ∈ Q, |j.1.1 x| = ζ.1.1 x) ∧ 0 < j.1.1 a ∧ 0 < j.1.1 d)
    exact and_congr (forall₂_congr (fun x hx => by rw [heq x hx])) (by rw [hva, hvd])
  have hinner (H : SignedHom C.data) (hH : H ∈ F) :
      (1 / 7776 : ℝ) ≤ (Nat.card {g : BoundaryTraceHom hDE B H.1 // P g.1.1} : ℝ) /
        Nat.card (BoundaryTraceHom hDE B H.1) := by
    have hobs (x : R ×ˢ S) (hx : x ∈ Q) : |H.1.1 x| = z x.1 := (hH.1 x hx).trans (hζ x)
    have hh (x : R ×ˢ S) (hx : x.1 ∈ A) : K - 1 ≤ |H.1.1 x| := by
      rw [hobs x (hAQ x hx), hzpath _ hx]
      have hf' := (flatFaceHeight_bounds x.1).2
      omega
    have hforced (x : Lattice) (hx : x ∈ A) : K - flatFaceHeight x ≤ H.1.1 ⟨x, hAE hx⟩ := by
      have hplus : 0 < H.1.1 (⟨x, hAE hx⟩ : R ×ˢ S) := by
        rcases hx with hx | hx
        · exact positive_on_walk_of_abs_level H.1 p.walk (fun _ hy => hAE (Or.inl hy))
            (by omega) (fun y hy => hh ⟨y, hAE (Or.inl hy)⟩ (Or.inl hy)) hH.2.1 x hx
        · exact positive_on_walk_of_abs_level H.1 q.walk (fun _ hy => hAE (Or.inr hy))
            (by omega) (fun y hy => hh ⟨y, hAE (Or.inr hy)⟩ (Or.inr hy)) hH.2.2 x hx
      exact topTwo_le_of_high H.1 ⟨x, hAE hx⟩ hKe
        (by simpa only [abs_of_pos hplus] using hh ⟨x, hAE hx⟩ hx)
    have horder (x : D) (hx : x ∈ B) : Y.ξ x ≤ H.1.1 (Set.inclusion hDE x) + 2 := by
      have hle := bridgeHeight_sub_two_le_of_abs_eq hAE H.1.2.1 hforced (Set.inclusion hDE x)
        (hform x.1) (hobs (Set.inclusion hDE x) (Or.inl ⟨x, hx, rfl⟩))
      change z x.1 - 2 ≤ H.1.1 (Set.inclusion hDE x) at hle
      change z x.1 ≤ _
      omega
    exact hY.trans (shifted_inner_count_ge hDE B H hsep hout Y rfl horder L T b)
  have hsignBridge := real_mul_le_joint_of_boundaryTrace_lower hDE B hsep hout F hagree P hinner
  let Gabs : Set (AbsoluteHom C.data) := {x | Crossing Set.univ L T (planarGraph D).Adj
    (fun y => b ≤ x.1.1 (Set.inclusion hDE y))}
  have hGabs : IncreasingEvent Gabs := by
    rintro x y hxy ⟨γ, hne, hl, ht, hp, hchain⟩
    exact ⟨γ, hne, hl, ht, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans (hxy _)⟩, hchain⟩
  have hjoint : μ.real ({g | P (g.1.1 ∘ Set.inclusion hDE)} ∩ F) ≤ μ.real (Oζ ∩ G) := by
    refine measureReal_mono ?_
    rintro H ⟨⟨γ, hne, hl, ht, hp, hchain⟩, hf⟩
    exact ⟨hf.1, γ, hne, hl, ht, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans (le_abs_self _)⟩, hchain⟩
  have hzjoint : (1 / 31104 : ℝ) * μ.real Oζ ≤ μ.real (Oζ ∩ G) := by
    have hh := mul_le_mul_of_nonneg_left hsign (by norm_num : (0 : ℝ) ≤ 1 / 31104)
    have hcalc : (1 / 31104 : ℝ) * (4 * μ.real F) = (1 / 7776 : ℝ) * μ.real F := by ring
    rw [hcalc] at hh
    exact hh.trans (hsignBridge.trans hjoint)
  exact absoluteTrace_joint_lower_of_order C.data Q ζ f (fun x _ => hζle x) Gabs hGabs hzjoint

end SquareIce.RaySpinka.DCKMOBoundaryPushing
