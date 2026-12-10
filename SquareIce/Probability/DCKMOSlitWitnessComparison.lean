import SquareIce.Probability.DCKMOSlitSquare
import SquareIce.Probability.DCKMOSlitReflection

/-!
# Strip paths in the conditional slit estimate

The four witnessed crossings give the enclosure for the bounded
excursion and force a hit of the comparison column in each of the
other two cases. A high crossing starting between the two low
paths can be tested in the generated region between them.
(DCKMO Lemma 3.5, DOI 10.4171/JEMS/1436.)
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight SquareIce.RaySpinka.HeightRSW
open SquareIce.RaySpinkaPlanarFKG SquareIce.DCKMOQuadParity
open SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

private theorem ClippedStripCrossing.support_between {n : ℕ}
    (p : ClippedStripCrossing n) (x : Lattice) (hx : x ∈ p.walk.support) :
    p.start.2 ≤ x.2 ∧ x.2 ≤ p.finish.2 := by
  simpa only [p.start_row, p.finish_row] using p.rows x hx

private theorem ClippedStripCrossing.start_below_finish {n : ℕ} (hn : 0 < n)
    (p : ClippedStripCrossing n) : p.start.2 < p.finish.2 := by
  rw [p.start_row, p.finish_row]
  exact_mod_cast hn

private theorem ClippedStripCrossing.unique_bottom {n : ℕ}
    (p : ClippedStripCrossing n) (x : Lattice) (hx : x ∈ p.walk.support)
    (hy : x.2 = p.start.2) : x = p.start :=
  p.bottom x hx (hy.trans p.start_row)

private theorem ClippedStripCrossing.low_high_disjoint {n : ℕ} (p : ClippedStripCrossing n)
    {q : ClippedStripCrossing n}
    {h : Lattice → ℤ} {lo hi : ℤ} (hlt : lo < hi)
    (hp : p.heightsIn h (Set.Iic lo)) (hq : q.heightsIn h (Set.Ici hi)) :
    p.walk.support.Disjoint q.walk.support :=
  ClippedStripCrossing.support_disjoint_of_heightsIn hp hq
    (Set.disjoint_left.mpr fun _ hle hge => (not_le_of_gt hlt) (hge.trans hle))

/-- An ambient high path avoiding both low paths and starting between
them gives a crossing in the exact induced graph of the slit domain. -/
theorem ClippedStripCrossing.crossing_between_of_avoiding {n : ℕ} {L R : ClippedStripCrossing n}
    (hn : 0 < n) (h₀ : L.start.1 ≤ R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    {u v : Lattice} (p : latticeGraph.Walk u v) (hu : u.2 = 0) (hv : v.2 = n)
    (horder : L.start.1 < u.1 ∧ u.1 ≤ R.start.1)
    (hrows : ∀ x ∈ p.support, 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ))
    (hL : ∀ x ∈ p.support, x ∉ L.walk.support) (hR : ∀ x ∈ p.support, x ∉ R.walk.support)
    (I J : Set ℤ) (hI : u.1 ∈ I) (hJ : v.1 ∈ J)
    (P : Lattice → Prop) (hP : ∀ x ∈ p.support, P x) :
    let D := generatedFaceDomain (latticeCycleInterior (L.betweenCycle R h₀ h₁))
    Crossing Set.univ {x : D | x.1.2 = 0 ∧ x.1.1 ∈ I}
      {x | x.1.2 = n ∧ x.1.1 ∈ J} (planarGraph D).Adj (fun x => P x.1) := by
  intro D
  have hD (x : Lattice) (hx : x ∈ p.support) : x ∈ D :=
    mem_generatedFaceDomain_stripBetweenCycle_of_avoiding L.walk R.walk h₀ h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm)
      (L.start_below_finish hn) L.isPath R.isPath (fun x hx => (L.support_between x hx).1)
      (fun x hx => (R.support_between x hx).1) L.unique_bottom R.unique_bottom
      p (hu.trans L.start_row.symm) horder
      (fun x hx => by simpa only [L.start_row, L.finish_row] using hrows x hx) hL hR hx
  let q := p.induce D hD
  let e : planarGraph D →g latticeGraph := (Embedding.induce D).toHom
  have hmap : q.support.map Subtype.val = p.support :=
    (Walk.support_map e q).symm.trans
      (congrArg (fun w : latticeGraph.Walk u v => w.support) (Walk.map_induce (s := D) p hD))
  refine ⟨q.support, q.support_ne_nil, ?_, ?_,
    fun x hx => ⟨Set.mem_univ _, hP x.1 (hmap ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)⟩,
    q.isChain_adj_support⟩
  · simpa only [Walk.head_support, Set.mem_ofPred_eq] using And.intro hu hI
  · simpa only [Walk.getLast_support, Set.mem_ofPred_eq] using And.intro hv hJ

/-- If a crossing starts between the low paths and avoids both of
them, then the two low paths are disjoint. -/
theorem ClippedStripCrossing.disjoint_of_crossing_between {n : ℕ}
    (L R : ClippedStripCrossing n) (hn : 0 < n) {a b : Lattice}
    (w : latticeGraph.Walk a b) (ha : a.2 = 0) (hb : b.2 = n)
    (horder : L.start.1 < a.1 ∧ a.1 < R.start.1)
    (hrows : ∀ x ∈ w.support, 0 ≤ x.2 ∧ x.2 ≤ (n : ℤ))
    (hL : ∀ x ∈ w.support, x ∉ L.walk.support)
    (hR : ∀ x ∈ w.support, x ∉ R.walk.support) :
    L.walk.support.Disjoint R.walk.support := by
  classical
  rw [List.disjoint_left]
  intro x hxL hxR
  let l := L.walk.takeUntil x hxL
  let r := (R.walk.takeUntil x hxR).reverse
  let p := l.append r
  have hpaths (y : Lattice) (hy : y ∈ p.support) : y ∈ L.walk.support ∨ y ∈ R.walk.support := by
    rcases (Walk.mem_support_append_iff l r).mp hy with hy | hy
    · exact .inl (L.walk.support_takeUntil_subset_support hxL hy)
    · change y ∈ (R.walk.takeUntil x hxR).reverse.support at hy
      rw [Walk.support_reverse, List.mem_reverse] at hy
      exact .inr (R.walk.support_takeUntil_subset_support hxR hy)
  obtain ⟨y, hyW, hyP⟩ := stripCrossing_intersects_bottomWalk_of_rows w
    (by omega) (fun y hy => ha.symm ▸ (hrows y hy).1) p
    (L.start_row.trans ha.symm) (R.start_row.trans ha.symm) horder (fun y hy => by
      have h := (hpaths y hy).elim (L.rows y) (R.rows y)
      exact ⟨ha.symm ▸ h.1, hb.symm ▸ h.2⟩)
  exact (hpaths y hyP).elim (hL y hyW) (hR y hyW)

namespace SlitCrossingFamilies

variable {n : ℕ} {L R : ClippedStripCrossing n}

/-- A right excursion of the outer left witness forces the left low
path to reach the comparison column. -/
theorem left_path_hits_right_column (A : SlitCrossingFamilies L R)
    (hn : 0 < n) {h : Lattice → ℤ} {lo hi m : ℤ} (hlt : lo < hi)
    (hL : L.heightsIn h (Set.Iic lo)) (hw : A.occurs lo hi h) (hm : L.start.1 ≤ m)
    (hreach : ∀ a ∈ A.outerLeft, ∃ x ∈ a.walk.support, m ≤ x.1) :
    ∃ x ∈ L.walk.support, x.1 = m := by
  obtain ⟨⟨a, ha, haLow⟩, ⟨u, hu, huHigh⟩, _⟩ := hw
  have hLu := L.low_high_disjoint hlt hL huHigh
  have hau := a.low_high_disjoint hlt haLow huHigh
  refine innerStripCrossing_hits_line_of_outer_excursion L.walk L.isPath (L.start_below_finish hn)
    (fun x hx => (L.support_between x hx).1) L.unique_bottom
    u.walk u.isPath (u.start_row.trans L.start_row.symm) (u.finish_row.trans L.finish_row.symm)
    (fun x hx => by simpa only [L.start_row, L.finish_row] using u.rows x hx)
    u.unique_bottom
    (fun x hx hLx => List.disjoint_left.mp hLu hLx hx) (A.highLeft_le_start u hu)
    a.walk (a.start_row.trans L.start_row.symm) (A.outerLeft_le_highLeft a ha u hu)
    (fun x hx => by simpa only [L.start_row, L.finish_row] using a.rows x hx)
    (fun x hx => List.disjoint_left.mp hau hx) hm (hreach a ha)

/-- A left excursion of the outer right witness forces the right low
path to reach the comparison column. -/
theorem right_path_hits_left_column (A : SlitCrossingFamilies L R)
    (hn : 0 < n) {h : Lattice → ℤ} {lo hi m : ℤ} (hlt : lo < hi)
    (hR : R.heightsIn h (Set.Iic lo)) (hw : A.occurs lo hi h) (hm : m ≤ R.start.1)
    (hreach : ∀ b ∈ A.outerRight, ∃ x ∈ b.walk.support, x.1 ≤ m) :
    ∃ x ∈ R.walk.support, x.1 = m := by
  classical
  obtain ⟨_, _, ⟨v, hv, hvHigh⟩, ⟨b, hb, hbLow⟩⟩ := hw
  obtain ⟨x, hx, hxm⟩ := hreach b hb
  have hbv := b.low_high_disjoint hlt hbLow hvHigh
  have hRv := R.low_high_disjoint hlt hR hvHigh
  have h₁ := v.start_lt_of_le_of_support_disjoint (A.highRight_le_outerRight v hv b hb) hbv.symm
  have h₂ := R.start_lt_of_le_of_support_disjoint (A.start_le_highRight v hv) hRv
  obtain ⟨y, hy, hyx⟩ := exists_vertex_to_left_of_disjoint_stripCrossing v.walk v.isPath
    (v.start_below_finish hn) (fun z hz => (v.support_between z hz).1) v.unique_bottom
    b.walk (b.start_row.trans v.start_row.symm) h₁
    (fun z hz => by simpa only [v.start_row, v.finish_row] using b.rows z hz)
    (fun z hz => List.disjoint_left.mp hbv hz) x hx
  obtain ⟨z, hz, hzy⟩ := exists_vertex_to_left_of_disjoint_stripCrossing R.walk R.isPath
    (R.start_below_finish hn) (fun w hw => (R.support_between w hw).1) R.unique_bottom
    v.walk (v.start_row.trans R.start_row.symm) h₂
    (fun w hw => by simpa only [R.start_row, R.finish_row] using v.rows w hw)
    (fun w hw hr => List.disjoint_left.mp hRv hr hw) y hy
  obtain ⟨w, hw, hwm⟩ := exists_vertex_on_vertical_line (R.walk.takeUntil z hz).reverse m
    (hzy.le.trans (hyx.le.trans hxm)) hm
  rw [Walk.support_reverse, List.mem_reverse] at hw
  exact ⟨w, R.walk.support_takeUntil_subset_support hz hw, hwm⟩

/-- The two low paths stay strictly between the two outer comparison
columns when both outer low witnesses stay between them. -/
theorem paths_stay_between_columns (A : SlitCrossingFamilies L R) (hn : 0 < n)
    {h : Lattice → ℤ} {lo hi l r : ℤ} (hlt : lo < hi) (h₀ : L.start.1 ≤ R.start.1)
    (hL : L.heightsIn h (Set.Iic lo)) (hR : R.heightsIn h (Set.Iic lo)) (hw : A.occurs lo hi h)
    (hleft : ∀ a ∈ A.outerLeft, ∀ x ∈ a.walk.support, l < x.1)
    (hright : ∀ b ∈ A.outerRight, ∀ x ∈ b.walk.support, x.1 < r) :
    (∀ x ∈ L.walk.support, l < x.1 ∧ x.1 < r) ∧
      (∀ x ∈ R.walk.support, l < x.1 ∧ x.1 < r) := by
  obtain ⟨⟨a, ha, haLow⟩, ⟨u, hu, huHigh⟩, ⟨v, hv, hvHigh⟩, ⟨b, hb, hbLow⟩⟩ := hw
  have hau := a.low_high_disjoint hlt haLow huHigh
  have hbv := b.low_high_disjoint hlt hbLow hvHigh
  have hLu := L.low_high_disjoint hlt hL huHigh
  have hRu := R.low_high_disjoint hlt hR huHigh
  have hLv := L.low_high_disjoint hlt hL hvHigh
  have hRv := R.low_high_disjoint hlt hR hvHigh
  have huL := ClippedStripCrossing.start_lt_of_le_of_support_disjoint (A.highLeft_le_start u hu) hLu.symm
  have hRv' := ClippedStripCrossing.start_lt_of_le_of_support_disjoint (A.start_le_highRight v hv) hRv
  have haL := ClippedStripCrossing.disjoint_of_separated hn (A.outerLeft_le_highLeft a ha u hu) huL hau hLu
  have haR := ClippedStripCrossing.disjoint_of_separated hn (A.outerLeft_le_highLeft a ha u hu)
    (huL.trans_le h₀) hau hRu
  have hLb := ClippedStripCrossing.disjoint_of_separated hn (h₀.trans (A.start_le_highRight v hv))
    (ClippedStripCrossing.start_lt_of_le_of_support_disjoint (A.highRight_le_outerRight v hv b hb) hbv.symm) hLv hbv
  have hRb := ClippedStripCrossing.disjoint_of_separated hn (A.start_le_highRight v hv)
    (ClippedStripCrossing.start_lt_of_le_of_support_disjoint (A.highRight_le_outerRight v hv b hb) hbv.symm) hRv hbv
  have hbounds (w : ClippedStripCrossing n) (ha' : a.start.1 < w.start.1) (hb' : w.start.1 ≤ b.start.1)
      (haw : a.walk.support.Disjoint w.walk.support) (hwb : w.walk.support.Disjoint b.walk.support) :
      ∀ x ∈ w.walk.support, l < x.1 ∧ x.1 < r := by
    intro x hx
    have hbox := stripWalk_support_between_outerCrossings a.walk b.walk w.walk a.isPath b.isPath
      (a.start_below_finish hn) (a.start_row.trans b.start_row.symm)
      (a.finish_row.trans b.finish_row.symm)
      (l := l + 1) (r := r - 1)
      (fun y hy => ⟨by have := hleft a ha y hy; omega, (a.support_between y hy).1⟩)
      (fun y hy => ⟨by have := hright b hb y hy; omega, (b.support_between y hy).1⟩)
      a.unique_bottom b.unique_bottom (w.start_row.trans a.start_row.symm) ⟨ha', hb'⟩
      (fun y hy => by simpa only [Set.mem_Icc, a.start_row, a.finish_row] using w.rows y hy)
      (fun _ hy ha => List.disjoint_left.mp haw ha hy) (fun _ hy => List.disjoint_left.mp hwb hy) x hx
    exact ⟨by have := hbox.1.1; omega, by have := hbox.1.2; omega⟩
  have hal := (A.outerLeft_le_highLeft a ha u hu).trans_lt huL
  have hrb := (A.start_le_highRight v hv).trans (A.highRight_le_outerRight v hv b hb)
  exact ⟨hbounds L hal (h₀.trans hrb) haL hLb, hbounds R (hal.trans_le h₀) hrb haR hRb⟩

/-- The geometry of the witnesses in the three comparisons. The
bounded case supplies the two sides of a square. In an excursion
case one of the outer paths reaches the specified comparison line. -/
def HasExcursionBounds (A : SlitCrossingFamilies L R) : Prop :=
  (∃ l : ℤ, (∀ a ∈ A.outerLeft, ∀ x ∈ a.walk.support, l < x.1) ∧
    (∀ b ∈ A.outerRight, ∀ x ∈ b.walk.support, x.1 < l + n)) ∨
  (∃ m : ℤ, R.start.1 < m ∧ ∀ a ∈ A.outerLeft, ∃ x ∈ a.walk.support, m ≤ x.1) ∨
  (∃ m : ℤ, m < L.start.1 ∧ ∀ b ∈ A.outerRight, ∃ x ∈ b.walk.support, x.1 ≤ m)

/-- The probability of a high crossing on a realised trace in any
of the three excursion geometries of DCKMO (3.8). -/
theorem trace_high_probability_le_half (A : SlitCrossingFamilies L R)
    (hn : 1 < n) (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hLR : L.walk.support.Disjoint R.walk.support)
    {h : Lattice → ℤ} {k : ℤ} (hk : 44 ≤ k)
    (hL : L.heightsIn h (Set.Iic (k / 4))) (hR : R.heightsIn h (Set.Iic (k / 4)))
    (hw : A.occurs (k / 4) ((3 * k + 3) / 4) h)
    {V : Set Lattice} (hV : V = latticeCycleInterior (L.betweenCycle R h₀.le h₁))
    [Fintype (generatedFaceDomain V)] (g : PlanarHeight (generatedFaceDomain V))
    (hg : ∀ x : generatedFaceDomain V, g.1 x = h x.1)
    (hcap : ∀ x ∈ generatedFaceBoundary V, g.1 x ≤ k)
    [Finite (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    [Nonempty (ExactBoundaryHeight (generatedFaceGraph V) (fun x => x.1.1 + x.1.2)
      (generatedFaceBoundary V) g.1)]
    (I J : Set ℤ) (hI : ∀ i ∈ I, L.start.1 < i ∧ i < R.start.1)
    (hgeometry : A.HasExcursionBounds) :
    finiteUniformMass (fun f : ExactBoundaryHeight (generatedFaceGraph V)
        (fun x => x.1.1 + x.1.2) (generatedFaceBoundary V) g.1 =>
      Crossing Set.univ {x : generatedFaceDomain V | x.1.2 = 0 ∧ x.1.1 ∈ I}
        {x : generatedFaceDomain V | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ J} (planarGraph (generatedFaceDomain V)).Adj
        (fun x => (3 * k + 3) / 4 ≤ f.1 x)) ≤ 1 / 2 := by
  have hlo (x : generatedFaceDomain V) (hx : x.1 ∈ L.walk.support ∨ x.1 ∈ R.walk.support) :
      g.1 x ≤ k / 4 := (hg x).trans_le (hx.elim (hL x.1) (hR x.1))
  have hlt : k / 4 < (3 * k + 3) / 4 := by omega
  let S : Set (generatedFaceDomain V) := Set.univ
  let A₀ : Set (generatedFaceDomain V) := {x | x.1.2 = 0 ∧ x.1.1 ∈ I}
  let B₀ : Set (generatedFaceDomain V) := {x | x.1.2 = (n : ℤ) ∧ x.1.1 ∈ J}
  have hB (x : generatedFaceDomain V) (hx : x ∈ B₀) : x.1.2 = n := hx.1
  rcases hgeometry with ⟨l, hleft, hright⟩ | ⟨m, hm, hreach⟩ | ⟨m, hm, hreach⟩
  · obtain ⟨hLc, hRc⟩ := A.paths_stay_between_columns (by omega) hlt h₀.le hL hR hw hleft hright
    exact slit_bounded_excursion_probability_le_half hn (L := L) (R := R) (V := V)
      h₀ h₁ hLR l hLc hRc hV g hk hlo hcap S A₀ B₀ (fun _ hu => hu.1) hB
  · have hhit := A.left_path_hits_right_column (by omega) hlt hL hw (h₀.le.trans hm.le) hreach
    exact slit_right_excursion_probability_le_half (by omega) (L := L) (R := R) (V := V)
      h₀ h₁ hLR hm hhit hV g hk hlo hcap S A₀ B₀
      (fun x hx => ⟨hx.1, (hI x.1.1 hx.2).1, (hI x.1.1 hx.2).2.trans hm⟩) hB
  · have hhit := A.right_path_hits_left_column (by omega) hlt hR hw (hm.le.trans h₀.le) hreach
    exact slit_left_excursion_probability_le_half (by omega) (L := L) (R := R) (V := V)
      h₀ h₁ hLR hm hhit hV g hk hlo hcap S A₀ B₀
      (fun x hx => ⟨hx.1, hm.trans (hI x.1.1 hx.2).1, (hI x.1.1 hx.2).2⟩) hB

end SlitCrossingFamilies
end SquareIce.RaySpinka.DCKMOBoundaryPushing
