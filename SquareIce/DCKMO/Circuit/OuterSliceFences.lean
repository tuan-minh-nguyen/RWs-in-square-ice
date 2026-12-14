import SquareIce.DCKMO.Circuit.SliceObservation
import SquareIce.DCKMO.Geometry.RectangleIntersections
import SquareIce.DCKMO.Geometry.QuadCrossings

/-!
# Observation between the outer rows of a cylinder triple

Using the two outer slices of a connected domain, we block connections
from the observed rows to its middle slice. This supplies the separation
used in DCKMO, Lemma 4.5 (doi:10.4171/JEMS/1436).
-/

set_option autoImplicit false
set_option warningAsError true

open Set Finset SquareIce InfiniteVolume SimpleGraph
open SquareIce.Environment.Torus.SixVertexRowTrace
open SquareIce.RaySpinka.HeightRSW SquareIce.RaySpinka.AbsoluteCrossingSelection
open SquareIce.RaySpinkaGeneralHeight
open scoped Classical

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

noncomputable section

open SquareIce.DCKMOQuadParity

variable {N m : ℕ}

private abbrev Face (N m : ℕ) := Fin (N + 1) × Fin (m + 1)

/-- A fence below the cap keeps a face unobserved even when the
observation includes neighbours of the reached high faces. -/
theorem mem_superlevelInterior_of_no_reach_at_lower_cap {D : Finset (Face N m)}
    {starts : Set D} {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hf : IsCylinderHeight f) {x : D} (hx : x ∉ starts)
    (hno : ¬ SublevelReach (cylinderFaceGraph D) starts (fun v => -f v.1.1 v.1.2) (-cap) x) :
    x.1 ∈ cylinderSuperlevelInterior D starts cap f := by
  refine Finset.mem_filter.mpr ⟨x.2, ?_⟩
  rintro ⟨v, hv, hvobs⟩
  have hEq : v = x := Subtype.ext hv
  subst v
  have lower {y : D}
      (hy : SublevelReach (cylinderFaceGraph D) starts (fun u => -f u.1.1 u.1.2) (-cap - 1) y) :
      SublevelReach (cylinderFaceGraph D) starts (fun u => -f u.1.1 u.1.2) (-cap) y := by
    induction hy with
    | start hz hval => exact .start hz (by omega)
    | step _ hadj hval ih => exact .step ih hadj (by omega)
  rcases hvobs with (hstart | hreach) | ⟨y, hy, hyx⟩
  · exact hx hstart
  · exact hno (lower hreach)
  · have hstep := cylinderHeight_adjacent_unit hf hyx.2
    have hbound := le_abs_self (f y.1.1 y.1.2 - f x.1.1 x.1.2)
    have hyhigh := hy.height_le
    exact hno (.step (lower hy) hyx (by omega))

private theorem row_step_le {D : Finset (Face N m)} {u v : D} (h : (cylinderFaceGraph D).Adj u v) :
    (v.1.2.val : ℤ) ≤ (u.1.2.val : ℤ) + 1 := by
  rcases h.2 with hh | ⟨_, hh | hh⟩
  · rw [hh.1]
    omega
  · omega
  · omega

/-- There is a high crossing of the slice inside the specified component
of the original unrevealed cylinder. -/
def cylinderSliceCrossing {D : Finset (Face N m)} (c : (cylinderFaceGraph D).ConnectedComponent)
    (lo hi : ℕ) (cap : ℤ) (f : Fin (N + 1) → Fin (m + 1) → ℤ) : Prop :=
  Crossing {x : D | (cylinderFaceGraph D).connectedComponentMk x = c ∧ lo ≤ x.1.2.val ∧ x.1.2.val ≤ hi}
    {x | x.1.2.val = lo} {x | x.1.2.val = hi} (cylinderFaceGraph D).Adj (fun x => cap ≤ f x.1.1 x.1.2)

theorem cylinderSliceCrossing_mono {D : Finset (Face N m)} (c : (cylinderFaceGraph D).ConnectedComponent)
    (lo hi : ℕ) (cap : ℤ) : Monotone (cylinderSliceCrossing c lo hi cap) := by
  rintro f g hfg ⟨p, hne, ha, hb, hp, hchain⟩
  exact ⟨p, hne, ha, hb, fun x hx => ⟨(hp x hx).1, (hp x hx).2.trans (hfg x.1.1 x.1.2)⟩, hchain⟩

private theorem cylinderSliceCrossing_of_walk {D : Finset (Face N m)}
    {c : (cylinderFaceGraph D).ConnectedComponent} {a b : D} (p : (cylinderFaceGraph D).Walk a b)
    {lo hi : ℕ} (hlo : a.1.2.val ≤ lo) (hhi : hi ≤ b.1.2.val) (hlh : lo ≤ hi)
    {cap : ℤ} {f : Fin (N + 1) → Fin (m + 1) → ℤ}
    (hp : ∀ z ∈ p.support, (cylinderFaceGraph D).connectedComponentMk z = c ∧ cap ≤ f z.1.1 z.1.2) :
    cylinderSliceCrossing c lo hi cap f := by
  let row (x : D) : ℤ := x.1.2.val
  obtain ⟨u, v, q, hu, hv, hq⟩ :=
    exists_walk_between_levels p row (fun _ _ h => row_step_le h)
      (show (lo : ℤ) ≤ hi by exact_mod_cast hlh)
      (show (a.1.2.val : ℤ) ≤ lo by exact_mod_cast hlo)
      (show (hi : ℤ) ≤ (b.1.2.val : ℤ) by exact_mod_cast hhi)
  refine ⟨q.support, q.support_ne_nil, ?_, ?_, ?_, q.isChain_adj_support⟩
  · rw [Walk.head_support]
    change u.1.2.val = lo
    dsimp only [row] at hu
    exact_mod_cast hu
  · rw [Walk.getLast_support]
    change v.1.2.val = hi
    dsimp only [row] at hv
    exact_mod_cast hv
  · intro z hz
    obtain ⟨hm, hzlo, hzhi⟩ := hq z hz
    obtain ⟨hc, hcap⟩ := hp z hm
    dsimp only [row] at hzlo hzhi
    exact ⟨⟨hc, by exact_mod_cast hzlo, by exact_mod_cast hzhi⟩, hcap⟩

private theorem exists_walk_stopped_at_outerRows {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (row : V → ℤ) (hs : ∀ u v, G.Adj u v → row v ≤ row u + 1)
    {lo hi : ℤ} (hxl : lo < row x) (hxh : row x < hi)
    (hy : row y ≤ lo ∨ hi ≤ row y) :
    ∃ z : V, ∃ q : G.Walk x z, (row z = lo ∨ row z = hi) ∧
      ∀ v ∈ q.support, v ∈ p.support ∧ row v ∈ Set.Icc lo hi := by
  have hit {b : V} (w : G.Walk x b) (hb : row b ≤ lo ∨ hi ≤ row b) :
      ∃ z ∈ w.support, row z = lo ∨ row z = hi := by
    rcases hb with hb | hb
    · obtain ⟨_, z, q, _, hz, hq⟩ := exists_walk_between_levels w (fun v => -row v)
        (fun u v huv => by have := hs v u huv.symm; omega) (le_rfl (a := -lo))
        (by omega) (by omega)
      exact ⟨z, (hq z q.end_mem_support).1, Or.inl (by omega)⟩
    · obtain ⟨_, z, q, _, hz, hq⟩ := exists_walk_between_levels w row hs
        (le_rfl (a := hi)) hxh.le hb
      exact ⟨z, (hq z q.end_mem_support).1, Or.inr hz⟩
  let P (n : ℕ) := ∃ z : V, ∃ q : G.Walk x z, (row z = lo ∨ row z = hi) ∧
    q.length = n ∧ q.support ⊆ p.support
  obtain ⟨z, hz, hrow⟩ := hit p hy
  have hex : ∃ n, P n := ⟨_, z, p.takeUntil z hz, hrow, rfl, p.support_takeUntil_subset_support hz⟩
  obtain ⟨v, q, hv, hlen, hsup⟩ := Nat.find_spec hex
  refine ⟨v, q, hv, fun u hu => ⟨hsup hu, ?_⟩⟩
  by_contra hout
  change ¬ (lo ≤ row u ∧ row u ≤ hi) at hout
  have hout' : row u ≤ lo ∨ hi ≤ row u := by omega
  have hne : u ≠ v := by
    intro h
    subst u
    apply hout
    rcases hv with hv | hv
    · exact ⟨hv.ge, hv.le.trans (hxl.le.trans hxh.le)⟩
    · exact ⟨(hxl.le.trans hxh.le).trans hv.ge, hv.le⟩
  let r := q.takeUntil u hu
  obtain ⟨w, hw, hwrow⟩ := hit r hout'
  let r' := r.takeUntil w hw
  have hP : P r'.length := ⟨w, r', hwrow, rfl,
    fun _ hs' => hsup (q.support_takeUntil_subset_support hu (r.support_takeUntil_subset_support hw hs'))⟩
  have hlt := (r.length_takeUntil_le_length hw).trans_lt (Walk.length_takeUntil_lt_length hu hne)
  exact (Nat.find_min' hex hP).not_gt (hlen ▸ hlt)

/-- When the two outer slices of a connected domain in a triple have
no high crossing, no path from an outer row can reach the middle of
that domain above the cap. We only forbid crossings in the selected
domain of the triple. -/
theorem middleRow_mem_superlevelInterior_of_no_outerCrossings
    {D : Finset (Face N m)} {R j : ℕ} (hR : 0 < R) {cap : ℤ}
    {f : Fin (N + 1) → Fin (m + 1) → ℤ} (hf : IsCylinderHeight f)
    {x : D} (hl : j * (3 * R) + R ≤ x.1.2.val) (hr : x.1.2.val ≤ j * (3 * R) + 2 * R) :
    let L := j * (3 * R)
    let H := (j + 1) * (3 * R)
    let E := D.filter fun v => L ≤ v.2.val ∧ v.2.val ≤ H
    ∀ (hx : x.1 ∈ E),
      let c := (cylinderFaceGraph E).connectedComponentMk ⟨x.1, hx⟩
      (¬ cylinderSliceCrossing c L (L + R) cap f) →
      (¬ cylinderSliceCrossing c (L + 2 * R) H cap f) →
      x.1 ∈ cylinderSuperlevelInterior D {y | 3 * R ∣ y.1.2.val} cap f := by
  intro L H E hx c hbelow habove
  have hH : H = L + 3 * R := by dsimp only [H, L]; rw [Nat.add_mul, one_mul]
  have hh : L + 2 * R < H := by omega
  have exterior (y : D) (hy : 3 * R ∣ y.1.2.val) : y.1.2.val ≤ L ∨ H ≤ y.1.2.val := by
    obtain ⟨q, hq⟩ := hy
    rw [hq, Nat.mul_comm (3 * R) q]
    rcases le_or_gt q j with h | h
    · exact Or.inl (Nat.mul_le_mul_right _ h)
    · exact Or.inr (Nat.mul_le_mul_right _ h)
  refine mem_superlevelInterior_of_no_reach_at_lower_cap hf ?_ ?_
  · intro h
    change 3 * R ∣ x.1.2.val at h
    rcases exterior x h with h | h
    · have h' : L + R ≤ x.1.2.val := hl
      omega
    · have h' : x.1.2.val ≤ L + 2 * R := hr
      omega
  · intro h
    obtain ⟨y, hy, p, hp⟩ := h.exists_walk
    let row (v : D) : ℤ := v.1.2.val
    have hxl : (L : ℤ) < row x := by
      change (L : ℤ) < (x.1.2.val : ℤ)
      exact_mod_cast (show L < x.1.2.val from lt_of_lt_of_le (by omega : L < L + R) hl)
    have hxh : row x < (H : ℤ) := by
      change (x.1.2.val : ℤ) < (H : ℤ)
      exact_mod_cast (show x.1.2.val < H from lt_of_le_of_lt hr hh)
    have hy' : row y ≤ (L : ℤ) ∨ (H : ℤ) ≤ row y := by
      dsimp only [row]
      exact (exterior y hy).imp (fun hy => by exact_mod_cast hy) (fun hy => by exact_mod_cast hy)
    obtain ⟨z, q, hz, hq⟩ := exists_walk_stopped_at_outerRows p.reverse row
      (fun _ _ h => row_step_le h) hxl hxh hy'
    let Q : Set D := {v | L ≤ v.1.2.val ∧ v.1.2.val ≤ H}
    have hQ (u : D) (hu : u ∈ q.support) : u ∈ Q := by
      obtain ⟨_, huil, huih⟩ := hq u hu
      dsimp only [row] at huil huih
      exact ⟨by exact_mod_cast huil, by exact_mod_cast huih⟩
    let i : (cylinderFaceGraph D).induce Q →g cylinderFaceGraph E :=
      ⟨fun u => ⟨u.1.1, Finset.mem_filter.mpr ⟨u.1.2, u.2⟩⟩,
        fun {_ _} hu => ⟨fun he => hu.1 (Subtype.ext (congrArg (fun u : E => u.1) he)), hu.2⟩⟩
    let w := (q.induce Q hQ).map i
    have hw (u : E) (hu : u ∈ w.support) : (cylinderFaceGraph E).connectedComponentMk u = c ∧
        cap ≤ f u.1.1 u.1.2 := by
      have hu' : u ∈ w.support := hu
      rw [Walk.support_map] at hu
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvq : v.1 ∈ q.support := by
        rw [Walk.support_induce] at hv
        exact (List.mem_attachWith hQ v).mp hv
      have hvm := (hq v.1 hvq).1
      rw [Walk.support_reverse, List.mem_reverse] at hvm
      refine ⟨(ConnectedComponent.sound (show (cylinderFaceGraph E).Reachable _ _ from
        ⟨w.takeUntil _ hu'⟩)).symm, ?_⟩
      have hheight := hp v.1 hvm
      change cap ≤ f v.1.1.1 v.1.1.2
      omega
    rcases hz with hz | hz
    · apply hbelow
      apply cylinderSliceCrossing_of_walk w.reverse (lo := L) (hi := L + R)
      · change z.1.2.val ≤ L
        dsimp only [row] at hz
        exact_mod_cast hz.le
      · exact hl
      · omega
      · intro u hu
        exact hw u (by simpa only [Walk.support_reverse, List.mem_reverse] using hu)
    · apply habove
      apply cylinderSliceCrossing_of_walk w (lo := L + 2 * R) (hi := H)
      · exact hr
      · change H ≤ z.1.2.val
        dsimp only [row] at hz
        exact_mod_cast hz.ge
      · omega
      · exact hw


/-- Absence of a low path between the two sides of the middle quadrilateral
gives an ordinary crossing from its bottom to its top. We retain height
at least `K - 1` when passing to nearest-neighbour paths. -/
theorem generatedFaceQuad_high_ordinary_crossing_of_no_low
    {V : Set Lattice} [Fintype V] {a b c d : Lattice}
    (left : latticeGraph.Walk a b) (bottom : latticeGraph.Walk b c)
    (right : latticeGraph.Walk c d) (top : latticeGraph.Walk d a)
    (had : a ≠ d) (hcb : c ≠ b)
    (hcycle : (left.append (bottom.append (right.append top))).IsCycle)
    (hedges : (left.append (bottom.append (right.append top))).edges.toFinset =
      ambientGeneratedFaceBoundaryEdges V)
    (h : generatedFaceDomain V → ℤ) (K : ℤ)
    (hstep : ∀ x y, (generatedFaceGraph V).Adj x y → |h x - h y| = 1)
    (hlo : ¬ Crossing univ {x | x.1 ∈ left.support} {x | x.1 ∈ right.support}
      (generatedFaceGraph V).Adj (fun x => h x ≤ K - 1)) :
    Crossing univ {x | x.1 ∈ bottom.support} {x | x.1 ∈ top.support}
      (generatedFaceGraph V).Adj (fun x => K - 1 ≤ h x) := by
  have hn (x y : generatedFaceDomain V) (hxy : (generatedFaceGraph V).Adj x y) :
      |(-h x) - (-h y)| = 1 := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hstep x y hxy
  have hw : ¬ Crossing univ {x | x.1 ∈ left.support} {x | x.1 ∈ right.support}
      (generatedFaceGraph V).Adj (fun x => 1 - K ≤ -h x) := by
    rwa [show (fun x => 1 - K ≤ -h x) = (fun x => h x ≤ K - 1) from funext fun _ => propext (by omega)]
  obtain ⟨p, hne, ha, hb, hp, hc⟩ := generatedFaceQuad_low_ordinary_crossing_of_ambient
    left bottom right top had hcb hcycle hedges (fun x => -h x) (1 - K) hn hw
  exact ⟨p, hne, ha, hb, fun x hx => ⟨(hp x hx).1, by have := (hp x hx).2; omega⟩, hc⟩

end

end SquareIce.RaySpinka.DCKMOBoundaryPushing
