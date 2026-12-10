import SquareIce.Probability.DCKMOSlitConditional

/-!
# Selecting the two low portions of extremal strip crossings

The clipping is chosen from the augmented walk alone. Consequently the same
two portions can be used on the whole event specifying the two extremal
walks, in the countable sum in DCKMO (3.7).
-/

set_option autoImplicit false
set_option warningAsError true

open Set Filter MeasureTheory SimpleGraph Topology
open scoped ENNReal Function
open SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOStripBoundary SquareIce.DCKMOQuadParity

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- A clipped portion of the augmented walk depends only on its vertices
and edges. The same portion works for every height with that extremal walk. -/
theorem exists_clipped_portion_of_leftmost_for_any_entrances {l r : ℤ} {n : ℕ} (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {w : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    (hw : IsLeftmostStripCrossing l r n I J h k w) :
    ∃ p : ClippedStripCrossing n, ∀ (I' J' : Set ℤ) (g : Lattice → ℤ),
      (∀ x ∈ I', x < r ∧ g (x, 0) ≤ k) →
      (∀ x ∈ J', x < r ∧ g (x, (n : ℤ)) ≤ k) →
      IsLeftmostStripCrossing l r n I' J' g k w →
      p.start.1 ∈ I' ∧ p.finish.1 ∈ J' ∧
        ∀ x ∈ p.walk.support, x.1 ∈ Set.Ico l r ∧ g x ≤ k := by
  have hCn : ¬ (stripRightClosingArc r n).Nil := by
    intro h
    have hh : (n : ℤ) = 0 := congrArg Prod.snd h.eq
    omega
  have hwpath := Walk.IsCycle.isPath_of_append_left hCn hw.1.isCycle
  obtain ⟨a, b, q, ha, hb, hpath, hS, hE, h₀, h₁⟩ := exists_clipped_stripCrossing w hwpath rfl rfl
  let p : ClippedStripCrossing n :=
    ⟨a, b, q, ha, hb, hpath, fun _ hx => (hw.1.support_mem _ (hS hx)).1.2, h₀, h₁⟩
  refine ⟨p, fun I' J' g hI hJ hg => ?_⟩
  obtain ⟨haI, hbJ, hbox⟩ := clipped_stripCrossing_of_boundaryCrossing hn hI hJ hg.1 q ha hb hS hE h₀ h₁
  exact ⟨haI, hbJ, fun x hx => ⟨(hbox x hx).1.1, (hbox x hx).2⟩⟩

theorem exists_clipped_portion_of_rightmost_for_any_entrances {l r : ℤ} {n : ℕ} (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {w : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    (hw : IsRightmostStripCrossing l r n I J h k w) :
    ∃ p : ClippedStripCrossing n, ∀ (I' J' : Set ℤ) (g : Lattice → ℤ),
      (∀ x ∈ I', l < x ∧ g (x, 0) ≤ k) →
      (∀ x ∈ J', l < x ∧ g (x, (n : ℤ)) ≤ k) →
      IsRightmostStripCrossing l r n I' J' g k w →
      p.start.1 ∈ I' ∧ p.finish.1 ∈ J' ∧
        ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioc l r ∧ g x ≤ k := by
  obtain ⟨q, hq⟩ := exists_clipped_portion_of_leftmost_for_any_entrances hn hw
  refine ⟨q.reflectVertical, fun I' J' g hI hJ hg => ?_⟩
  obtain ⟨ha, hb, hbox⟩ := hq ((fun x : ℤ => -x) ⁻¹' I') ((fun x : ℤ => -x) ⁻¹' J') (g ∘ verticalFaceReflection 0)
    (fun x hx => ⟨by have := (hI (-x) hx).1; omega, by
      simpa [Function.comp_def, verticalFaceReflection] using (hI (-x) hx).2⟩)
    (fun x hx => ⟨by have := (hJ (-x) hx).1; omega, by
      simpa [Function.comp_def, verticalFaceReflection] using (hJ (-x) hx).2⟩) hg
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · change 2 * 0 - q.start.1 ∈ I'
    simpa using ha
  · change 2 * 0 - q.finish.1 ∈ J'
    simpa using hb
  obtain ⟨⟨hlo, hhi⟩, hh⟩ := hbox _ ((mem_walk_map_verticalReflection_support q.walk 0 x).mp hx)
  change -r ≤ 2 * 0 - x.1 at hlo
  change 2 * 0 - x.1 < -l at hhi
  exact ⟨⟨by omega, by omega⟩, by simpa [Function.comp_def] using hh⟩

/-- A clipped portion of the augmented walk depends only on its vertices
and edges. The same portion works for every height with that extremal walk. -/
theorem exists_clipped_portion_of_leftmost {l r : ℤ} {n : ℕ} (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {w : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    (hw : IsLeftmostStripCrossing l r n I J h k w) :
    ∃ p : ClippedStripCrossing n, ∀ g : Lattice → ℤ,
      (∀ x ∈ I, x < r ∧ g (x, 0) ≤ k) →
      (∀ x ∈ J, x < r ∧ g (x, (n : ℤ)) ≤ k) →
      IsLeftmostStripCrossing l r n I J g k w →
      p.start.1 ∈ I ∧ p.finish.1 ∈ J ∧
        ∀ x ∈ p.walk.support, x.1 ∈ Set.Ico l r ∧ g x ≤ k := by
  obtain ⟨p, hp⟩ := exists_clipped_portion_of_leftmost_for_any_entrances hn hw
  exact ⟨p, hp I J⟩

theorem exists_clipped_portion_of_rightmost {l r : ℤ} {n : ℕ} (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {w : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    (hw : IsRightmostStripCrossing l r n I J h k w) :
    ∃ p : ClippedStripCrossing n, ∀ g : Lattice → ℤ,
      (∀ x ∈ I, l < x ∧ g (x, 0) ≤ k) →
      (∀ x ∈ J, l < x ∧ g (x, (n : ℤ)) ≤ k) →
      IsRightmostStripCrossing l r n I J g k w →
      p.start.1 ∈ I ∧ p.finish.1 ∈ J ∧
        ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioc l r ∧ g x ≤ k := by
  obtain ⟨p, hp⟩ := exists_clipped_portion_of_rightmost_for_any_entrances hn hw
  exact ⟨p, hp I J⟩

theorem isLeftmostStripCrossing_unique {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {p q : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    (hp : IsLeftmostStripCrossing l r n I J h k p)
    (hq : IsLeftmostStripCrossing l r n I J h k q) : p = q := by
  have he := existsUnique_greatest_boundaryCrossing (stripRightClosingArc r n)
    (stripRightClosingArc_rectangular hlr hn)
    (U := stripExtremalVertices l r n h k) (E := stripEntranceEdges n I J)
    (fun _ hx => hx.1) ⟨p, hp.1⟩
  exact he.unique hp hq

theorem isRightmostStripCrossing_unique {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {p q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    (hp : IsRightmostStripCrossing l r n I J h k p)
    (hq : IsRightmostStripCrossing l r n I J h k q) : p = q :=
  isLeftmostStripCrossing_unique (by omega) hn hp hq

/-- The rightmost selection exists as soon as a low crossing is strictly
right of the artificial left side. -/
theorem exists_rightmost_of_clipped {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J : Set ℤ} {h : Lattice → ℤ} {k : ℤ} (p : ClippedStripCrossing n)
    (hpI : p.start.1 ∈ I) (hpJ : p.finish.1 ∈ J)
    (hp : ∀ x ∈ p.walk.support, x.1 ∈ Set.Ioc l r ∧ h x ≤ k) :
    ∃ w, IsRightmostStripCrossing l r n I J h k w := by
  classical
  apply ExistsUnique.exists
  apply existsUnique_leftmostStripCrossing (show -r < -l by omega) hn
  let q := p.reflectVertical
  have hqI : -(q.start.1) ∈ I := by
    change -(2 * 0 - p.start.1) ∈ I
    simpa using hpI
  have hqJ : -(q.finish.1) ∈ J := by
    change -(2 * 0 - p.finish.1) ∈ J
    simpa using hpJ
  refine ⟨q.start, q.finish, q.walk, q.start_row, hqI, q.finish_row, hqJ, q.isPath, ?_, q.bottom, q.top⟩
  intro x hx
  obtain ⟨⟨hlo, hhi⟩, hh⟩ := hp _ ((mem_walk_map_verticalReflection_support p.walk 0 x).mp hx)
  change l < 2 * 0 - x.1 at hlo
  change 2 * 0 - x.1 ≤ r at hhi
  exact ⟨⟨⟨by omega, by omega⟩, q.rows x hx⟩, hh⟩

/-- The region bounded by the selected low portions lies inside the
artificial rectangle and on the resampling side of both extremal walks. -/
theorem betweenCycle_subset_selected_domains {l r : ℤ} {n : ℕ} (hlr : l < r) (hn : 1 < n)
    {I J I' J' : Set ℤ} {h : Lattice → ℤ} {k : ℤ}
    {p : latticeGraph.Walk (r, 0) (r, (n : ℤ))}
    {q : latticeGraph.Walk (-l, 0) (-l, (n : ℤ))}
    (hp : IsLeftmostStripCrossing l r n I J h k p)
    (hq : IsRightmostStripCrossing l r n I' J' h k q)
    (L R : ClippedStripCrossing n)
    (h₀ : L.start.1 < R.start.1) (h₁ : L.finish.1 ≤ R.finish.1)
    (hd : L.walk.support.Disjoint R.walk.support)
    (hL : L.start.1 ∈ I ∧ L.finish.1 ∈ J ∧
      ∀ x ∈ L.walk.support, x.1 ∈ Set.Ico l r ∧ h x ≤ k)
    (hR : R.start.1 ∈ I' ∧ R.finish.1 ∈ J' ∧
      ∀ x ∈ R.walk.support, x.1 ∈ Set.Ioc l r ∧ h x ≤ k) :
    let V := latticeCycleInterior (L.betweenCycle R h₀.le h₁)
    V ⊆ latticeCycleInterior (p.append (stripRightClosingArc r n)) ∧
    verticalPrimalReflection 0 ⁻¹' V ⊆ latticeCycleInterior (q.append (stripRightClosingArc (-l) n)) ∧
    generatedFaceDomain V ⊆ stripRectangle l r n := by
  have hL' (x : Lattice) (hx : x ∈ L.walk.support) :
      x ∈ Set.Ico l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k :=
    ⟨⟨(hL.2.2 x hx).1, L.rows x hx⟩, (hL.2.2 x hx).2⟩
  have hR' (x : Lattice) (hx : x ∈ R.walk.support) :
      x ∈ Set.Ioc l r ×ˢ Set.Icc (0 : ℤ) n ∧ h x ≤ k :=
    ⟨⟨(hR.2.2 x hx).1, R.rows x hx⟩, (hR.2.2 x hx).2⟩
  have hPL (x : Lattice) (hx : x ∈ L.walk.support) :
      x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n :=
    ⟨⟨(hL' x hx).1.1.1, (hL' x hx).1.1.2.le⟩, L.rows x hx⟩
  have hPR (x : Lattice) (hx : x ∈ R.walk.support) :
      x ∈ Set.Icc l r ×ˢ Set.Icc (0 : ℤ) n :=
    ⟨⟨(hR' x hx).1.1.1.le, (hR' x hx).1.1.2⟩, R.rows x hx⟩
  have hn' : 0 < n := by omega
  have hγ := L.betweenCycle_isCycle hn' h₀ h₁ hd
  have hs : L.start.2 < L.finish.2 := by
    rw [L.start_row, L.finish_row]
    exact_mod_cast hn'
  have hδ := reflectedStripBetweenCycle_isCycle 0 L.walk R.walk
    L.isPath R.isPath h₀ h₁ (L.start_row.trans R.start_row.symm)
    (L.finish_row.trans R.finish_row.symm) hs
    (fun x hx h => L.bottom x hx (h.trans L.start_row))
    (fun x hx h => L.top x hx (h.trans L.finish_row))
    (fun x hx h => R.bottom x hx (h.trans R.start_row))
    (fun x hx h => R.top x hx (h.trans R.finish_row)) (fun _ hx => List.disjoint_left.mp hd hx)
  refine ⟨?_, ?_, ?_⟩
  · exact stripBetweenCycleInterior_subset_leftmost hlr hn L.walk R.walk h₀ h₁
      L.start_row R.start_row L.finish_row R.finish_row L.isPath hL.1 hL.2.1 hL' hPR L.bottom L.top hγ hp
  · exact stripBetweenCycleInterior_subset_rightmost hlr hn L.walk R.walk h₀ h₁
      L.start_row R.start_row L.finish_row R.finish_row R.isPath hR.1 hR.2.1 hPL hR' R.bottom R.top hγ hδ hq
  · exact generatedFaceDomain_stripBetweenCycle_subset L.walk R.walk h₀.le h₁
      (L.start_row.trans R.start_row.symm) (L.finish_row.trans R.finish_row.symm) hPL hPR

end SquareIce.RaySpinka.DCKMOBoundaryPushing
