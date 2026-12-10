import SquareIce.Probability.DCKMORectangularQuad

/-!
# The domain between the two side crossings

The cycle between the low crossings in the side squares encloses
every primal cell of the central rectangle. Its generated domain
is contained in the strip rectangle that contains both squares.
-/

set_option autoImplicit false
set_option warningAsError true

open Set SimpleGraph SquareIce Environment InfiniteVolume
open SquareIce.RaySpinkaGeneralHeight SquareIce.DCKMOQuadParity SquareIce.DCKMOStripBoundary

namespace SquareIce.RaySpinka.DCKMOBoundaryPushing

/-- The ray from any primal cell of the middle rectangle crosses the
left path with odd parity and misses the right path. -/
theorem centralRectangle_subset_between_sideCrossings {a b : ℤ} {n : ℕ}
    (hab : a < b) (p q : ClippedStripCrossing n)
    (hp : ∀ x ∈ p.walk.support, x.1 ≤ a) (hq : ∀ x ∈ q.walk.support, b ≤ x.1) :
    let hs : p.start.1 < q.start.1 :=
      (hp _ p.walk.start_mem_support).trans_lt (hab.trans_le (hq _ q.walk.start_mem_support))
    let ht : p.finish.1 ≤ q.finish.1 :=
      (hp _ p.walk.end_mem_support).trans (hab.le.trans (hq _ q.walk.end_mem_support))
    rectangularPrimalCells a b 0 n ⊆ latticeCycleInterior (p.betweenCycle q hs.le ht) := by
  intro hs ht x hx
  change (a < x.1 ∧ x.1 ≤ b) ∧ (0 < x.2 ∧ x.2 ≤ (n : ℤ)) at hx
  change latticeCycleInteriorParity (p.betweenCycle q hs.le ht) x = 1
  have hpar := stripBetweenCycle_rayParity p.walk q.walk hs.le ht
    (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm) x
  change latticeCycleInteriorParity (p.betweenCycle q hs.le ht) x = _ at hpar
  rw [hpar, latticeWalkRayParity_at_right _ _ (fun y hy => (hp y hy).trans_lt hx.1.1),
    latticeWalkRayParity_eq_zero_of_left _ _ (fun y hy => hx.1.2.trans (hq y hy)),
    p.start_row, p.finish_row, if_pos hx.2.1, if_neg (not_lt_of_ge hx.2.2), add_zero, add_zero]

/-- The two clipped side crossings and the two row segments complete
a simple cycle. The generated faces contain the central rectangle. -/
theorem exists_sideCrossingDomain {a b : ℤ} {n : ℕ} (hn : 0 < n) (hab : a < b)
    (p q : ClippedStripCrossing n)
    (hp : ∀ x ∈ p.walk.support, x.1 ∈ Set.Icc (a - n) a)
    (hq : ∀ x ∈ q.walk.support, x.1 ∈ Set.Icc b (b + n)) :
    ∃ (hs : p.start.1 < q.start.1) (ht : p.finish.1 ≤ q.finish.1),
      let w := p.betweenCycle q hs.le ht
      w.IsCycle ∧
      stripRectangle a b n ⊆ generatedFaceDomain (latticeCycleInterior w) ∧
      generatedFaceDomain (latticeCycleInterior w) ⊆ stripRectangle (a - n) (b + n) n := by
  let hs := (hp _ p.walk.start_mem_support).2.trans_lt
    (hab.trans_le (hq _ q.walk.start_mem_support).1)
  let ht := (hp _ p.walk.end_mem_support).2.trans
    (hab.le.trans (hq _ q.walk.end_mem_support).1)
  have hdisj : p.walk.support.Disjoint q.walk.support := by
    rw [List.disjoint_left]
    intro x hx hy
    exact hab.not_ge ((hq x hy).1.trans (hp x hx).2)
  refine ⟨hs, ht, p.betweenCycle_isCycle hn hs ht hdisj, ?_, ?_⟩
  · exact (le_of_eq (generatedFaceDomain_rectangle_eq hab hn).symm).trans
      (generatedFaceDomain_mono (centralRectangle_subset_between_sideCrossings hab p q
        (fun x hx => (hp x hx).2) (fun x hx => (hq x hx).1)))
  · exact generatedFaceDomain_stripBetweenCycle_subset p.walk q.walk hs.le ht
      (p.start_row.trans q.start_row.symm) (p.finish_row.trans q.finish_row.symm)
      (fun x hx => ⟨⟨(hp x hx).1, (hp x hx).2.trans (by omega)⟩, p.rows x hx⟩)
      (fun x hx => ⟨⟨(by omega : a - (n : ℤ) ≤ b).trans (hq x hx).1, (hq x hx).2⟩, q.rows x hx⟩)

end SquareIce.RaySpinka.DCKMOBoundaryPushing
