import SquareIce.Probability.DKKLMAnnulusCircuitBlocking
import SquareIce.TorusLimit.DKKLMIntermediateLevelSeparation
import SquareIce.TorusLimit.PlanarExteriorSeedIdentification

set_option autoImplicit false
set_option warningAsError true

/-!
# A finite spin pattern with zero signed annular count

We construct a circuit in each of the bands of width two starting at
radii `r` and `r + 2`, for any real centre. We prescribe negative spins
in the inner band and positive spins in the outer band. A positive arm
cannot start at radius `r + 1`. This implements the bounded-radius case
in the proof of DKKLM, arXiv:2603.06268v1, Lemma 19.5.
-/

open Set Metric
open SquareIce InfiniteVolume TorusLimit DKKLMIntermediateLevelGeometry
open SquareIce.PartialCircuitBlocking

namespace SquareIce

private lemma segment_in_odd_diamonds_of_dualBoundaryAdj
    {F : Set Lattice} {u z : Lattice} (h : dualBoundaryAdj F u z) :
    ∃ v ∈ F, ∃ w ∉ F, DiagonalAdjacent v w ∧
      segment ℝ (Pick.toReal u) (Pick.toReal z) ⊆ closedOddDiamond v ∩ closedOddDiamond w := by
  obtain ⟨hud, hue, hze, v, w, hv, hw, hcut, hsum⟩ := h
  have hseg (a b : Lattice) (ha : OddFace a) (hab : DiagonalAdjacent a b)
      (hm : u + z = a + b) :
      segment ℝ (Pick.toReal u) (Pick.toReal z) ⊆ closedOddDiamond a := by
    apply segment_subset_closedOddDiamond
    · exact toReal_mem_closedOddDiamond_of_adjacent
        (adjacent_of_even_odd_diagonal_midpoint hue ha hud hab hm)
    · exact toReal_mem_closedOddDiamond_of_adjacent
        (adjacent_of_even_odd_diagonal_midpoint hze ha (diagonalAdjacent_symm hud) hab
          (by simpa only [add_comm z u] using hm))
  have hvseg := hseg v w hv hcut.1 hsum
  have hwseg := hseg w v hw (diagonalAdjacent_symm hcut.1)
    (by simpa only [add_comm w v] using hsum)
  rcases hcut.2 with ⟨hvF, hwF⟩ | ⟨hwF, hvF⟩
  · exact ⟨v, hvF, w, hwF, hcut.1, subset_inter hvseg hwseg⟩
  · exact ⟨w, hwF, v, hvF, diagonalAdjacent_symm hcut.1, subset_inter hwseg hvseg⟩

/-- A band of width two with constant even spins carries a circuit of
that sign surrounding the entire inner closed square. -/
theorem exists_signedCircuit_surrounding_closedSquare
    (h : Lattice → ℤ) (x : ℝ × ℝ) {a : ℝ} (ha : 1 ≤ a) (κ : ℤ)
    (hspin : ∀ z : Lattice, EvenFace z → squareDistance x (Pick.toReal z) ∈ Ioc a (a + 2) →
      evenSpin h z = κ) :
    ∃ (γ : List Lattice) (C : SignedAgreementCircuit h κ γ),
      (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x a (a + 2) ∧
      closedBall x a ⊆ boundedComplementInterior (agreementCircuitPolygon C) := by
  obtain ⟨seed, hs, hsD⟩ := exists_oddFace_mem_closedOddDiamond x
  have hsDist : dist (Pick.toReal seed) x ≤ 1 :=
    dist_comm x (Pick.toReal seed) ▸ (dist_le_l1Dist x (Pick.toReal seed)).trans hsD
  let B (v : Lattice) := dist (Pick.toReal v) x ≤ a + 1
  let F : Set Lattice := {v | Relation.ReflTransGen
    (fun v w => DiagonalAdjacent v w ∧ B w) seed v}
  have hseed : seed ∈ F := Relation.ReflTransGen.refl
  have hF (v : Lattice) (hv : v ∈ F) : OddFace v ∧ B v := by
    induction hv with
    | refl => exact ⟨hs, hsDist.trans (by linarith)⟩
    | tail _ he ih => exact ⟨oddFace_of_diagonal he.1 ih.1, he.2⟩
  have hfinite : F.Finite := (armObservationFaces x a).finite_toSet.subset fun v hv => by
    apply mem_armObservationFaces
    rw [squareDistance_eq_dist]
    exact (hF v hv).2
  have hconn (v : Lattice) (hv : v ∈ F) :
      Relation.ReflTransGen (fun u w => DiagonalAdjacent u w ∧ w ∈ F) seed v := by
    induction hv with
    | refl => exact Relation.ReflTransGen.refl
    | tail hpath he ih => exact ih.tail ⟨he.1, hpath.tail he⟩
  obtain ⟨u, p, hp, hinside⟩ := exists_dualBoundaryCycle_surrounding_connectedOddSet
    hfinite (fun v hv => (hF v hv).1) hseed hconn
  have hband {v w : Lattice} (hv : (dualBoundaryGraph F).Adj v w) :
      segment ℝ (Pick.toReal v) (Pick.toReal w) ⊆ realSquareAnnulus x a (a + 2) := by
    obtain ⟨y, hy, z, hz, hstep, hseg⟩ := segment_in_odd_diamonds_of_dualBoundaryAdj hv
    have hzDist : a + 1 < dist (Pick.toReal z) x := lt_of_not_ge
      (fun h => hz (hy.tail ⟨hstep, h⟩))
    have hyDist : dist (Pick.toReal y) x ≤ a + 1 := (hF y hy).2
    intro q hq
    obtain ⟨hqY, hqZ⟩ := hseg hq
    have hqY' := (dist_le_l1Dist q (Pick.toReal y)).trans hqY
    have hqZ' := (dist_le_l1Dist q (Pick.toReal z)).trans hqZ
    change a < squareDistance x q ∧ squareDistance x q ≤ a + 2
    rw [squareDistance_eq_dist]
    exact ⟨by linarith [dist_triangle_left (Pick.toReal z) x q],
      by linarith [dist_triangle q (Pick.toReal y) x]⟩
  have hleft {v w : Lattice} (hv : (dualBoundaryGraph F).Adj v w) :
      evenSpin h v = κ := hspin v hv.2.1 (hband hv (left_mem_segment ℝ _ _))
  have hright {v w : Lattice} (hv : (dualBoundaryGraph F).Adj v w) :
      evenSpin h w = κ := hspin w hv.2.2.1 (hband hv (right_mem_segment ℝ _ _))
  have hroot : evenSpin h u = κ := hleft (p.adj_snd hp.not_nil)
  have C : SignedAgreementCircuit h κ p.support := by
    rw [← hroot]
    exact signedAgreementCircuit_support_of_agreementDualCycle hp
      (fun hv => ⟨hv.1, hv.2.1, (hleft hv).trans (hright hv).symm⟩)
  have hboundary : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x a (a + 2) := by
    intro q hq
    obtain ⟨j, hj, hseg⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hq
    exact hband (List.isChain_iff_getElem.mp p.isChain_adj_support j hj) hseg
  have hdis : closedBall x a ⊆ (agreementCircuitPolygon C).boundaryᶜ := by
    intro q hq hqP
    have ht : a < squareDistance x q := (hboundary hqP).1
    rw [squareDistance_eq_dist] at ht
    exact (not_le_of_gt ht) hq
  have hseedI := hinside C seed hseed
  refine ⟨p.support, C, hboundary, fun q hq => ⟨hdis hq, ?_⟩⟩
  have hqComp := (convex_closedBall x a).isPreconnected.subset_connectedComponentIn
    (mem_closedBall.mpr (hsDist.trans ha)) hdis hq
  exact connectedComponentIn_eq hqComp ▸ hseedI.2

/-- Negative spins up to radius `r + 2` and positive spins beyond it
give zero signed count on a doubled annulus. -/
theorem continuousSignedK_eq_zero_of_annulus_spin_pattern
    (h : Lattice → ℤ) (x : ℝ × ℝ) {r : ℝ} (hr : 4 ≤ r) (hshift : r + 1 ≤ 2 * r - 1)
    (hspin : ∀ z : Lattice, EvenFace z → squareDistance x (Pick.toReal z) ≤ 2 * r →
      evenSpin h z = if r + 2 < squareDistance x (Pick.toReal z) then 1 else -1) :
    continuousSignedK h x r (2 * r) hshift 1 (-1) = 0 := by
  classical
  have hb : r + 4 ≤ 2 * r := by linarith
  have hinner (z : Lattice) (he : EvenFace z)
      (hz : squareDistance x (Pick.toReal z) ≤ r + 2) : evenSpin h z = -1 := by
    rw [hspin z he (hz.trans (by linarith)), if_neg (not_lt_of_ge hz)]
  obtain ⟨γ, C, hC, hCI⟩ := exists_signedCircuit_surrounding_closedSquare h x
    (show 1 ≤ r + 2 by linarith) 1 (fun z he hz => by
      rw [hspin z he (hz.2.trans (by linarith)), if_pos hz.1])
  obtain ⟨δ, D, hD, hDI⟩ := exists_signedCircuit_surrounding_closedSquare h x
    (show 1 ≤ r by linarith) (-1) (fun z he hz => hinner z he hz.2)
  have hCb : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r (2 * r) :=
    fun q hq => ⟨by linarith [(hC hq).1], (hC hq).2.trans (by linarith)⟩
  have hDb : (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus x r (2 * r) :=
    fun q hq => ⟨(hD hq).1, (hD hq).2.trans (by linarith)⟩
  have hnest : continuousNestedCircuit h x r (2 * r) 1 (-1) := by
    refine ⟨γ, δ, C.2.2.2, D.2.2.2, C, D, hCb, hDb, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr fun q hqC hqD => (not_lt_of_ge (hD hqD).2) (hC hqC).1
    · exact hDI (mem_closedBall_self (by linarith))
    · intro q hq
      apply hCI
      exact connectedComponentIn_subset_closedBall_of_isBounded
        (fun z hz => mem_closedBall.mpr ((squareDistance_eq_dist x z) ▸ (hD hz).2))
        hq.2 (mem_connectedComponentIn hq.1)
  have hno : ¬ continuousAgreementArmEvent h x (r + 1) (2 * r - 1) 1 := by
    rintro ⟨p, q, γ', first, _, _, hpath⟩
    let i : Fin (2 * 1) := if first then 0 else 1
    obtain ⟨hp, _, _, hsign⟩ := hpath i
    have hi : i.val % 2 = 0 ↔ first = true := by cases first <;> decide
    have hpRange : p i ∈ range (γ' i) := ⟨0, (γ' i).source⟩
    rw [if_pos hi] at hsign
    obtain ⟨e, he, hseg⟩ := hsign hpRange
    have hdiag : dist (Pick.toReal e.1) (Pick.toReal e.2) = 1 := by
      rcases diagonalAdjacent_iff_coords.mp he.1.1 with hd | hd | hd | hd <;>
        simp [Prod.dist_eq, Pick.toReal, hd.1, hd.2]
    have hdist : dist (p i) (Pick.toReal e.1) ≤ 1 :=
      (segment_subset_closedBall_left _ _ hseg).trans hdiag.le
    have hu : squareDistance x (Pick.toReal e.1) ≤ r + 2 := by
      rw [squareDistance_eq_dist]
      have htri := dist_triangle_left (Pick.toReal e.1) x (p i)
      rw [← squareDistance_eq_dist x (p i), hp] at htri
      linarith
    have hneg := hinner e.1 he.1.2.1 hu
    exact (by decide : (1 : ℤ) ≠ -1) (he.2.symm.trans hneg)
  have hzero : continuousAgreementArmPairCount h x (r + 1) (2 * r - 1) hshift = 0 := by
    by_contra hz
    apply hno
    exact (continuousAgreementArmEvent_iff_le h x hshift 1).mpr (by omega)
  simp only [continuousSignedK, if_pos hnest, hzero, mul_zero, max_self]

end SquareIce
