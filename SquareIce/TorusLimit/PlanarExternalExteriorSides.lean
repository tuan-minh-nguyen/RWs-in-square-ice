import SquareIce.TorusLimit.PlanarExteriorSeedIdentification

/-! # Exterior side cells of the exact planar external boundary

An external agreement edge is not merely a cut between the selected odd
component and another component.  Its other side belongs to the unbounded
filled-region complement.  We prove this in both side orders, and prove the
converse, for every actual bounded odd component.  This excludes hole
boundaries without assuming that the component is simply connected.
-/

set_option warningAsError true
set_option maxHeartbeats 2000000

open Set Filter Topology
namespace SquareIce.TorusLimit

open InfiniteVolume

/-- The two ordered possibilities for a side-cell pair of the genuine
unbounded exterior of one finite rooted component. -/
def planarExteriorSideCut (h : Lattice → ℤ) (r v w : Lattice) : Prop :=
  (v ∈ complementComponent h r ∧ w ∉ complementComponent h r ∧
    Pick.toReal w ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ) ∨
  (w ∈ complementComponent h r ∧ v ∉ complementComponent h r ∧
    Pick.toReal v ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ)

lemma evenFace_west_of_oddFace {u : Lattice} (hu : OddFace u) :
    EvenFace (u + (-1, 0)) := by
  obtain ⟨a, ha⟩ := hu
  exact ⟨a, by simp only [Prod.fst_add, Prod.snd_add] at *; omega⟩

lemma planarComponent_eq_of_complementComponent_eq
    {h : Lattice → ℤ} {r s : Lattice} (hr : OddFace r) (_hs : OddFace s)
    (hcomp : complementComponent h r = complementComponent h s) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r) =
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal s) := by
  apply connectedComponentIn_eq
  apply toReal_mem_planarComponent_of_mem_complementComponent hr
  rw [hcomp]
  exact seed_mem_complementComponent h s

/-- If another odd component has its centre in the filled region, then all
of its planar component is in that same filled region. -/
lemma mem_filledPlanarRegion_of_mem_other_planarComponent
    {h : Lattice → ℤ} {seed w : Lattice}
    (hs : OddFace seed) (hw : OddFace w)
    (hF : (complementComponent h seed).Finite)
    (hwC : w ∉ complementComponent h seed)
    (hwFill : Pick.toReal w ∈ filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))
    {q : ℝ × ℝ}
    (hq : q ∈ connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w)) :
    q ∈ filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)) := by
  have hwSelf : Pick.toReal w ∈
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) :=
    toReal_mem_planarComponent_of_mem_complementComponent hw
      (seed_mem_complementComponent h w)
  have hsub : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal w) ⊆
      (closure (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal seed)))ᶜ := by
    intro z hz hzClosure
    exact Set.disjoint_left.mp (other_planarComponent_disjoint_closure
      hs hw hF hwC) hz hzClosure
  have hqComp := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    hwSelf hsub hq
  change Bornology.IsBounded (connectedComponentIn (closure
    (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)))ᶜ q)
  rw [← connectedComponentIn_eq hqComp]
  exact hwFill

/-- The two side diamonds of an exact external edge cannot both consist of
filled points off the agreement graph.  This is the exterior-versus-hole
distinction at the edge midpoint. -/
theorem not_both_sideDiamonds_filled_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} {r v : Lattice} (_hs : OddFace r) (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))
    (hvFill : ∀ q, q ∉ embeddedAgreementEdges h → q ∈ closedOddDiamond v →
      q ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))
    (hwFill : ∀ q, q ∉ embeddedAgreementEdges h →
      q ∈ closedOddDiamond (v + (1, 1)) →
      q ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
    False := by
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)
  let p := interfaceMidpoint v
  have hmSeg : p ∈ segment ℝ (Pick.toReal (v + (1, 0)))
      (Pick.toReal (v + (0, 1))) :=
    mem_sharedSegment_northeast (interfaceMidpoint_mem_diamond v)
      (interfaceMidpoint_mem_northeastDiamond v)
  have hpcl : p ∈ closure (filledPlanarRegion C)ᶜ := (he.2 hmSeg).2
  have hi : Isometry Pick.toReal := Real.isometry_intCast.prodMap Real.isometry_intCast
  have hcompact : IsCompact (Metric.closedBall p 4) := isCompact_closedBall _ _
  let K : Set Lattice := Pick.toReal ⁻¹' Metric.closedBall p 4
  have hK : K.Finite :=
    (hi.isClosedEmbedding.isCompact_preimage hcompact).finite_of_discrete
  have hKK : (K ×ˢ K).Finite := hK.prod hK
  have hsegments : ∀ᶠ q in nhds p, ∀ e ∈ K ×ˢ K,
      p ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) →
      q ∉ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2) :=
    hKK.eventually_all.mpr fun e _ => by
      have hc : IsClosed (segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)) := by
        rw [segment_eq_image]
        exact (isCompact_Icc.image (by fun_prop)).isClosed
      by_cases hps : p ∈ segment ℝ (Pick.toReal e.1) (Pick.toReal e.2)
      · exact Filter.Eventually.of_forall (fun q hn => (hn hps).elim)
      · filter_upwards [hc.compl_mem_nhds hps] with q hq
        exact fun _ => hq
  let W : Set Lattice := {a | |v.1 - a.1| + |v.2 - a.2| ≤ 4}
  have hW : W.Finite := (Set.finite_Icc (v - (4, 4)) (v + (4, 4))).subset (by
    intro a ha
    rw [Set.mem_Icc]
    change |v.1 - a.1| + |v.2 - a.2| ≤ 4 at ha
    change (v.1 - 4 ≤ a.1 ∧ v.2 - 4 ≤ a.2) ∧
      a.1 ≤ v.1 + 4 ∧ a.2 ≤ v.2 + 4
    rcases abs_cases (v.1 - a.1) with hx | hx <;>
      rcases abs_cases (v.2 - a.2) with hy | hy <;>
      simp only [hx, hy] at ha <;> omega)
  have hdiamonds : ∀ᶠ q in nhds p, ∀ a ∈ W, p ∉ closedOddDiamond a →
      q ∉ closedOddDiamond a :=
    hW.eventually_all.mpr fun a _ => by
      by_cases hpa : p ∈ closedOddDiamond a
      · exact Filter.Eventually.of_forall (fun q hn => (hn hpa).elim)
      · filter_upwards [(isClosed_closedOddDiamond a).compl_mem_nhds hpa] with q hq
        exact fun _ => hq
  have hball : ∀ᶠ q in nhds p, q ∈ Metric.ball p 1 := Metric.ball_mem_nhds p zero_lt_one
  have hno : ∀ᶠ q in nhds p, q ∉ (filledPlanarRegion C)ᶜ := by
    filter_upwards [hball, hsegments, hdiamonds] with q hq hsegLocal hdiaLocal hqU
    have hqXi : q ∉ embeddedAgreementEdges h := by
      intro hmem
      obtain ⟨a, b, ha, hseg⟩ := hmem
      have hqu : dist q (Pick.toReal a) ≤ 1 := by
        calc
          dist q (Pick.toReal a) = dist (Pick.toReal a) q := dist_comm _ _
          _ ≤ dist (Pick.toReal a) q + dist q (Pick.toReal b) :=
            le_add_of_nonneg_right dist_nonneg
          _ = 1 := (dist_add_dist_of_mem_segment hseg).trans
            (dist_toReal_unitDiagonal ha.1)
      have hzq : dist (Pick.toReal b) q ≤ 1 := by
        calc
          dist (Pick.toReal b) q = dist q (Pick.toReal b) := dist_comm _ _
          _ ≤ dist (Pick.toReal a) q + dist q (Pick.toReal b) :=
            le_add_of_nonneg_left dist_nonneg
          _ = 1 := (dist_add_dist_of_mem_segment hseg).trans
            (dist_toReal_unitDiagonal ha.1)
      have hqp : dist q p < 1 := by simpa [Metric.mem_ball, dist_comm] using hq
      have huq : dist (Pick.toReal a) q ≤ 1 := by simpa [dist_comm] using hqu
      have haK : a ∈ K := by
        change dist (Pick.toReal a) p ≤ 4
        have ht := dist_triangle (Pick.toReal a) q p
        linarith
      have hbK : b ∈ K := by
        change dist (Pick.toReal b) p ≤ 4
        have ht := dist_triangle (Pick.toReal b) q p
        linarith
      have hpsegment : p ∈ segment ℝ (Pick.toReal a) (Pick.toReal b) := by
        by_contra hn
        exact hsegLocal (a, b) ⟨haK, hbK⟩ hn hseg
      rcases agreement_eq_of_interfaceMidpoint hv ha hpsegment with ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩
      · exact hqU (closure_subset_filledPlanarRegion ((he.2 hseg).1))
      · rw [segment_symm ℝ (Pick.toReal (v + (0, 1)))
          (Pick.toReal (v + (1, 0)))] at hseg
        exact hqU (closure_subset_filledPlanarRegion ((he.2 hseg).1))
    obtain ⟨a, haodd, haD⟩ := exists_oddFace_mem_closedOddDiamond q
    have hvp : l1Dist p (Pick.toReal v) ≤ 1 := interfaceMidpoint_mem_diamond v
    have hqp : dist p q < 1 := by rw [dist_comm]; simpa [Metric.mem_ball] using hq
    have haq : l1Dist q (Pick.toReal a) ≤ 1 := haD
    have hpq : l1Dist p q ≤ 2 * dist p q := l1Dist_le_two_mul_dist p q
    have ht1 := l1Dist_triangle (Pick.toReal v) p q
    rw [l1Dist_comm (Pick.toReal v) p] at ht1
    have ht2 := l1Dist_triangle (Pick.toReal v) q (Pick.toReal a)
    have hcenter : l1Dist (Pick.toReal v) (Pick.toReal a) ≤ 4 := by linarith
    have haW : a ∈ W := by
      change |v.1 - a.1| + |v.2 - a.2| ≤ 4
      rw [l1Dist_toReal_eq_abs_add_abs] at hcenter
      exact_mod_cast hcenter
    have hpD : p ∈ closedOddDiamond a := by
      by_contra hn
      exact hdiaLocal a haW hn haD
    rcases oddDiamond_interfaceMidpoint_eq_or_eq hv haodd hpD with rfl | rfl
    · exact hqU (hvFill q hqXi haD)
    · exact hqU (hwFill q hqXi haD)
  have hfreq := mem_closure_iff_frequently.mp hpcl
  obtain ⟨q, hqU, hqno⟩ := hfreq.and_eventually hno |>.exists
  exact hqno hqU

/-- For an actual bounded component, an exact northeast external edge has
one selected-component side and one genuinely unbounded-exterior side. -/
theorem exterior_side_of_mem_planarExternalBoundary_northeast
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {v : Lattice}
    (hv : OddFace v)
    (he : (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative))) :
    (v ∈ C.1 ∧ v + (1, 1) ∉ C.1 ∧
      Pick.toReal (v + (1, 1)) ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ) ∨
    (v + (1, 1) ∈ C.1 ∧ v ∉ C.1 ∧
      Pick.toReal v ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ) := by
  let w := v + (1, 1)
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hw : OddFace w := oddFace_of_diagonal (Or.inl rfl) hv
  have hF := C.finite_complementComponent_representative
  have hcut := oddCellCut_of_mem_planarExternalBoundary_northeast hs hv he
  rw [C.complementComponent_representative] at hcut
  have selectedFill {a : Lattice} (haodd : OddFace a)
      (ha : a ∈ C.1) (q : ℝ × ℝ) (hqXi : q ∉ embeddedAgreementEdges h)
      (hqD : q ∈ closedOddDiamond a) :
      q ∈ filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) := by
    apply subset_filledPlanarRegion
    apply planarComponent_of_mem_closedOddDiamond hs haodd _ hqXi hqD
    rwa [C.complementComponent_representative]
  have otherFill {a : Lattice} (haodd : OddFace a)
      (ha : a ∉ C.1)
      (haFill : Pick.toReal a ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))
      (q : ℝ × ℝ) (hqXi : q ∉ embeddedAgreementEdges h)
      (hqD : q ∈ closedOddDiamond a) :
      q ∈ filledPlanarRegion (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) := by
    apply mem_filledPlanarRegion_of_mem_other_planarComponent hs haodd hF _ haFill
    · exact planarComponent_of_mem_closedOddDiamond haodd haodd
        (seed_mem_complementComponent h a) hqXi hqD
    · rwa [C.complementComponent_representative]
  rcases hcut.2 with ⟨hvC, hwC⟩ | ⟨hwC, hvC⟩
  · left
    refine ⟨hvC, hwC, ?_⟩
    by_contra hwU
    have hwFill : Pick.toReal w ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := by simpa only [mem_compl_iff, not_not] using hwU
    exact not_both_sideDiamonds_filled_of_mem_planarExternalBoundary_northeast
      hs hv he (selectedFill hv hvC) (otherFill hw hwC hwFill)
  · right
    refine ⟨hwC, hvC, ?_⟩
    by_contra hvU
    have hvFill : Pick.toReal v ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)) := by simpa only [mem_compl_iff, not_not] using hvU
    exact not_both_sideDiamonds_filled_of_mem_planarExternalBoundary_northeast
      hs hv he (otherFill hv hvC hvFill) (selectedFill hw hwC)

/-- Converse for the northeast orientation: a component/exterior side cut is
an exact planar external edge. -/
theorem mem_planarExternalBoundary_northeast_of_exterior_side
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {v : Lattice}
    (hv : OddFace v)
    (hsides : (v ∈ C.1 ∧ v + (1, 1) ∉ C.1 ∧
      Pick.toReal (v + (1, 1)) ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ) ∨
    (v + (1, 1) ∈ C.1 ∧ v ∉ C.1 ∧
      Pick.toReal v ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ)) :
    (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) := by
  let w := v + (1, 1)
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hw : OddFace w := oddFace_of_diagonal (Or.inl rfl) hv
  have hF := C.finite_complementComponent_representative
  have hdual (hcut : oddCellCut (complementComponent h C.representative) v w) :
      dualBoundaryAdj (complementComponent h C.representative)
        (v + (1, 0)) (v + (0, 1)) := by
    refine ⟨Or.inr (Or.inr (Or.inr (by apply Prod.ext <;> dsimp <;> omega))),
      evenFace_east_of_oddFace hv, evenFace_north_of_oddFace hv,
      v, w, hv, hw, hcut, ?_⟩
    apply Prod.ext <;> dsimp [w] <;> omega
  have huw : Adjacent (v + (1, 0)) w := by
    apply Or.inr; apply Or.inr; apply Or.inl
    apply Prod.ext <;> dsimp [w] <;> omega
  have hzw : Adjacent (v + (0, 1)) w := by
    apply Or.inl
    apply Prod.ext <;> dsimp [w] <;> omega
  have hagree (hcut : oddCellCut (complementComponent h C.representative) v w) :
      AgreementDiagonal h (v + (1, 0)) (v + (0, 1)) :=
    agreementDiagonal_of_dualBoundaryAdj_component hs (hdual hcut)
  rcases hsides with ⟨hvC, hwC, hwU⟩ | ⟨hwC, hvC, hvU⟩
  · have hvComp : v ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    have hwComp : w ∉ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    refine ⟨hagree ⟨Or.inl rfl, Or.inl ⟨hvComp, hwComp⟩⟩, ?_⟩
    intro q hq
    exact ⟨closedOddDiamond_subset_closure_planarComponent hs hv hvComp
        (segment_subset_closedOddDiamond v
          (toReal_mem_closedOddDiamond_of_adjacent (Or.inr (Or.inl rfl)))
          (toReal_mem_closedOddDiamond_of_adjacent (Or.inr (Or.inr (Or.inr rfl)))) hq),
      closedOddDiamond_subset_closure_filledComplement hs hw hF hwComp hwU
        (segment_subset_closedOddDiamond w
          (toReal_mem_closedOddDiamond_of_adjacent huw)
          (toReal_mem_closedOddDiamond_of_adjacent hzw) hq)⟩
  · have hvComp : v ∉ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    have hwComp : w ∈ complementComponent h C.representative := by
      rwa [C.complementComponent_representative]
    refine ⟨hagree ⟨Or.inl rfl, Or.inr ⟨hwComp, hvComp⟩⟩, ?_⟩
    intro q hq
    exact ⟨closedOddDiamond_subset_closure_planarComponent hs hw hwComp
        (segment_subset_closedOddDiamond w
          (toReal_mem_closedOddDiamond_of_adjacent huw)
          (toReal_mem_closedOddDiamond_of_adjacent hzw) hq),
      closedOddDiamond_subset_closure_filledComplement hs hv hF hvComp hvU
        (segment_subset_closedOddDiamond v
          (toReal_mem_closedOddDiamond_of_adjacent (Or.inr (Or.inl rfl)))
          (toReal_mem_closedOddDiamond_of_adjacent (Or.inr (Or.inr (Or.inr rfl)))) hq)⟩

/-- Exact northeast characterization: the external side is the unbounded
exterior, not an arbitrary hole or an arbitrary enclosing dual cycle. -/
theorem mem_planarExternalBoundary_northeast_iff_exterior_side
    {h : Lattice → ℤ} (C : BoundedOddComponent h) {v : Lattice}
    (hv : OddFace v) :
    (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ
        (Pick.toReal C.representative)) ↔
    (v ∈ C.1 ∧ v + (1, 1) ∉ C.1 ∧
      Pick.toReal (v + (1, 1)) ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ) ∨
    (v + (1, 1) ∈ C.1 ∧ v ∉ C.1 ∧
      Pick.toReal v ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ
          (Pick.toReal C.representative)))ᶜ) :=
  ⟨exterior_side_of_mem_planarExternalBoundary_northeast C hv,
    mem_planarExternalBoundary_northeast_of_exterior_side C hv⟩

/-- Rooted form of the exact northeast characterization, retaining only the
actual finiteness of that rooted component. -/
theorem mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hv : OddFace v) :
    (v + (1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      planarExteriorSideCut h r v (v + (1, 1)) := by
  let C := BoundedOddComponent.ofSeed r hr hF
  have hs : OddFace C.representative := C.2.2.choose_spec.1
  have hcomp : complementComponent h C.representative = complementComponent h r := by
    rw [C.complementComponent_representative]
    rfl
  have hp := planarComponent_eq_of_complementComponent_eq hs hr hcomp
  simp only [planarExteriorSideCut]
  rw [← hcomp, ← hp, C.complementComponent_representative]
  exact mem_planarExternalBoundary_northeast_iff_exterior_side C hv

namespace AgreementPlanarSymmetry

variable (S : AgreementPlanarSymmetry)

/-- Inverse of an agreement-preserving lattice/plane symmetry. -/
def symm : AgreementPlanarSymmetry where
  lattice := S.lattice.symm
  plane := S.plane.symm
  toReal_lattice x := by
    have hx := S.toReal_lattice (S.lattice.symm x)
    simpa using (congrArg S.plane.symm hx).symm
  evenFace_lattice x := S.evenFace_symm x
  oddFace_lattice x := S.oddFace_symm x
  adjacent_lattice u v := S.adjacent_symm u v
  diagonalAdjacent_lattice u v := S.diagonalAdjacent_symm u v

lemma complementComponent_image {h : Lattice → ℤ} (r : Lattice) :
    S.lattice '' complementComponent h r =
      complementComponent (S.transportedHeight h) (S.lattice r) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (S.mem_complementComponent_iff r (S.lattice x)).mpr (by simpa using hx)
  · intro hy
    refine ⟨S.lattice.symm y, ?_, S.lattice.apply_symm_apply y⟩
    exact (S.mem_complementComponent_iff r y).mp hy

lemma finite_complementComponent_map {h : Lattice → ℤ} {r : Lattice}
    (hF : (complementComponent h r).Finite) :
    (complementComponent (S.transportedHeight h) (S.lattice r)).Finite := by
  rw [← S.complementComponent_image]
  exact hF.image _

lemma planarExternalBoundaryEdges_map_iff {h : Lattice → ℤ}
    {C : Set (ℝ × ℝ)} {u z : Lattice} :
    (S.lattice u, S.lattice z) ∈ planarExternalBoundaryEdges
      (S.transportedHeight h) (S.plane '' C) ↔
      (u, z) ∈ planarExternalBoundaryEdges h C := by
  constructor
  · intro he
    have he' := S.symm.planarExternalBoundaryEdges_map he
    have hheight : S.symm.transportedHeight (S.transportedHeight h) = h := by
      funext x
      change S.transportedHeight h (S.lattice x) = h x
      exact S.transportedHeight_lattice h x
    have hset : S.symm.plane '' (S.plane '' C) = C := by
      simp [symm, Set.image_image]
    rw [hheight, hset] at he'
    simpa [symm] using he'
  · exact S.planarExternalBoundaryEdges_map

lemma planarExteriorSideCut_map_iff {h : Lattice → ℤ} {r : Lattice}
    (hr : OddFace r) (v w : Lattice) :
    planarExteriorSideCut (S.transportedHeight h) (S.lattice r)
      (S.lattice v) (S.lattice w) ↔ planarExteriorSideCut h r v w := by
  have hv : S.lattice v ∈ complementComponent (S.transportedHeight h) (S.lattice r) ↔
      v ∈ complementComponent h r := by
    simpa using S.mem_complementComponent_iff (h := h) r (S.lattice v)
  have hw : S.lattice w ∈ complementComponent (S.transportedHeight h) (S.lattice r) ↔
      w ∈ complementComponent h r := by
    simpa using S.mem_complementComponent_iff (h := h) r (S.lattice w)
  have hfill (a : Lattice) :
      Pick.toReal (S.lattice a) ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (S.transportedHeight h))ᶜ
          (Pick.toReal (S.lattice r))) ↔
      Pick.toReal a ∈ filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
    rw [← S.planarComponent_image hr, ← S.filledPlanarRegion_image,
      ← S.toReal_lattice]
    constructor
    · rintro ⟨x, hx, hxa⟩
      have hxa' : x = Pick.toReal a := S.plane.injective hxa
      simpa only [hxa'] using hx
    · intro ha
      exact ⟨Pick.toReal a, ha, rfl⟩
  have hUv : Pick.toReal (S.lattice v) ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (S.transportedHeight h))ᶜ
        (Pick.toReal (S.lattice r))))ᶜ ↔
      Pick.toReal v ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ := by
    simp only [mem_compl_iff, hfill]
  have hUw : Pick.toReal (S.lattice w) ∈ (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges (S.transportedHeight h))ᶜ
        (Pick.toReal (S.lattice r))))ᶜ ↔
      Pick.toReal w ∈ (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)))ᶜ := by
    simp only [mem_compl_iff, hfill]
  simp only [planarExteriorSideCut, hv, hw, hUv, hUw]

end AgreementPlanarSymmetry

/-- Northwest form of the exact component/unbounded-exterior side
characterization. -/
theorem mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hv : OddFace v) :
    (v + (-1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      planarExteriorSideCut h r v (v + (-1, 1)) := by
  have hr' : OddFace (reflectX.lattice r) := (reflectX.oddFace_lattice r).mpr hr
  have hv' : OddFace (reflectX.lattice v) := (reflectX.oddFace_lattice v).mpr hv
  have hF' := reflectX.finite_complementComponent_map hF
  calc
    (v + (-1, 0), v + (0, 1)) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      (reflectX.lattice (v + (-1, 0)), reflectX.lattice (v + (0, 1))) ∈
        planarExternalBoundaryEdges (reflectX.transportedHeight h)
          (reflectX.plane '' connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal r)) := reflectX.planarExternalBoundaryEdges_map_iff.symm
    _ ↔ (reflectX.lattice v + (1, 0), reflectX.lattice v + (0, 1)) ∈
        planarExternalBoundaryEdges (reflectX.transportedHeight h)
          (connectedComponentIn
            (embeddedAgreementEdges (reflectX.transportedHeight h))ᶜ
            (Pick.toReal (reflectX.lattice r))) := by
      rw [reflectX.planarComponent_image hr]
      simp [reflectX, reflectXLattice, add_comm]
    _ ↔ planarExteriorSideCut (reflectX.transportedHeight h) (reflectX.lattice r)
        (reflectX.lattice v) (reflectX.lattice v + (1, 1)) :=
      mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut hr' hF' hv'
    _ ↔ planarExteriorSideCut (reflectX.transportedHeight h) (reflectX.lattice r)
        (reflectX.lattice v) (reflectX.lattice (v + (-1, 1))) := by
      simp [reflectX, reflectXLattice, add_comm]
    _ ↔ planarExteriorSideCut h r v (v + (-1, 1)) :=
      reflectX.planarExteriorSideCut_map_iff hr v (v + (-1, 1))

/-- Southeast form of the exact component/unbounded-exterior side
characterization. -/
theorem mem_planarExternalBoundary_southeast_iff_planarExteriorSideCut
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hv : OddFace v) :
    (v + (1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      planarExteriorSideCut h r v (v + (1, -1)) := by
  have hr' : OddFace (reflectY.lattice r) := (reflectY.oddFace_lattice r).mpr hr
  have hv' : OddFace (reflectY.lattice v) := (reflectY.oddFace_lattice v).mpr hv
  have hF' := reflectY.finite_complementComponent_map hF
  calc
    (v + (1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      (reflectY.lattice (v + (1, 0)), reflectY.lattice (v + (0, -1))) ∈
        planarExternalBoundaryEdges (reflectY.transportedHeight h)
          (reflectY.plane '' connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal r)) := reflectY.planarExternalBoundaryEdges_map_iff.symm
    _ ↔ (reflectY.lattice v + (1, 0), reflectY.lattice v + (0, 1)) ∈
        planarExternalBoundaryEdges (reflectY.transportedHeight h)
          (connectedComponentIn
            (embeddedAgreementEdges (reflectY.transportedHeight h))ᶜ
            (Pick.toReal (reflectY.lattice r))) := by
      rw [reflectY.planarComponent_image hr]
      simp [reflectY, reflectYLattice, add_comm]
    _ ↔ planarExteriorSideCut (reflectY.transportedHeight h) (reflectY.lattice r)
        (reflectY.lattice v) (reflectY.lattice v + (1, 1)) :=
      mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut hr' hF' hv'
    _ ↔ planarExteriorSideCut (reflectY.transportedHeight h) (reflectY.lattice r)
        (reflectY.lattice v) (reflectY.lattice (v + (1, -1))) := by
      simp [reflectY, reflectYLattice, add_comm]
    _ ↔ planarExteriorSideCut h r v (v + (1, -1)) :=
      reflectY.planarExteriorSideCut_map_iff hr v (v + (1, -1))

/-- Southwest form of the exact component/unbounded-exterior side
characterization. -/
theorem mem_planarExternalBoundary_southwest_iff_planarExteriorSideCut
    {h : Lattice → ℤ} {r v : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (hv : OddFace v) :
    (v + (-1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      planarExteriorSideCut h r v (v + (-1, -1)) := by
  have hr' : OddFace (rotateHalf.lattice r) := (rotateHalf.oddFace_lattice r).mpr hr
  have hv' : OddFace (rotateHalf.lattice v) := (rotateHalf.oddFace_lattice v).mpr hv
  have hF' := rotateHalf.finite_complementComponent_map hF
  calc
    (v + (-1, 0), v + (0, -1)) ∈ planarExternalBoundaryEdges h
        (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      (rotateHalf.lattice (v + (-1, 0)), rotateHalf.lattice (v + (0, -1))) ∈
        planarExternalBoundaryEdges (rotateHalf.transportedHeight h)
          (rotateHalf.plane '' connectedComponentIn (embeddedAgreementEdges h)ᶜ
            (Pick.toReal r)) := rotateHalf.planarExternalBoundaryEdges_map_iff.symm
    _ ↔ (rotateHalf.lattice v + (1, 0), rotateHalf.lattice v + (0, 1)) ∈
        planarExternalBoundaryEdges (rotateHalf.transportedHeight h)
          (connectedComponentIn
            (embeddedAgreementEdges (rotateHalf.transportedHeight h))ᶜ
            (Pick.toReal (rotateHalf.lattice r))) := by
      rw [rotateHalf.planarComponent_image hr]
      simp [rotateHalf, AgreementPlanarSymmetry.trans, reflectX, reflectY,
        reflectXLattice, reflectYLattice, add_comm]
    _ ↔ planarExteriorSideCut (rotateHalf.transportedHeight h) (rotateHalf.lattice r)
        (rotateHalf.lattice v) (rotateHalf.lattice v + (1, 1)) :=
      mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut hr' hF' hv'
    _ ↔ planarExteriorSideCut (rotateHalf.transportedHeight h) (rotateHalf.lattice r)
        (rotateHalf.lattice v) (rotateHalf.lattice (v + (-1, -1))) := by
      simp [rotateHalf, AgreementPlanarSymmetry.trans, reflectX, reflectY,
        reflectXLattice, reflectYLattice, add_comm]
    _ ↔ planarExteriorSideCut h r v (v + (-1, -1)) :=
      rotateHalf.planarExteriorSideCut_map_iff hr v (v + (-1, -1))

/-- Complete side/exterior data for an ordered external edge.  Each even edge
may occur in either orientation. -/
def planarExteriorSideData (h : Lattice → ℤ) (r : Lattice)
    (e : Lattice × Lattice) : Prop :=
  ∃ v, OddFace v ∧
    (((e = (v + (1, 0), v + (0, 1)) ∨ e = (v + (0, 1), v + (1, 0))) ∧
      planarExteriorSideCut h r v (v + (1, 1))) ∨
     ((e = (v + (-1, 0), v + (0, 1)) ∨ e = (v + (0, 1), v + (-1, 0))) ∧
      planarExteriorSideCut h r v (v + (-1, 1))) ∨
     ((e = (v + (1, 0), v + (0, -1)) ∨ e = (v + (0, -1), v + (1, 0))) ∧
      planarExteriorSideCut h r v (v + (1, -1))) ∨
     ((e = (v + (-1, 0), v + (0, -1)) ∨ e = (v + (0, -1), v + (-1, 0))) ∧
      planarExteriorSideCut h r v (v + (-1, -1))))

/-- Exhaustion and reverse inclusion for the whole literal planar external
edge set.  Every edge is a component/unbounded-exterior side cut in one of
its four coordinate normal forms, with either edge orientation, and every
such side cut gives an exact external edge. -/
theorem mem_planarExternalBoundary_iff_planarExteriorSideData
    {h : Lattice → ℤ} {r : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) (e : Lattice × Lattice) :
    e ∈ planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) ↔
      planarExteriorSideData h r e := by
  constructor
  · intro he
    have hd := mem_dualBoundaryGraph_of_mem_planarExternalBoundary hr he
    obtain ⟨huz, hu, hz, v, w, hv, hw, hcut, hmid⟩ := hd
    have normalize {u' z' : Lattice} (hd' : DiagonalAdjacent u' z')
        (hu' : EvenFace u') (hmid' : u' + z' = v + w) :
        e = (u', z') ∨ e = (z', u') := by
      have hm : e.1 + e.2 = u' + z' := hmid.trans hmid'.symm
      rcases eq_or_swap_of_diagonal_midpoint huz hd' hu hu' hm with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Prod.ext h1 h2)
      · exact Or.inr (Prod.ext h1 h2)
    have orientedExternal {u' z' : Lattice}
        (heq : e = (u', z') ∨ e = (z', u')) :
        (u', z') ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      rcases heq with heq | heq
      · rw [← heq]
        exact he
      · have hes := planarExternalBoundaryEdges_swap he
        rw [heq] at hes
        exact hes
    have hdiag := hcut.1
    rw [DiagonalAdjacent] at hdiag
    rcases hdiag with hwv | hwv | hwv | hwv
    · subst w
      have hn : DiagonalAdjacent (v + (1, 0)) (v + (0, 1)) := by
        rw [diagonalAdjacent_iff_coords]
        simp
      have heq := normalize hn (evenFace_east_of_oddFace hv) (by
        apply Prod.ext <;> dsimp <;> omega)
      refine ⟨v, hv, Or.inl ⟨heq, ?_⟩⟩
      exact (mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut
        hr hF hv).mp (orientedExternal heq)
    · subst w
      have hn : DiagonalAdjacent (v + (-1, 0)) (v + (0, -1)) := by
        rw [diagonalAdjacent_iff_coords]
        simp
        omega
      have heq := normalize hn (evenFace_west_of_oddFace hv) (by
        apply Prod.ext <;> dsimp <;> omega)
      refine ⟨v, hv, Or.inr (Or.inr (Or.inr ⟨heq, ?_⟩))⟩
      exact (mem_planarExternalBoundary_southwest_iff_planarExteriorSideCut
        hr hF hv).mp (orientedExternal heq)
    · subst w
      have hn : DiagonalAdjacent (v + (1, 0)) (v + (0, -1)) := by
        rw [diagonalAdjacent_iff_coords]
        simp
        omega
      have heq := normalize hn (evenFace_east_of_oddFace hv) (by
        apply Prod.ext <;> dsimp <;> omega)
      refine ⟨v, hv, Or.inr (Or.inr (Or.inl ⟨heq, ?_⟩))⟩
      exact (mem_planarExternalBoundary_southeast_iff_planarExteriorSideCut
        hr hF hv).mp (orientedExternal heq)
    · subst w
      have hn : DiagonalAdjacent (v + (-1, 0)) (v + (0, 1)) := by
        rw [diagonalAdjacent_iff_coords]
        simp
      have heq := normalize hn (evenFace_west_of_oddFace hv) (by
        apply Prod.ext <;> dsimp <;> omega)
      refine ⟨v, hv, Or.inr (Or.inl ⟨heq, ?_⟩)⟩
      exact (mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut
        hr hF hv).mp (orientedExternal heq)
  · rintro ⟨v, hv, hdata⟩
    have finish {u' z' : Lattice}
        (heq : e = (u', z') ∨ e = (z', u'))
        (hne : (u', z') ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r))) :
        e ∈ planarExternalBoundaryEdges h
          (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) := by
      rcases heq with heq | heq
      · rw [heq]
        exact hne
      · rw [heq]
        have hes := planarExternalBoundaryEdges_swap hne
        exact hes
    rcases hdata with hne | hnw | hse | hsw
    · exact finish hne.1
        ((mem_planarExternalBoundary_northeast_iff_planarExteriorSideCut
          hr hF hv).mpr hne.2)
    · exact finish hnw.1
        ((mem_planarExternalBoundary_northwest_iff_planarExteriorSideCut
          hr hF hv).mpr hnw.2)
    · exact finish hse.1
        ((mem_planarExternalBoundary_southeast_iff_planarExteriorSideCut
          hr hF hv).mpr hse.2)
    · exact finish hsw.1
        ((mem_planarExternalBoundary_southwest_iff_planarExteriorSideCut
          hr hF hv).mpr hsw.2)

/-- Set-level form of the complete external-side characterization. -/
theorem planarExternalBoundaryEdges_eq_planarExteriorSideData
    {h : Lattice → ℤ} {r : Lattice} (hr : OddFace r)
    (hF : (complementComponent h r).Finite) :
    planarExternalBoundaryEdges h
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal r)) =
      {e | planarExteriorSideData h r e} := by
  ext e
  exact mem_planarExternalBoundary_iff_planarExteriorSideData hr hF e

end SquareIce.TorusLimit
