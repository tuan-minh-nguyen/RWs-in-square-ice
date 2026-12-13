import SquareIce.Components.Annuli.ContinuousArmSignTransfer
import SquareIce.TorusLimit.FilledPlanarRegion
import SquareIce.TorusLimit.SourceJordanArm

set_option autoImplicit false
set_option warningAsError true

/-!
# Blocking continuous arms by an opposite signed circuit

A signed circuit in an annulus prevents an arm of the other sign from crossing
a concentric annulus containing it. The argument applies to continuous paths
whose endpoints can lie inside edges.
-/

open Set Metric
open SquareIce InfiniteVolume TorusLimit

namespace SquareIce

private theorem mem_interior_of_isPreconnected {P : Pick.LatticePolygon}
    {A : Set (ℝ × ℝ)} (hA : IsPreconnected A) (hAP : A ⊆ P.boundaryᶜ)
    {u v : ℝ × ℝ} (hu : u ∈ A) (hv : v ∈ A)
    (hi : u ∈ boundedComplementInterior P) :
    v ∈ boundedComplementInterior P :=
  ⟨hAP hv, connectedComponentIn_eq (hA.subset_connectedComponentIn hu hAP hv) ▸ hi.2⟩

private theorem disjoint_boundary_signedTrace {h : Lattice → ℤ}
    {κ τ : ℤ} {γ : List Lattice} (C : SignedAgreementCircuit h κ γ)
    (hne : κ ≠ τ) :
    Disjoint (agreementCircuitPolygon C).boundary
      (latticeEdgeTrace (signedContinuousAgreementEdges h τ)) := by
  rw [Set.disjoint_left]
  intro z hz ht
  obtain ⟨j, hj, hzj⟩ := exists_original_edge_of_mem_agreementCircuitPolygon_boundary C hz
  obtain ⟨e, he, hze⟩ := ht
  have hstep := List.isChain_iff_getElem.mp C.path.2 j hj
  have hσ (w : Lattice) (hw : w ∈ γ) : evenSpin h w = κ :=
    (List.forall_iff_forall_mem.mp C.path.1 w hw).2
  have he₂ : evenSpin h e.2 = τ := he.1.2.2.symm.trans he.2
  rcases common_endpoint_of_even_diagonal_segment_intersection hstep.1 hstep.2.1
      he.1.1 he.1.2.1 ⟨hzj, hze⟩ with heq | heq | heq | heq
  · exact hne ((hσ γ[j] (List.getElem_mem _)).symm.trans
      ((congrArg (evenSpin h) heq).trans he.2))
  · exact hne ((hσ γ[j] (List.getElem_mem _)).symm.trans
      ((congrArg (evenSpin h) heq).trans he₂))
  · exact hne ((hσ γ[j + 1] (List.getElem_mem _)).symm.trans
      ((congrArg (evenSpin h) heq).trans he.2))
  · exact hne ((hσ γ[j + 1] (List.getElem_mem _)).symm.trans
      ((congrArg (evenSpin h) heq).trans he₂))

/-- There is no signed continuous crossing of a concentric annulus containing
a surrounding circuit of the opposite sign. -/
theorem not_range_subset_signedTrace_of_surroundingCircuit
    {h : Lattice → ℤ} {κ τ : ℤ} {γ : List Lattice}
    (C : SignedAgreementCircuit h κ γ) (hne : κ ≠ τ)
    {x u v : ℝ × ℝ} {r R : ℝ} {p : Path u v}
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x r R)
    (hx : x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hu : squareDistance x u ≤ r) (hv : R < squareDistance x v) :
    ¬ Set.range p ⊆ latticeEdgeTrace (signedContinuousAgreementEdges h τ) := by
  intro hp
  have hub : u ∈ closedBall x r := by
    simpa only [mem_closedBall, squareDistance_eq_dist] using hu
  have hxb : x ∈ closedBall x r :=
    mem_closedBall_self ((dist_nonneg : 0 ≤ dist u x).trans hub)
  have huI := mem_interior_of_isPreconnected (convex_closedBall x r).isPreconnected
    (fun z (hz : dist z x ≤ r) h => (not_lt_of_ge hz)
      (by simpa only [squareDistance_eq_dist] using
        (show r < squareDistance x z from (hC h).1))) hxb hub hx
  have hcomp : Set.range p ⊆ (agreementCircuitPolygon C).boundaryᶜ := by
    intro z hz hzb
    exact (Set.disjoint_left.mp (disjoint_boundary_signedTrace C hne)) hzb (hp hz)
  have huP : u ∈ Set.range p := ⟨0, p.source⟩
  have hvP : v ∈ Set.range p := ⟨1, p.target⟩
  have hvI := mem_interior_of_isPreconnected (isPreconnected_range p.continuous)
    hcomp huP hvP huI
  have hRball : (agreementCircuitPolygon C).boundary ⊆ closedBall x R := by
    intro z hz
    have hR : squareDistance x z ≤ R := (hC hz).2
    rwa [squareDistance_eq_dist] at hR
  have hend := connectedComponentIn_subset_closedBall_of_isBounded hRball hvI.2
    (mem_connectedComponentIn hvI.1)
  rw [squareDistance_eq_dist] at hv
  exact (not_lt_of_ge hend) hv

/-- An alternating pair of surrounding circuits in a subannulus makes the
signed counter zero in the containing annulus if the pair lies between
the two arm boundaries. -/
theorem continuousSignedK_eq_zero_of_nestedCircuit_in_subannulus
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R a b : ℝ}
    (hshift : r + 1 ≤ R - 1) (ha : r + 1 ≤ a) (hb : b < R - 1)
    (C : continuousNestedCircuit h x a b 1 (-1)) :
    continuousSignedK h x r R hshift 1 (-1) = 0 := by
  classical
  obtain ⟨γ, δ, hγ, hδ, ho, hi, hoA, hiA, hd, hx, hn⟩ := C
  have hsub : realSquareAnnulus x a b ⊆ realSquareAnnulus x r R := by
    intro z hz
    exact ⟨(show r ≤ a by linarith).trans_lt hz.1,
      hz.2.trans (by linarith)⟩
  have hC : continuousNestedCircuit h x r R 1 (-1) :=
    ⟨γ, δ, hγ, hδ, ho, hi, hoA.trans hsub, hiA.trans hsub, hd, hx, hn⟩
  have hno : ¬ continuousAgreementArmEvent h x (r + 1) (R - 1) 1 := by
    rintro ⟨s, e, p, first, _, _, hp⟩
    let i : Fin (2 * 1) := if first then 0 else 1
    obtain ⟨hs, he, _, ht⟩ := hp i
    have hsign : i.val % 2 = 0 ↔ first = true := by
      cases first <;> decide
    rw [if_pos hsign] at ht
    exact not_range_subset_signedTrace_of_surroundingCircuit hi (by decide)
      hiA hx (hs.trans_le ha) (hb.trans_eq he.symm) ht
  have hzero : continuousAgreementArmPairCount h x (r + 1) (R - 1) hshift = 0 := by
    by_contra hnz
    apply hno
    exact (continuousAgreementArmEvent_iff_le h x hshift 1).mpr (by omega)
  simp only [continuousSignedK, if_pos hC, hzero, mul_zero, max_self]

/-- Circuits in two concentric bands with a gap make an alternating
nested pair. If both bands lie between the arm boundaries, the signed
counter is zero. -/
theorem continuousSignedK_eq_zero_of_separated_circuits
    {h : Lattice → ℤ} {x : ℝ × ℝ} {r R a b c d : ℝ}
    (hshift : r + 1 ≤ R - 1) (ha : r + 1 ≤ a) (hgap : b < c) (hd : d < R - 1)
    {γ δ : List Lattice} (C : SignedAgreementCircuit h 1 γ)
    (D : SignedAgreementCircuit h (-1) δ)
    (hC : (agreementCircuitPolygon C).boundary ⊆ realSquareAnnulus x c d)
    (hD : (agreementCircuitPolygon D).boundary ⊆ realSquareAnnulus x a b)
    (hxC : x ∈ boundedComplementInterior (agreementCircuitPolygon C))
    (hxD : x ∈ boundedComplementInterior (agreementCircuitPolygon D)) :
    continuousSignedK h x r R hshift 1 (-1) = 0 := by
  obtain ⟨u, hu⟩ := Pick.boundary_nonempty (agreementCircuitPolygon C)
  obtain ⟨v, hv⟩ := Pick.boundary_nonempty (agreementCircuitPolygon D)
  have hb : b ≤ d := hgap.le.trans ((hC hu).1.le.trans (hC hu).2)
  have hc : a ≤ c := (hD hv).1.le.trans ((hD hv).2.trans hgap.le)
  apply continuousSignedK_eq_zero_of_nestedCircuit_in_subannulus hshift ha hd
  refine ⟨γ, δ, C.2.2.2, D.2.2.2, C, D,
    fun z hz => ⟨hc.trans_lt (hC hz).1, (hC hz).2⟩,
    fun z hz => ⟨(hD hz).1, (hD hz).2.trans hb⟩, ?_, hxD, ?_⟩
  · exact disjoint_left.mpr fun z hzC hzD => (not_lt_of_ge ((hD hzD).2.trans hgap.le)) (hC hzC).1
  · intro z hz
    have hDb : (agreementCircuitPolygon D).boundary ⊆ closedBall x b := by
      intro w hw
      have h : squareDistance x w ≤ b := (hD hw).2
      rw [squareDistance_eq_dist] at h
      exact h
    have hzb : z ∈ closedBall x b :=
      connectedComponentIn_subset_closedBall_of_isBounded hDb hz.2 (mem_connectedComponentIn hz.1)
    have hxb : x ∈ closedBall x b := by
      have hb₀ : 0 ≤ b := dist_nonneg.trans hzb
      exact mem_closedBall_self hb₀
    apply mem_interior_of_isPreconnected (convex_closedBall x b).isPreconnected _ hxb hzb hxC
    intro w hw hwC
    have hdist : c < squareDistance x w := (hC hwC).1
    rw [squareDistance_eq_dist] at hdist
    exact (not_lt_of_ge (hw.trans hgap.le)) hdist

end SquareIce
