import SquareIce.TorusLimit.PlanarComponentRadius
import SquareIce.TorusLimit.PlanarBoundary.SideCells

/-! # Local determination of planar agreement components -/

set_option warningAsError true

open Set Metric

namespace SquareIce.TorusLimit

open InfiniteVolume Components

theorem dist_toReal_eq_latticeRadius (a z : Lattice) :
    dist (Pick.toReal z) (Pick.toReal a) = (latticeRadius a z : ℝ) := by
  simp [Prod.dist_eq, Real.dist_eq, Pick.toReal, latticeRadius, Nat.cast_max,
    Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]

/-- A diagonal segment meeting the radius-`R` closed ball has both endpoints
in the radius-`R + 1` centered face box. -/
lemma mem_centeredFaceBox_add_one_of_mem_segment_closedBall
    {seed u z : Lattice} {R : ℕ} (hd : DiagonalAdjacent u z) {p : ℝ × ℝ}
    (hseg : p ∈ segment ℝ (Pick.toReal u) (Pick.toReal z))
    (hp : p ∈ closedBall (Pick.toReal seed) (R : ℝ)) :
    u ∈ centeredFaceBox seed (R + 1) ∧ z ∈ centeredFaceBox seed (R + 1) := by
  have hdist := dist_toReal_unitDiagonal hd
  have hbox (w : Lattice) (hw : dist p (Pick.toReal w) ≤ 1) :
      w ∈ centeredFaceBox seed (R + 1) := by
    apply mem_centeredFaceBox_of_latticeRadius_le
    have h := (dist_triangle (Pick.toReal w) p (Pick.toReal seed)).trans
      (add_le_add (by simpa only [dist_comm (Pick.toReal w) p] using hw) (mem_closedBall.mp hp))
    rw [dist_toReal_eq_latticeRadius, add_comm] at h
    exact_mod_cast h
  constructor
  · apply hbox u
    exact (convex_closedBall (Pick.toReal u) 1).segment_subset
      (mem_closedBall_self zero_le_one) (by rw [mem_closedBall, dist_comm, hdist]) hseg
  · apply hbox z
    exact (convex_closedBall (Pick.toReal z) 1).segment_subset
      (by rw [mem_closedBall, hdist]) (mem_closedBall_self zero_le_one) hseg

/-- Agreement of two heights on the radius-`R + 1` face box determines the
embedded agreement graph on the radius-`R` continuum ball. -/
lemma embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
    {h g : Lattice → ℤ} {seed : Lattice} {R : ℕ}
    (hfg : ∀ z ∈ centeredFaceBox seed (R + 1), h z = g z)
    {p : ℝ × ℝ} (hp : p ∈ closedBall (Pick.toReal seed) (R : ℝ)) :
    p ∈ embeddedAgreementEdges h ↔ p ∈ embeddedAgreementEdges g := by
  have hagree {u z : Lattice} (hu : u ∈ centeredFaceBox seed (R + 1))
      (hz : z ∈ centeredFaceBox seed (R + 1)) :
      AgreementDiagonal h u z ↔ AgreementDiagonal g u z := by
    simp only [AgreementDiagonal, evenSpin, hfg u hu, hfg z hz]
  constructor
  · rintro ⟨u, z, ha, hseg⟩
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall ha.1 hseg hp
    exact ⟨u, z, (hagree hb.1 hb.2).mp ha, hseg⟩
  · rintro ⟨u, z, ha, hseg⟩
    have hb := mem_centeredFaceBox_add_one_of_mem_segment_closedBall ha.1 hseg hp
    exact ⟨u, z, (hagree hb.1 hb.2).mpr ha, hseg⟩

/-- Two planar components contained in the same box agree if the heights
agree on that box and its neighbouring faces. -/
lemma planarComponent_eq_of_agree_on_closedBall
    {h g : Lattice → ℤ} {center seed : Lattice} {R : ℕ} (hs : OddFace seed)
    (hsubh : connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) ⊆
      closedBall (Pick.toReal center) (R : ℝ))
    (hsubg : connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) ⊆
      closedBall (Pick.toReal center) (R : ℝ))
    (hfg : ∀ z ∈ centeredFaceBox center (R + 1), h z = g z) :
    connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) =
      connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) := by
  have hph : Pick.toReal seed ∈
      connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed) :=
    toReal_mem_planarComponent_of_mem_complementComponent hs
      (seed_mem_complementComponent h seed)
  have hpg : Pick.toReal seed ∈
      connectedComponentIn (embeddedAgreementEdges g)ᶜ (Pick.toReal seed) :=
    toReal_mem_planarComponent_of_mem_complementComponent hs
      (seed_mem_complementComponent g seed)
  apply le_antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hph
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
      hfg (hsubh hz)).mpr he)
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hpg
    intro z hz
    have hn := connectedComponentIn_subset _ _ hz
    exact fun he => hn ((embeddedAgreementEdges_iff_of_agree_on_centeredFaceBox
      hfg (hsubg hz)).mp he)

end SquareIce.TorusLimit
