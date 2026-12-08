import SquareIce.TorusLimit.PlanarExteriorSeedIdentification
import SquareIce.TorusLimit.WiredAlternatingArm

/-!
# Radii of the planar component and the lattice dual fill

The lattice dual fill has the diameter of the odd faces in its component.
In the plane, the closure contains the closed diamond around each of those
faces. The two diameters differ by two in the supremum metric.
-/

open Metric Set

namespace SquareIce.TorusLimit

open InfiniteVolume Components

noncomputable section

private lemma mem_centeredFaceBox_of_dist_le {a z : Lattice} {d : ℝ}
    (hd : 0 ≤ d) (hz : dist (integerToPlane z) (integerToPlane a) ≤ d) :
    z ∈ centeredFaceBox a ⌊d⌋₊ := by
  rw [dist_integerToPlane, lInfinityDist, max_le_iff] at hz
  have hx : ((z.1 - a.1).natAbs : ℝ) ≤ d := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hz.1
  have hy : ((z.2 - a.2).natAbs : ℝ) ≤ d := by
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hz.2
  have hx' : |z.1 - a.1| ≤ (⌊d⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs, Nat.cast_le]
    exact (Nat.le_floor_iff hd).mpr hx
  have hy' : |z.2 - a.2| ≤ (⌊d⌋₊ : ℤ) := by
    rw [← Int.natCast_natAbs, Nat.cast_le]
    exact (Nat.le_floor_iff hd).mpr hy
  exact mem_centeredFaceBox.mpr ⟨abs_le.mp hx', abs_le.mp hy'⟩

/-- The dual fill and the odd faces of the same finite component have equal
diameter. We apply the lattice box bound first about each odd face and then
about each face of the dual fill. -/
theorem diam_planeFill_eq_diam_oddFaces {h : Lattice → ℤ} {seed : Lattice}
    (hs : OddFace seed) (hC : (complementComponent h seed).Finite) :
    diam (planeFill h seed hC) =
      diam (integerToPlane '' complementComponent h seed) := by
  let A := integerToPlane '' complementComponent h seed
  let d := diam A
  have hd : 0 ≤ d := diam_nonneg
  have hA : Bornology.IsBounded A := (hC.image integerToPlane).isBounded
  have hball (a : Lattice)
      (ha : ∀ z ∈ complementComponent h seed, dist (integerToPlane z) (integerToPlane a) ≤ d) :
      planeFill h seed hC ⊆ closedBall (integerToPlane a) (⌊d⌋₊ : ℝ) := by
    have hbox : complementComponent h seed ⊆ centeredFaceBox a ⌊d⌋₊ :=
      fun z hz => mem_centeredFaceBox_of_dist_le hd (ha z hz)
    let G := centeredExteriorGeometry (s := 1) (sigma := evenSpin h)
      (centeredContained_of_subset_centeredFaceBox hbox)
    rintro _ ⟨z, hz, rfl⟩
    have hzbox : z ∈ centeredFaceBox a ⌊d⌋₊ := dualFill_subset_exteriorGeometry hC G hz
    rw [mem_centeredFaceBox] at hzbox
    rw [mem_closedBall, dist_integerToPlane, lInfinityDist, max_le_iff]
    exact ⟨by exact_mod_cast abs_le.mpr hzbox.1, by exact_mod_cast abs_le.mpr hzbox.2⟩
  apply le_antisymm
  · apply diam_le_of_forall_dist_le hd
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hyball := hball y (fun z hz => by
      rw [dist_comm]
      have h := hball z (fun a ha => dist_le_diam_of_mem hA ⟨a, ha, rfl⟩ ⟨z, hz, rfl⟩)
      exact (mem_closedBall.mp (h ⟨y, hy, rfl⟩)).trans (Nat.floor_le hd))
    exact (mem_closedBall.mp (hyball ⟨x, hx, rfl⟩)).trans (Nat.floor_le hd)
  · apply diam_mono _ (planeFill_bounded h seed hC)
    exact image_mono (complementComponent_subset_dualFill hs hC)

private lemma diam_filledPlanarRegion (C : Set (ℝ × ℝ)) (hC : Bornology.IsBounded C) :
    diam (filledPlanarRegion C) = diam C := by
  let d := diam C
  have hd : 0 ≤ d := diam_nonneg
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hC
  apply le_antisymm
  · apply diam_le_of_forall_dist_le hd
    intro p hp q hq
    have hball : C ⊆ closedBall q d := by
      intro x hx
      rw [mem_closedBall, dist_comm]
      exact filledPlanarRegion_subset_closedBall
        (fun y hy => mem_closedBall.mpr (dist_le_diam_of_mem hC hy hx)) hq
    exact filledPlanarRegion_subset_closedBall hball hp
  · exact diam_mono (subset_filledPlanarRegion C)
      (isBounded_closedBall.subset (filledPlanarRegion_subset_closedBall hR))

private lemma fst_sub_add_two_le_diam_diamondCover {h : Lattice → ℤ}
    {seed a b : Lattice} (hC : (complementComponent h seed).Finite)
    (ha : a ∈ complementComponent h seed) (hb : b ∈ complementComponent h seed) :
    (a.1 : ℝ) - (b.1 : ℝ) + 2 ≤ diam (oddComponentDiamondCover h seed) := by
  let p : ℝ × ℝ := ((a.1 : ℝ) + 1, a.2)
  let q : ℝ × ℝ := ((b.1 : ℝ) - 1, b.2)
  have hp : p ∈ oddComponentDiamondCover h seed :=
    mem_oddComponentDiamondCover_iff.mpr ⟨a, ha, by simp [p, closedOddDiamond, l1Dist, Pick.toReal]⟩
  have hq : q ∈ oddComponentDiamondCover h seed :=
    mem_oddComponentDiamondCover_iff.mpr ⟨b, hb, by simp [q, closedOddDiamond, l1Dist, Pick.toReal]⟩
  have hd := dist_le_diam_of_mem (isBounded_oddComponentDiamondCover hC) hp hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
  have h₁ := (le_abs_self (p.1 - q.1)).trans hd.1
  dsimp [p, q] at h₁
  linarith

private lemma snd_sub_add_two_le_diam_diamondCover {h : Lattice → ℤ}
    {seed a b : Lattice} (hC : (complementComponent h seed).Finite)
    (ha : a ∈ complementComponent h seed) (hb : b ∈ complementComponent h seed) :
    (a.2 : ℝ) - (b.2 : ℝ) + 2 ≤ diam (oddComponentDiamondCover h seed) := by
  let p : ℝ × ℝ := (a.1, (a.2 : ℝ) + 1)
  let q : ℝ × ℝ := (b.1, (b.2 : ℝ) - 1)
  have hp : p ∈ oddComponentDiamondCover h seed :=
    mem_oddComponentDiamondCover_iff.mpr ⟨a, ha, by simp [p, closedOddDiamond, l1Dist, Pick.toReal]⟩
  have hq : q ∈ oddComponentDiamondCover h seed :=
    mem_oddComponentDiamondCover_iff.mpr ⟨b, hb, by simp [q, closedOddDiamond, l1Dist, Pick.toReal]⟩
  have hd := dist_le_diam_of_mem (isBounded_oddComponentDiamondCover hC) hp hq
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hd
  have h₂ := (le_abs_self (p.2 - q.2)).trans hd.2
  dsimp [p, q] at h₂
  linarith

private lemma diam_oddComponentDiamondCover {h : Lattice → ℤ}
    {seed : Lattice} (hC : (complementComponent h seed).Finite) :
    diam (oddComponentDiamondCover h seed) =
      diam (integerToPlane '' complementComponent h seed) + 2 := by
  let A := integerToPlane '' complementComponent h seed
  let D := oddComponentDiamondCover h seed
  have hA : Bornology.IsBounded A := (hC.image integerToPlane).isBounded
  apply le_antisymm
  · apply diam_le_of_forall_dist_le (by positivity)
    intro p hp q hq
    obtain ⟨a, ha, hpa⟩ := mem_oddComponentDiamondCover_iff.mp hp
    obtain ⟨b, hb, hqb⟩ := mem_oddComponentDiamondCover_iff.mp hq
    have h₁ := (dist_le_l1Dist p (Pick.toReal a)).trans hpa
    have h₂ := (dist_le_l1Dist q (Pick.toReal b)).trans hqb
    have h₃ := dist_le_diam_of_mem hA ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    have ht := dist_triangle4 p (Pick.toReal a) (Pick.toReal b) q
    change dist (Pick.toReal a) (Pick.toReal b) ≤ diam A at h₃
    rw [dist_comm (Pick.toReal b) q] at ht
    linarith
  · apply le_of_sub_nonneg
    have hnon : A.Nonempty := ⟨integerToPlane seed, seed, seed_mem_complementComponent h seed, rfl⟩
    have hdiam : diam A ≤ diam D - 2 := by
      apply diam_le_of_forall_dist_le_of_nonempty hnon
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [dist_integerToPlane, lInfinityDist, max_le_iff]
      push_cast
      rw [abs_le, abs_le]
      have h₁ := fst_sub_add_two_le_diam_diamondCover hC ha hb
      have h₂ := fst_sub_add_two_le_diam_diamondCover hC hb ha
      have h₃ := snd_sub_add_two_le_diam_diamondCover hC ha hb
      have h₄ := snd_sub_add_two_le_diam_diamondCover hC hb ha
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    change 0 ≤ diam D - (diam A + 2)
    linarith

/-- For the same finite component, the radius of the filled planar region
is two larger than the radius defined using the embedded lattice dual fill. -/
theorem filledPlanarComponent_radius_eq_dualRadius_add_two
    {h : Lattice → ℤ} {seed : Lattice} (hs : OddFace seed)
    (hC : (complementComponent h seed).Finite) :
    1 + diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) =
      dualRadius h seed hC + 2 := by
  let C := connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed)
  have hCclosed : closure C = oddComponentDiamondCover h seed := by
    apply Subset.antisymm
    · apply closure_minimal _ (isClosed_oddComponentDiamondCover hC)
      exact (oddComponent_subset_carrier h hs).trans (oddComponentCarrier_subset_diamondCover h seed)
    · intro p hp
      obtain ⟨v, hv, hvp⟩ := mem_oddComponentDiamondCover_iff.mp hp
      exact closedOddDiamond_subset_closure_planarComponent hs
        (oddFace_of_mem_complementComponent hs hv) hv hvp
  change 1 + diam (filledPlanarRegion C) = _
  rw [diam_filledPlanarRegion C (isBounded_planarComponent_of_finite_complementComponent h hs hC),
    ← diam_closure C, hCclosed, diam_oddComponentDiamondCover hC, dualRadius,
    diam_planeFill_eq_diam_oddFaces hs hC]
  ring

end
end SquareIce.TorusLimit
