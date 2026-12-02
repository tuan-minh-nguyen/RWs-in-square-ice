import SquareIce.Components.CoherentE3Consumer
import SquareIce.Components.ActualNormalizedSourceEnergy

/-!
# Positive native changing sectors from coherent signs and finiteness

Almost-sure finiteness selects a dyadic band for the actual component at each
odd seed. At that band the rooted shell energy has a positive summand. The
corrected coherent E3 identity then shows that the native second moment is
strictly positive at some level. No flat-sector mass floor or legacy E3 input
is used.

The existential level is genuinely scale-dependent: this module does not
claim positivity at level zero or at every prescribed level.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity

noncomputable section

/-- One active seed gives a strictly positive term in the duplicate-free
rooted shell energy. -/
theorem rootedShellEnergy_pos_of_active {h : Lattice → ℤ} {s : Finset Lattice}
    (a : s) {x : Lattice} {R L : ℝ}
    (ha : RootedActive h a.1 x R L) :
    0 < rootedShellEnergy h s x R L := by
  classical
  unfold rootedShellEnergy
  apply Finset.sum_pos'
  · intro c _hc
    split_ifs <;> positivity
  · let c : RootedComponentClass h s := Quotient.mk (rootedSeedSetoid h s) a
    have hc : RootedClassActive h s c x R L := by
      exact (rootedClassActive_mk a x R L).mpr ha
    refine ⟨c, Finset.mem_univ _, ?_⟩
    rw [if_pos hc]
    exact sq_pos_of_ne_zero (by exact_mod_cast hc.1)

/-- On a good common cylinder, an active marked seed makes the physical
same-scale moment strictly positive.  Other marked seeds cannot cancel the
term because the shell energy sums over distinct physical components. -/
theorem physicalSameScaleMoment_pos_of_good_of_isActiveAt
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n i.1 i.1) ω)
    (hactive : (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i i.1 ω) :
    0 < physicalSameScaleMoment D hfinite n i.1 i.1 ω := by
  classical
  let s := commonDyadicCylinder D hfinite n n i.1 i.1
  let r := rootedSeedCandidates i.1 ((2 : ℝ) ^ n)
  have hi : i ∈ s := by
    apply Finset.mem_union_left _
    exact (AEActualBandData.dyadicBand D hfinite n).mem_seedBoxCandidates_of_active
      hactive
  have hs : s.image (fun j : OddFaceIndex => j.1) = r := by
    dsimp only [s, r]
    rw [show commonDyadicCylinder D hfinite n n i.1 i.1 =
        (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates i.1 by
      simp [commonDyadicCylinder]]
    exact image_dyadicCandidates_eq_rooted D hfinite n i.1
  have hr : r = rootedSeedCandidates i.1 (2 * dyadicScale n) := by
    dsimp only [r]
    rw [two_mul_dyadicScale]
  have hir : i.1 ∈ r := by
    rw [← hs]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  let a : r := ⟨i.1, hir⟩
  have ha : RootedActive (normalizedHeight ω) a.1 i.1
      (dyadicScale n) (2 * dyadicScale n) := by
    apply (rootedActive_iff_radiusActiveAt i i.1 (dyadicScale n)).mpr
    exact hactive
  rw [physicalSameScaleMoment_of_good D hfinite n i.1 i.1 hgood,
    componentMoment_eq_rootedShellEnergy hs hr hgood]
  exact rootedShellEnergy_pos_of_active a ha

/-- Finiteness and the simultaneous good-cylinder event give a nonempty
physical changing band at some genuine dyadic level. -/
theorem ae_exists_physicalSameScaleMoment_pos
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) :
    ∀ᵐ ω ∂D.π, ∃ n, 0 < physicalSameScaleMoment D hfinite n i.1 i.1 ω := by
  have hgood : ∀ᵐ ω ∂D.π, ∀ n,
      GoodSeeds (commonDyadicCylinder D hfinite n n i.1 i.1) ω := by
    rw [ae_all_iff]
    intro n
    exact ae_goodSeeds D hfinite (commonDyadicCylinder D hfinite n n i.1 i.1)
  filter_upwards [hfinite i, hgood] with ω hC hg
  have hp : componentPotential (normalizedHeight ω) i.1 hC i.1 ≠ 0 := by
    rcases componentPotential_seed_eq_one_or_neg_one (normalizedHeight ω) i.2 hC with
      hi | hi <;> rw [hi] <;> norm_num
  obtain ⟨n, hn⟩ := AEActualBandData.exists_isActiveAt_dyadicBand
    D hfinite i.1 i.1 ω i.2 hC hp
  exact ⟨n, physicalSameScaleMoment_pos_of_good_of_isActiveAt
    D hfinite n i (hg n) hn⟩

/-- The conditional physical moment is nonnegative on every environment. -/
theorem physicalSameScaleMoment_self_nonneg
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) (ω : Environment) :
    0 ≤ physicalSameScaleMoment D hfinite n x x ω := by
  classical
  by_cases hgood : GoodSeeds (commonDyadicCylinder D hfinite n n x x) ω
  · rw [physicalSameScaleMoment_of_good D hfinite n x x hgood]
    exact componentMoment_self_nonneg (dyadicScale n) _ hgood x
  · unfold physicalSameScaleMoment
    dsimp only
    rw [dif_neg hgood]

/-- The two presentations of the physical diagonal kernel coincide. -/
theorem originalUnsignedCrossKernel_eq_physicalSameScaleMoment
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (x : Lattice) (ω : Environment) :
    originalUnsignedCrossKernel D hfinite n n x x ω =
      physicalSameScaleMoment D hfinite n x x ω := by
  classical
  let s := commonDyadicCylinder D hfinite n n x x
  by_cases hgood : GoodSeeds s ω
  · rw [physicalSameScaleMoment_of_good D hfinite n x x hgood]
    unfold originalUnsignedCrossKernel
    dsimp only
    rw [dif_pos hgood, ← expect_conditionalNormalizedBand_mul_eq_unsignedCrossKernel,
      expect_conditionalNormalizedBand_mul]
  · unfold originalUnsignedCrossKernel physicalSameScaleMoment
    dsimp only
    rw [dif_neg hgood, dif_neg hgood]

/-- **A positive native changing sector without a flat-sector premise.**  On
one model carrying the corrected coherent E3 law and a shared finiteness
field, every odd seed has some dyadic level with positive second moment. -/
theorem exists_integral_normalizedValue_sq_pos
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) :
    ∃ n, 0 < ∫ ω, (AEActualBandData.normalizedValue
      (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π := by
  let P : ℕ → Environment → ℝ := fun n ω =>
    physicalSameScaleMoment D hfinite n i.1 i.1 ω
  have hnonneg (n : ℕ) (ω : Environment) : 0 ≤ P n ω :=
    physicalSameScaleMoment_self_nonneg D hfinite n i.1 ω
  have hmoment (n : ℕ) :
      (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π) =
        ∫ ω, P n ω ∂D.π := by
    calc
      _ = ∫ ω, originalUnsignedCrossKernel D hfinite n n i.1 i.1 ω ∂D.π :=
        integral_originalSecondMoment_eq_unsignedCrossKernel S hfinite n i.1
      _ = ∫ ω, P n ω ∂D.π := by
        apply integral_congr_ae
        exact ae_of_all _ (fun ω => originalUnsignedCrossKernel_eq_physicalSameScaleMoment
          D hfinite n i.1 ω)
  have hP : ∃ n, 0 < ∫ ω, P n ω ∂D.π := by
    by_contra hn
    have hn' : ∀ n, (∫ ω, P n ω ∂D.π) ≤ 0 :=
      fun n => le_of_not_gt (fun hpos => hn ⟨n, hpos⟩)
    have hz : ∀ᵐ ω ∂D.π, ∀ n, P n ω = 0 := by
      rw [ae_all_iff]
      intro n
      have hint : Integrable (P n) D.π :=
        integrable_physicalSameScaleMoment D hfinite n i.1 i.1
      have hzero : (∫ ω, P n ω ∂D.π) = 0 :=
        le_antisymm (hn' n) (integral_nonneg (hnonneg n))
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ (hnonneg n)) hint).mp hzero
    obtain ⟨ω, hzero, hpos⟩ :=
      (hz.and (ae_exists_physicalSameScaleMoment_pos D hfinite i)).exists
    obtain ⟨n, hnpos⟩ := hpos
    exact (ne_of_gt hnpos) (hzero n)
  obtain ⟨n, hn⟩ := hP
  exact ⟨n, by rw [hmoment n]; exact hn⟩


end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand
