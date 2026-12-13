import SquareIce.Components.Radius.RealRadiusCutoff
import SquareIce.TorusLimit.PlanarDualRadius
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Selection by the radius of the filled planar region

We express the normalized sum for the manuscript's planar radius using the
verified lattice-radius field and the two-unit change in the radius.
-/

open scoped BigOperators
open Classical Metric Set

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open ComponentNormalized RealRadiusCutoff MeasureTheory
open PhaseAugmented SaturatedActualPhase

noncomputable section

/-- A finite component contributes at `x` if its potential is nonzero at
that face and the radius of its filled planar region belongs to `I`. -/
def ActiveAt (I : Set ℝ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) : Prop :=
  ∃ hC : FiniteComponentAt i.1 ω,
    componentPotential (normalizedHeight ω) i.1 hC x ≠ 0 ∧
      1 + diam (filledPlanarRegion
        (connectedComponentIn (embeddedAgreementEdges (normalizedHeight ω))ᶜ
          (Pick.toReal i.1))) ∈ I

theorem activeAt_iff_dual_activeAt (I : Set ℝ) (i : OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    ActiveAt I i x ω ↔ RealRadiusCutoff.ActiveAt ((fun r : ℝ => r + 2) ⁻¹' I) i x ω := by
  constructor
  · rintro ⟨hC, hp, h⟩
    rw [filledPlanarComponent_radius_eq_dualRadius_add_two i.2 hC] at h
    exact ⟨hC, hp, h⟩
  · rintro ⟨hC, hp, h⟩
    refine ⟨hC, hp, ?_⟩
    rw [filledPlanarComponent_radius_eq_dualRadius_add_two i.2 hC]
    exact h

/-- The normalized finite sum restricted by the radius of the filled planar
region. -/
def cylinder (I : Set ℝ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, if ActiveAt I i x ω then normalizedSummand i x ω else 0

theorem cylinder_eq_dual_cylinder (I : Set ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    cylinder I s x ω = RealRadiusCutoff.cylinder ((fun r : ℝ => r + 2) ⁻¹' I) s x ω := by
  unfold cylinder RealRadiusCutoff.cylinder
  apply Finset.sum_congr rfl
  intro i _hi
  rw [activeAt_iff_dual_activeAt]

theorem cylinder_Iic_eq_dual (L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    cylinder (Iic L) s x ω = RealRadiusCutoff.cylinder (Iic (L - 2)) s x ω := by
  rw [cylinder_eq_dual_cylinder, preimage_add_two_Iic]

theorem cylinder_Ioc_eq_dual (R L : ℝ) (s : Finset OddFaceIndex)
    (x : Lattice) (ω : Environment) :
    cylinder (Ioc R L) s x ω =
      RealRadiusCutoff.cylinder (Ioc (R - 2) (L - 2)) s x ω := by
  rw [cylinder_eq_dual_cylinder, preimage_add_two_Ioc]

/-- The exact planar-radius field on the two checkerboard phases, for a
finite box covering all selected radii. -/
def phaseField (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1)) :
    BoundedCovariantPhaseFaceField :=
  RealRadiusCutoff.phaseField ((fun r : ℝ => r + 2) ⁻¹' I) M hI

theorem phaseField_apply_eq_cylinder (I : Set ℝ) (M : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (σ : Phase) (ω : Environment) (x : Lattice) :
    (phaseField I M hI).toFun σ ω x =
      cylinder I (candidates M (x - phaseAnchor σ)) (x - phaseAnchor σ)
        (translate (phaseAnchor σ) ω) := by
  rw [cylinder_eq_dual_cylinder]
  rfl

/-- A uniform moment bound for the planar cutoff on the arrow law holds at
each phase and therefore on the phase-augmented law. -/
theorem integral_phaseField_pow_le (D : StationaryModel) (I : Set ℝ) (M n : ℕ)
    (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    {C : ℝ} (hC : ∀ x : Lattice,
      (∫ ω, cylinder I (candidates M x) x ω ^ n ∂D.π) ≤ C) (x : Lattice) :
    (∫ b : PhaseAugmented.Ω, (phaseField I M hI).toFun b.2 b.1 x ^ n ∂law D) ≤ C := by
  let F := phaseField I M hI
  let g (b : PhaseAugmented.Ω) := F.toFun b.2 b.1 x ^ n
  have hg : Measurable g := by
    apply measurable_from_prod_countable_left
    intro σ
    exact (F.measurable_toFun σ x).pow_const n
  have hi : Integrable g (law D) := by
    apply Integrable.of_bound hg.aestronglyMeasurable (F.bound ^ n)
    apply ae_of_all
    intro b
    rw [show ‖g b‖ = ‖F.toFun b.2 b.1 x‖ ^ n by exact norm_pow _ _]
    exact pow_le_pow_left₀ (norm_nonneg _) (F.norm_le b.2 b.1 x) n
  change (∫ b, g b ∂law D) ≤ C
  rw [integral_prod_symm _ hi]
  calc
    _ ≤ ∫ _ : Phase, C ∂phaseLaw := by
      apply integral_mono hi.integral_prod_right (integrable_const _)
      intro σ
      let y := x - phaseAnchor σ
      simp only [g, F, phaseField_apply_eq_cylinder]
      exact (MeasurePreserving.integral_comp' (f := translateEquiv (phaseAnchor σ))
        (D.stationary (phaseAnchor σ)) (fun ω => cylinder I (candidates M y) y ω ^ n)).trans_le (hC y)
    _ = C := by simp

/-- The difference of two cumulative planar cutoffs at a face is the
interval cutoff at that face. -/
theorem phaseField_Ioc_eq_sub_Iic {L L' : ℝ} (hLL' : L ≤ L') {M : ℕ}
    (hM : L' - 2 ≤ (M : ℝ) + 1) (σ : Phase) (ω : Environment) (x : Lattice) :
    (phaseField (Ioc L L') M
        (by rw [preimage_add_two_Ioc]; exact fun _ h => (mem_Ioc.mp h).2.trans hM)).toFun σ ω x =
      (phaseField (Iic L') M
        (by rw [preimage_add_two_Iic]; exact Iic_subset_Iic.mpr hM)).toFun σ ω x -
      (phaseField (Iic L) M
        (by
          rw [preimage_add_two_Iic]
          exact Iic_subset_Iic.mpr ((sub_le_sub_right hLL' 2).trans hM))).toFun σ ω x := by
  simp only [phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual, cylinder_Ioc_eq_dual]
  linarith only [RealRadiusCutoff.cylinder_Iic_union_Ioc (sub_le_sub_right hLL' 2)
    (candidates M (x - phaseAnchor σ)) (x - phaseAnchor σ)
    (translate (phaseAnchor σ) ω)]

end
end SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

namespace SquareIce.Analysis.RealPlanarRadiusSpectral

open MeasureTheory SquareIce.InfiniteVolume
open PhaseAugmented ComponentBandBridge ComponentBandBridge.RealPlanarRadiusCutoff
open AugmentedCutoffSpectral RealRadiusCutoffSpectral

noncomputable section

/-- The planar-radius observable at a translated face. -/
theorem translateLp_planarObservable (D : StationaryModel)
    {I : Set ℝ} {M : ℕ} (hI : (fun r : ℝ => r + 2) ⁻¹' I ⊆ Iic ((M : ℝ) + 1))
    (x : Lattice) :
    translateLp D 2 x (planarObservable D I M hI) =ᵐ[law D]
      fun b => (cylinder I (RealRadiusCutoff.candidates M (x - phaseAnchor b.2))
        (x - phaseAnchor b.2) (translate (phaseAnchor b.2) b.1) : ℂ) := by
  filter_upwards [translateLp_fieldObservable D (phaseField I M hI) x] with b hb
  calc
    _ = ((phaseField I M hI).toFun b.2 b.1 x : ℂ) := hb
    _ = _ := by rw [phaseField_apply_eq_cylinder]

end
end SquareIce.Analysis.RealPlanarRadiusSpectral
