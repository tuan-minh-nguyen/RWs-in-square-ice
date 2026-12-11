import SquareIce.Components.RealRadiusCutoff
import SquareIce.TorusLimit.PlanarDualRadius

/-!
# Selection by the radius of the filled planar region

We express the normalized sum for the manuscript's planar radius using the
verified lattice-radius field and the two-unit change in the radius.
-/

open scoped BigOperators
open Classical Metric Set

namespace SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

open SquareIce.Components SquareIce.InfiniteVolume SquareIce.TorusLimit
open ComponentNormalized RealRadiusCutoff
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
