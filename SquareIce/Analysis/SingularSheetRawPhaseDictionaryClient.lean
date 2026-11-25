import SquareIce.Analysis.SingularSheetRawPhaseDictionary
import SquareIce.Components.ActualFiniteOrbitBand

/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# A nonzero finite-orbit client of the cutoff-one raw/phase dictionary

The vertical origin arrow on the existing four-torus defect orbit has two
horizontal translates whose difference is two at a positive-mass witness.  Its
cutoff-one phase-sector images are therefore nonzero.  This is a fixed finite
translation orbit, not an identification with the full-plane Gibbs law.
-/

open scoped BigOperators Topology Real ComplexConjugate ENNReal NNReal InnerProductSpace
open Filter MeasureTheory Set Complex AddCircle

namespace DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client

open DiscreteMikhlin DiscreteMikhlin.SingularApproximation
open DiscreteMikhlin.SingularSheetApproximation
open DiscreteMikhlin.SingularSheetRawBridge
open DiscreteMikhlin.SingularSheetRawPhaseDictionary
open SquareIce SquareIce.MassiveMultiplier SquareIce.FiniteOrbitExample
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.StationaryModel SquareIce.Environment

noncomputable section

/-- The vertical origin arrow as a complex bounded observable. -/
def verticalOriginArrow (ω : Environment) : ℂ := (arrow 1 ω 0 : ℂ)

lemma measurable_verticalOriginArrow : Measurable verticalOriginArrow :=
  measurable_arrowComplex 1 0

lemma norm_verticalOriginArrow (ω : Environment) : ‖verticalOriginArrow ω‖ ≤ 1 :=
  (norm_arrowComplex 1 ω 0).le

/-- Its canonical representative in the base stationary-model Hilbert space. -/
noncomputable def verticalOriginArrowL2 (D : StationaryModel) : D.H :=
  D.boundedLp 2 measurable_verticalOriginArrow 1 norm_verticalOriginArrow

lemma coeFn_verticalOriginArrowL2 (D : StationaryModel) :
    verticalOriginArrowL2 D =ᵐ[D.π] verticalOriginArrow :=
  D.coeFn_boundedLp 2 measurable_verticalOriginArrow 1 norm_verticalOriginArrow

private lemma coeFn_base_cutoffOne_difference (D : StationaryModel) :
    ((D.translateL (step 0) (verticalOriginArrowL2 D) -
      D.translateL (-step 0) (verticalOriginArrowL2 D) : D.H) : Environment → ℂ) =ᵐ[D.π]
      fun ω => verticalOriginArrow (translate (step 0) ω) -
        verticalOriginArrow (translate (-step 0) ω) := by
  filter_upwards [Lp.coeFn_sub
      (D.translateL (step 0) (verticalOriginArrowL2 D))
      (D.translateL (-step 0) (verticalOriginArrowL2 D)),
    D.coeFn_translateL (step 0) (verticalOriginArrowL2 D),
    D.coeFn_translateL (-step 0) (verticalOriginArrowL2 D),
    D.ae_translate (step 0) (coeFn_verticalOriginArrowL2 D),
    D.ae_translate (-step 0) (coeFn_verticalOriginArrowL2 D)]
    with ω hsub hp hm hvp hvm
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hp, hm, hvp, hvm]

/-- Ordinary kernel reduction evaluates the two translated vertical arrows at
the base defect-orbit environment. -/
theorem verticalOriginArrow_difference_sampleEnv_zero :
    arrow 1 (translate (step 0) (sampleEnv 0)) 0 -
      arrow 1 (translate (-step 0) (sampleEnv 0)) 0 = 2 := by
  decide

private lemma verticalOriginArrow_sampleEnv_zero_ne_zero :
    verticalOriginArrow (translate (step 0) (sampleEnv 0)) -
      verticalOriginArrow (translate (-step 0) (sampleEnv 0)) ≠ 0 := by
  intro h
  unfold verticalOriginArrow at h
  have hz : arrow 1 (translate (step 0) (sampleEnv 0)) 0 -
      arrow 1 (translate (-step 0) (sampleEnv 0)) 0 = 0 := by
    exact_mod_cast h
  have htwo := verticalOriginArrow_difference_sampleEnv_zero
  omega

/-- The base-space expression appearing in both phase-sector formulas is
nonzero on the actual finite defect-orbit model. -/
theorem base_cutoffOne_verticalOriginArrow_ne_zero :
    model.translateL (step 0) (verticalOriginArrowL2 model) -
      model.translateL (-step 0) (verticalOriginArrowL2 model) ≠ 0 := by
  intro hw
  have hw0 : ((model.translateL (step 0) (verticalOriginArrowL2 model) -
      model.translateL (-step 0) (verticalOriginArrowL2 model) : model.H) : Environment → ℂ) =ᵐ[model.π]
      (fun _ => (0 : ℂ)) := by
    rw [hw]
    exact Lp.coeFn_zero ℂ 2 model.π
  have hae := (coeFn_base_cutoffOne_difference model).symm.trans hw0
  change ∀ᵐ ω ∂orbitMeasure, verticalOriginArrow (translate (step 0) ω) -
    verticalOriginArrow (translate (-step 0) ω) = 0 at hae
  have htorus : (fun z : Torus.Vertex 4 => verticalOriginArrow (translate (step 0) (sampleEnv z)) -
      verticalOriginArrow (translate (-step 0) (sampleEnv z))) =ᵐ[orbitUniform]
      (fun _ => (0 : ℂ)) :=
    ae_of_ae_map measurable_sampleEnv.aemeasurable hae
  change ∀ᵐ z ∂orbitUniform, verticalOriginArrow (translate (step 0) (sampleEnv z)) -
    verticalOriginArrow (translate (-step 0) (sampleEnv z)) = 0 at htorus
  rw [ae_iff] at htorus
  have hsingleton : orbitUniform {0} = 0 := by
    apply measure_mono_null (Set.singleton_subset_iff.mpr ?_) htorus
    exact verticalOriginArrow_sampleEnv_zero_ne_zero
  rw [orbitUniform, PMF.toMeasure_uniformOfFintype_apply _
    (measurableSet_singleton (0 : Torus.Vertex 4))] at hsingleton
  simp at hsingleton

/-- The phase-odd cutoff-one image is nonzero on this concrete model. -/
theorem phase_cutoffOne_odd_verticalOriginArrow_ne_zero :
    RowTransferenceL2.phaseSeries model (truncatedSheetKernel 1)
      (oddLift model (verticalOriginArrowL2 model)) ≠ 0 := by
  rw [phaseSeries_truncatedSheetKernel_one_oddLift]
  intro h
  have hn := (oddLift model).injective
    (show oddLift model (-(model.translateL (step 0) (verticalOriginArrowL2 model) -
      model.translateL (-step 0) (verticalOriginArrowL2 model))) = oddLift model 0 by
        simpa using h)
  exact base_cutoffOne_verticalOriginArrow_ne_zero (neg_eq_zero.mp hn)

/-- The phase-even cutoff-one image is also nonzero on the same model. -/
theorem phase_cutoffOne_even_verticalOriginArrow_ne_zero :
    RowTransferenceL2.phaseSeries model (truncatedSheetKernel 1)
      (evenLift model 2 (verticalOriginArrowL2 model)) ≠ 0 := by
  rw [phaseSeries_truncatedSheetKernel_one_evenLift]
  intro h
  have hn := (evenLift model 2).injective
    (show evenLift model 2 (model.translateL (step 0) (verticalOriginArrowL2 model) -
      model.translateL (-step 0) (verticalOriginArrowL2 model)) = evenLift model 2 0 by
        simpa using h)
  exact base_cutoffOne_verticalOriginArrow_ne_zero hn

/-- The common phase-sector norm is positive, in addition to the generic exact
compatibility equality. -/
theorem phase_cutoffOne_verticalOriginArrow_norm_pos :
    0 < ‖RowTransferenceL2.phaseSeries model (truncatedSheetKernel 1)
      (oddLift model (verticalOriginArrowL2 model))‖ := by
  rw [norm_phaseSeries_truncatedSheetKernel_one_oddLift]
  exact norm_pos_iff.mpr phase_cutoffOne_even_verticalOriginArrow_ne_zero

end

end DiscreteMikhlin.SingularSheetRawPhaseDictionary.Client
