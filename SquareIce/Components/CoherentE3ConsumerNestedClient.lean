import SquareIce.Components.CoherentE3Consumer
import SquareIce.Components.CoherentE3NestedClient

/-!
# Actual normalized-band covariance on the nested finite flip fibre

This client instantiates the coherent finite consumer on the two active,
non-singleton radius-three/radius-five components. It also proves that the
child's actual unsigned band coefficient is nonzero at the inner seed for the
child's own radius band. Everything is a finite selected-field-fibre statement;
there is no stationary, DLR, torus, or weak-limit assertion here.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Classical
open SquareIce Components InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer.NestedClient

open CoherentE3 NestedTent ComponentNormalized E3Integrity
open CoherentE3.HeightEnsembleBridge
open CoherentE3.NestedClient
open UnsignedCovariance HeightEnsembleBridge

noncomputable section

/-- Half the actual child dual radius, placing that child in the open-closed
radius band `(nestedChildScale, 2 * nestedChildScale]`. -/
noncomputable def nestedChildScale : ℝ :=
  dualRadius height seedChild finite_child / 2

lemma nestedChildScale_pos : 0 < nestedChildScale := by
  have hr := one_le_dualRadius height seedChild finite_child
  unfold nestedChildScale
  linarith

private lemma selectedField_baseEnvironment :
    selectedField baseEnvironment = fun u => nestedSelectedGeometry u.1 := by
  funext u
  change evenSpin (normalizedHeight baseEnvironment) u.1 = nestedSelectedGeometry u.1
  rw [normalizedHeight_baseEnvironment]
  rfl

private lemma selectedField_nested_condition_base
    (h : (nestedEnsemble.condition nestedSelectedGeometry).Config) :
    selectedField (environment h.1) = selectedField baseEnvironment := by
  rw [selectedField_eq_of_mem_condition nestedEnsemble nestedSelectedGeometry h,
    selectedField_baseEnvironment]

private lemma nested_condition_componentPotential_child
    (h : (nestedEnsemble.condition nestedSelectedGeometry).Config)
    (hC : (complementComponent (normalizedHeight (environment h.1)) seedChild).Finite)
    (z : Lattice) :
    componentPotential (normalizedHeight (environment h.1)) seedChild hC z =
      componentPotential height seedChild finite_child z := by
  have hbaseC : (complementComponent (normalizedHeight baseEnvironment) seedChild).Finite := by
    rw [normalizedHeight_baseEnvironment]
    exact finite_child
  have hp := componentPotential_eq_of_selectedField_eq
    (selectedField_nested_condition_base h) seedChild hC hbaseC z
  simpa only [normalizedHeight_baseEnvironment] using hp

private lemma nested_condition_dualRadius_child
    (h : (nestedEnsemble.condition nestedSelectedGeometry).Config)
    (hC : (complementComponent (normalizedHeight (environment h.1)) seedChild).Finite) :
    dualRadius (normalizedHeight (environment h.1)) seedChild hC =
      dualRadius height seedChild finite_child := by
  have hbaseC : (complementComponent (normalizedHeight baseEnvironment) seedChild).Finite := by
    rw [normalizedHeight_baseEnvironment]
    exact finite_child
  have hr := dualRadius_eq_of_selectedField_eq
    (selectedField_nested_condition_base h) seedChild hC hbaseC
  simpa only [normalizedHeight_baseEnvironment] using hr

/-- On every conditioned reversal, the actual non-singleton child component
is active at the inner marked face in its literal normalized radius band. -/
theorem nested_childRadiusActive
    (h : (nestedEnsemble.condition nestedSelectedGeometry).Config) :
    RadiusActiveAt nestedChildScale
      (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).1
      seedInner (environment h.1) := by
  let hC := goodSeeds_markedSeeds (nestedEnsemble.condition nestedSelectedGeometry) h
    (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).1
    (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).2
  change (complementComponent (normalizedHeight (environment h.1)) seedChild).Finite at hC
  have hp := nested_condition_componentPotential_child h hC seedInner
  have hr := nested_condition_dualRadius_child h hC
  refine ⟨hC, ?_, ?_, ?_⟩
  · change componentPotential (normalizedHeight (environment h.1)) seedChild hC seedInner ≠ 0
    rw [hp]
    exact inner_child_active_at_inner_face.2
  · change nestedChildScale < dualRadius (normalizedHeight (environment h.1)) seedChild hC
    rw [hr]
    have hrpos := one_le_dualRadius height seedChild finite_child
    unfold nestedChildScale
    linarith
  · change dualRadius (normalizedHeight (environment h.1)) seedChild hC ≤
      2 * nestedChildScale
    rw [hr]
    unfold nestedChildScale
    linarith

/-- The corresponding sign-free normalized summand is actually nonzero, so
the two-component covariance client has an active nonconstant band mechanism
rather than an empty-radius or zero-potential instantiation. -/
theorem nested_childUnsignedSummand_ne_zero
    (h : (nestedEnsemble.condition nestedSelectedGeometry).Config) :
    unsignedNormalizedSummand
      (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).1
      seedInner (environment h.1) ≠ 0 := by
  let hC := goodSeeds_markedSeeds (nestedEnsemble.condition nestedSelectedGeometry) h
    (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).1
    (markedIndex (nestedEnsemble.condition nestedSelectedGeometry) false).2
  change (complementComponent (normalizedHeight (environment h.1)) seedChild).Finite at hC
  have hp := nested_condition_componentPotential_child h hC seedInner
  have hpne : componentPotential (normalizedHeight (environment h.1))
      seedChild hC seedInner ≠ 0 := by
    rw [hp]
    exact inner_child_active_at_inner_face.2
  have hm : (0 : ℝ) <
      (componentMultiplicity (normalizedHeight (environment h.1)) seedChild : ℝ) := by
    exact_mod_cast componentMultiplicity_pos hC
  unfold unsignedNormalizedSummand
  change (componentMultiplicity (normalizedHeight (environment h.1)) seedChild : ℝ)⁻¹ *
    (componentPotentialOrZero (normalizedHeight (environment h.1))
      seedChild seedInner : ℝ) ≠ 0
  rw [componentPotentialOrZero_of_finite hC]
  apply mul_ne_zero
  · exact inv_ne_zero (ne_of_gt hm)
  · exact_mod_cast hpne

section MeasureClient

local instance coherentConsumerConditionMeasurableSpace : MeasurableSpace
    (nestedEnsemble.condition nestedSelectedGeometry).Config := ⊤

/-- The normalized uniform measure on the nonempty four-flip fibre identifies
the actual native band product with its fair physical-component resampling and
with the unsigned kernel, including both integrability witnesses. -/
theorem nested_native_bandProduct_covariance (tm tn : ℝ) (x y : Lattice) :
    let μ := (PMF.uniformOfFintype
      (nestedEnsemble.condition nestedSelectedGeometry).Config).toMeasure
    Integrable
        (fun h : (nestedEnsemble.condition nestedSelectedGeometry).Config =>
          normalizedRadiusCylinder tm
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) x
              (environment h.1) *
            normalizedRadiusCylinder tn
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) y
              (environment h.1)) μ ∧
      Integrable
        (fun h : (nestedEnsemble.condition nestedSelectedGeometry).Config =>
          (𝔼 ε : physicalComponents
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
              (goodSeeds_markedSeeds
                (nestedEnsemble.condition nestedSelectedGeometry) h) → Bool,
            conditionalNormalizedBand tm
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) x ε *
              conditionalNormalizedBand tn
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) y ε)) μ ∧
      (∫ h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
          normalizedRadiusCylinder tm
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) x
              (environment h.1) *
            normalizedRadiusCylinder tn
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry)) y
              (environment h.1) ∂μ) =
        ∫ h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
          (𝔼 ε : physicalComponents
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
              (goodSeeds_markedSeeds
                (nestedEnsemble.condition nestedSelectedGeometry) h) → Bool,
            conditionalNormalizedBand tm
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) x ε *
              conditionalNormalizedBand tn
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) y ε) ∂μ ∧
      (∫ h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
          (𝔼 ε : physicalComponents
              (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
              (goodSeeds_markedSeeds
                (nestedEnsemble.condition nestedSelectedGeometry) h) → Bool,
            conditionalNormalizedBand tm
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) x ε *
              conditionalNormalizedBand tn
                (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
                (goodSeeds_markedSeeds
                  (nestedEnsemble.condition nestedSelectedGeometry) h) y ε) ∂μ) =
        ∫ h : (nestedEnsemble.condition nestedSelectedGeometry).Config,
          unsignedCrossKernel tm tn
            (markedSeeds (nestedEnsemble.condition nestedSelectedGeometry))
            (goodSeeds_markedSeeds
              (nestedEnsemble.condition nestedSelectedGeometry) h) x y ∂μ := by
  exact integral_conditioned_native_bandProduct
    nestedEnsemble nestedSelectedGeometry tm tn x y

end MeasureClient

end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer.NestedClient
