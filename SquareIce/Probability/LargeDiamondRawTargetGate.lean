import SquareIce.Probability.DeepCellFullCellPhaseMixtureClient

/-!
# Raw target gate after the large-diamond colour-fibre decomposition

The large-diamond limit already has an independent uniform colour fibre.
Consequently, identifying its raw three-colour law with the canonical raw
balanced law is equivalent to identifying only the anchored native-arrow law.
No entropy, uniqueness, Gibbs, or even-torus assertion is used in this
reduction.  The last theorem transports an anchored-arrow identification to
the actual full-cell phase-mixture convergence statement.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.RawTargetGate

open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedHistoryPhase
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Client

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- The raw three-colour field obtained from an anchored environment and an
independent colour shift. -/
def rawShiftedColoring (p : Environment × ZMod 3) : Lattice → ZMod 3 :=
  (shiftedIceColoring p).1

lemma measurable_rawShiftedColoring : Measurable rawShiftedColoring := by
  exact measurable_subtype_coe.comp coloringIceMeasurableEquiv.measurable

/-- The independently shifted proper law, after forgetting properness, is the
direct image of the native law times the uniform colour law. -/
theorem map_rawShiftedColoring_product (ν : ProbabilityMeasure Environment) :
    (ν.prod uniformShiftProbability).map
      measurable_rawShiftedColoring.aemeasurable =
    (shiftedColoringLaw ν).map measurable_subtype_coe.aemeasurable := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map rawShiftedColoring
      ((ν : Measure Environment).prod uniformShiftMeasure) =
    Measure.map (Subtype.val : ProperColoring → Lattice → ZMod 3)
      (Measure.map shiftedIceColoring
        ((ν : Measure Environment).prod uniformShiftMeasure))
  rw [Measure.map_map measurable_subtype_coe measurable_shiftedIceColoring]
  rfl

/-- The canonical intended raw balanced law is literally the image of
`E.law ⊗ Unif{0,1,2}` under the raw colouring dictionary. -/
theorem rawBalancedColoringLaw_eq_map_product (E : E1.BalancedPlaneLimit) :
    BalancedColoringExterior.rawBalancedColoringLaw E =
      (E.law.prod uniformShiftProbability).map
        measurable_rawShiftedColoring.aemeasurable := by
  exact (map_rawShiftedColoring_product E.law).symm

/-- The proper-subtype embedding reflects equality of raw laws. -/
theorem map_val_eq_map_val_iff {μ ν : ProbabilityMeasure ProperColoring} :
    μ.map measurable_subtype_coe.aemeasurable =
      ν.map measurable_subtype_coe.aemeasurable ↔ μ = ν := by
  constructor
  · intro h
    apply ProbabilityMeasure.toMeasure_injective
    apply properColoringEmbedding.map_injective
    exact congrArg ProbabilityMeasure.toMeasure h
  · intro h
    rw [h]

/-- Any proper large-diamond limit representing a supplied padded limit has
exactly that supplied raw law. -/
theorem map_val_eq_of_largeDiamondLimits
    (a₀ : ZMod 3) {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {μ : ProbabilityMeasure ProperColoring}
    (hπ : Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π))
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    μ.map measurable_subtype_coe.aemeasurable = π := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed)
    μ hμ continuous_subtype_val
  exact tendsto_nhds_unique hmap (rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ)

/-- The actual raw large-diamond target is the direct image of its anchored
native-arrow law times an independent uniform colour. -/
theorem rawLimit_eq_rawShifted_product {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π) :
    π = ((anchoredEnvironmentLaw μ).prod uniformShiftProbability).map
      measurable_rawShiftedColoring.aemeasurable := by
  calc
    π = μ.map measurable_subtype_coe.aemeasurable := hμπ.symm
    _ = (shiftedColoringLaw (anchoredEnvironmentLaw μ)).map
        measurable_subtype_coe.aemeasurable := by
      rw [← coloringLaw_eq_shifted_anchored_of_largeDiamondLimit S a₀ hμ]
    _ = ((anchoredEnvironmentLaw μ).prod uniformShiftProbability).map
        measurable_rawShiftedColoring.aemeasurable :=
      (map_rawShiftedColoring_product (anchoredEnvironmentLaw μ)).symm

/-- Local mixing alone supplies an actual padded/proper limit pair and its
raw independent-colour product decomposition. -/
theorem exists_largeDiamond_rawTarget_product {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ (π : ProbabilityMeasure (Lattice → ZMod 3))
      (μ : ProbabilityMeasure ProperColoring),
      Tendsto (fun n => (largeDiamondField n).paddedLaw a₀) atTop (𝓝 π) ∧
      Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ) ∧
      μ.map measurable_subtype_coe.aemeasurable = π ∧
      π = ((anchoredEnvironmentLaw μ).prod uniformShiftProbability).map
        measurable_rawShiftedColoring.aemeasurable := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    exists_largeDiamondLimit_coherentPhase S a₀
  have hμπ := map_val_eq_of_largeDiamondLimits a₀ hπ hμ
  exact ⟨π, μ, hπ, hμ, hμπ, rawLimit_eq_rawShifted_product S a₀ hμ hμπ⟩

/-- **Exact residual for raw target identification.**  The uniform colour
fibre is already proved.  Thus the raw large-diamond law is the canonical raw
balanced law if and only if its anchored native-arrow law is `E.law`. -/
theorem rawLimit_eq_rawBalanced_iff_anchored {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π)
    (E : E1.BalancedPlaneLimit) :
    π = BalancedColoringExterior.rawBalancedColoringLaw E ↔
      anchoredEnvironmentLaw μ = E.law := by
  rw [← hμπ]
  change μ.map measurable_subtype_coe.aemeasurable =
      (BalancedColoringExterior.balancedColoringLaw E).map
        measurable_subtype_coe.aemeasurable ↔ _
  rw [map_val_eq_map_val_iff]
  change μ = shiftedColoringLaw E.law ↔ anchoredEnvironmentLaw μ = E.law
  apply eq_shiftedColoringLaw_iff
  intro t
  exact (measurePreserving_colorTranslation_of_largeDiamondLimit S t a₀ hμ).map_eq

/-- Full-cell convergence to the intended raw balanced cylinders needs only
the anchored-arrow identification, not a separate colour-phase argument. -/
theorem tendsto_scaledFullCellPhaseMixture_rawBalanced_real_of_anchored
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ)
    (E₁ : E1.BalancedPlaneLimit) (N : ℕ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    {μ : ProbabilityMeasure ProperColoring}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (hμE : anchoredEnvironmentLaw μ = E₁.law)
    (i j : Fin 2)
    (A : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hA : MeasurableSet A) :
    Tendsto (fun k : ℕ => (scaledFullCellPhaseMixture N k i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real A)
      atTop (𝓝 ((BalancedColoringExterior.rawBalancedColoringLaw E₁ :
        Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ))
          (cellSign (j.val : ℤ))) A))) := by
  have hμπ := map_val_eq_of_largeDiamondLimits a₀ hπ hμ
  have hπE : π = BalancedColoringExterior.rawBalancedColoringLaw E₁ :=
    (rawLimit_eq_rawBalanced_iff_anchored S a₀ hμ hμπ E₁).2 hμE
  rw [← hπE]
  exact tendsto_scaledFullCellPhaseMixture_real S N a₀ hπ i j A hA

end

end SquareIce.RaySpinka.RawTargetGate
