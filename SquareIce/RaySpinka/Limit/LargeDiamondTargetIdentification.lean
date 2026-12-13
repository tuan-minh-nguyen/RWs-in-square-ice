import SquareIce.RaySpinka.Limit.QuadFullCellRecombination

set_option warningAsError true
set_option autoImplicit false

/-!
# The proper-colouring law of the large-diamond limit

We compare the actual random-phase reflected approximants with the
large-diamond limit on positive squares. For each fixed deep margin, the
excluded fraction vanishes as the width tends to infinity along the entropy
sequence. We then send the deep margin to infinity using finite local mixing.
Stationarity determines the full law from the positive-square marginals.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.LargeDiamondTargetIdentification

open FiniteNativeLawBridge AlternatingBoundaryCount
open ProtectedHistoryTranslation ProtectedIteration.SourceProcess
open ProperLimitIdentification QuadReflectedAlternating QuadMaxEntropy
open TranslatedLocalMixing.DeepPhase TranslatedLocalMixing.DeepPhase.FullCell
open QuadFullCellRecombination StationaryRawCylinderExtension
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.CommonLimit.Bridge

private lemma tendsto_fixedCellResidualDensity_entropySquareSide (n : ℕ) :
    Tendsto (fun k => fixedCellResidualDensity (entropySquareSide k) n)
      atTop (𝓝 1) := by
  have hsmall := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    (((2 * n + 1 : ℕ) : ℝ))).comp tendsto_entropySquareSide
  have h : Tendsto (fun k => (1 - (((2 * n + 1 : ℕ) : ℝ) /
      (entropySquareSide k : ℝ))) ^ 2) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, sub_zero, one_pow] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall).pow 2
  apply h.congr'
  filter_upwards [tendsto_entropySquareSide.eventually_ge_atTop (2 * n + 1)] with k hk
  exact (fixedCellResidualDensity_eq_one_sub hk).symm

private lemma rawAxisSignLaw_eq_of_largeDiamondLimit
    {μ : ProbabilityMeasure ProperColoring} {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π)
    (sx sy : Bool) : rawAxisSignLaw sx sy π = π := by
  have h := measurePreserving_axisSignColoring_largeDiamondLimit sx sy hμ
  have hmap : μ.map (measurable_axisSignColoring sx sy).aemeasurable = μ :=
    ProbabilityMeasure.toMeasure_injective h.map_eq
  rw [← hμπ, rawAxisSignLaw_map_subtype_val, hmap]

private lemma signedBox_cylinder_real_eq_positiveSquare
    (π : ProbabilityMeasure (Lattice → ZMod 3)) (N : ℕ) (sx sy : Bool)
    {E : Set (positiveSquare N → ZMod 3)} (hE : MeasurableSet E)
    (hcov : rawAxisSignLaw sx sy π = π) :
    (π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N sx sy) (positiveSquareReindex N sx sy ⁻¹' E)) =
      (π : Measure (Lattice → ZMod 3)).real (cylinder (positiveSquare N) E) := by
  have hR := measurable_positiveSquareReindex (A := ZMod 3) N sx sy
  calc
    _ = (M7.FieldLaw.ambientMarginal π (signedBox N sx sy) :
        Measure (signedBox N sx sy → ZMod 3)).real
        (positiveSquareReindex N sx sy ⁻¹' E) :=
      (ambientMarginal_real_cylinder π _ (hR hE)).symm
    _ = (((M7.FieldLaw.ambientMarginal π (signedBox N sx sy)).map hR.aemeasurable :
        ProbabilityMeasure (positiveSquare N → ZMod 3)) :
        Measure (positiveSquare N → ZMod 3)).real E :=
      (map_measureReal_apply hR hE).symm
    _ = _ := by
      rw [map_signedBoxMarginal_positiveSquareReindex_of_covariant π N sx sy hcov,
        ambientMarginal_real_cylinder π E hE]

set_option maxHeartbeats 800000 in
/-- The actual large-diamond proper limit agrees with the actual reflected
maximal-entropy approximants' limit. We use only finite local mixing for the
comparison and stationarity of the latter limit. -/
theorem largeDiamondLimit_eq_quadEntropyLimit
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {μ ν : ProbabilityMeasure ProperColoring}
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (hμπ : μ.map measurable_subtype_coe.aemeasurable = π)
    (hν : Tendsto quadEntropyApproximant atTop (𝓝 ν))
    (hstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) ν) :
    μ = ν := by
  let τ : ProbabilityMeasure (Lattice → ZMod 3) :=
    ν.map measurable_subtype_coe.aemeasurable
  have hτstat : RawStationary τ := rawStationary_map_subtype_val ν hstat
  have hπstat : RawStationary π := by
    rw [← hμπ]
    exact rawStationary_map_subtype_val μ
      (fun z => measurePreserving_nativeColorTranslate_of_largeDiamondLimit S z a₀ hμ)
  have hτ : Tendsto (fun k => (quadEntropyApproximant k).map
      measurable_subtype_coe.aemeasurable) atTop (𝓝 τ) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν continuous_subtype_val
  have hsq (N : ℕ) : M7.FieldLaw.ambientMarginal τ (positiveSquare N) =
      M7.FieldLaw.ambientMarginal π (positiveSquare N) := by
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro E hE
    apply (measureReal_eq_measureReal_iff).mp
    rw [ambientMarginal_real_cylinder τ E hE, ambientMarginal_real_cylinder π E hE]
    apply dist_eq_zero.mp
    apply le_antisymm ?_ dist_nonneg
    let A : Set (Lattice → ZMod 3) := cylinder (positiveSquare N) E
    let C : ℝ := (((N + 1) ^ 2 : ℕ) : ℝ)
    have hrate : Tendsto (fun l => C * ρ (l + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using
        (S.rate.tendsto_zero.comp (tendsto_add_atTop_nat 1)).const_mul C
    apply le_of_tendsto_of_tendsto' (tendsto_const_nhds (f := atTop)) hrate
    intro l
    let n := N + l + 1
    have hdist := (tendsto_real_cylinder_of_tendsto hτ E).dist
      (tendsto_const_nhds (x := (π : Measure (Lattice → ZMod 3)).real A))
    have hdensity := tendsto_fixedCellResidualDensity_entropySquareSide n
    have hbound : Tendsto (fun k => fixedCellResidualDensity (entropySquareSide k) n *
        (C * ρ (l + 1)) + (1 - fixedCellResidualDensity (entropySquareSide k) n))
        atTop (𝓝 (C * ρ (l + 1))) := by
      simpa only [one_mul, sub_self, add_zero] using
        (hdensity.mul (tendsto_const_nhds (x := C * ρ (l + 1)))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hdensity)
    apply le_of_tendsto_of_tendsto hdist hbound
    filter_upwards [tendsto_entropySquareSide.eventually_ge_atTop (2 * n + 2)] with k hk
    rw [show
      (((quadEntropyApproximant k).map measurable_subtype_coe.aemeasurable :
        ProbabilityMeasure (Lattice → ZMod 3)) : Measure (Lattice → ZMod 3)).real A =
        (quadReflectedAlternatingLaw (entropySquareSide k)
          (quadEntropySquareSide_pos k) : Measure ProperColoring).real
          (Subtype.val ⁻¹' A) from
      map_measureReal_apply measurable_subtype_coe (hE.cylinder (positiveSquare N))]
    rw [quadReflectedAlternatingLaw_positiveSquare_real_eq_fullCell_expect
      (entropySquareSide k) N n hk E hE]
    apply dist_fintypeExpect_le
    intro ij
    let sx := cellSign (ij.1.val : ℤ)
    let sy := cellSign (ij.2.val : ℤ)
    have hR := measurable_positiveSquareReindex (A := ZMod 3) N sx sy
    have ha := fullCellPhaseMixture_dist_largeDiamondLimit_real S
      (M := entropySquareSide k) (N := N) (n := n) (k := N)
      (by dsimp [n]; omega) le_rfl (by dsimp [n]; omega) hk a₀ hπ ij.1 ij.2
      (positiveSquareReindex N sx sy ⁻¹' E) (hR hE)
    rw [signedBox_cylinder_real_eq_positiveSquare π N sx sy hE
      (rawAxisSignLaw_eq_of_largeDiamondLimit hμ hμπ sx sy)] at ha
    simpa only [A, C, show n - N = l + 1 by dsimp [n]; omega] using ha
  have hraw := eq_of_rawStationary_of_ambientMarginal_positiveSquare hτstat hπstat hsq
  apply ProbabilityMeasure.toMeasure_injective
  apply NativeColoringCoupling.properColoringEmbedding.map_injective
  exact congrArg ProbabilityMeasure.toMeasure (hμπ.trans hraw.symm)

/-- With the cited finite local-mixing and maximal-entropy uniqueness inputs,
the actual large-diamond proper-colouring laws converge to the independently
shifted common rectangular arrow law. -/
theorem tendsto_largeDiamond_shifted_rectangularLaw
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) (a₀ : ZMod 3) :
    Tendsto (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed)
      atTop (𝓝 (shiftedColoringLaw H.law)) := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  obtain ⟨μ, hμ, hμπ⟩ := exists_properColoringLimit_of_tendsto_map_val
    (fun n => extendedColoringProbability (sourceLargeDiamond 0 n).enclosed)
    (rawLargeDiamond_tendsto_of_paddedLimit a₀ hπ)
  obtain ⟨ν, hmax, hν⟩ := exists_isMaxEntropyColoringLaw_and_tendsto_quadEntropyApproximant U
  have hμν := largeDiamondLimit_eq_quadEntropyLimit S a₀ hπ hμ hμπ hν hmax.1
  have hνH := U.eq_of_isMaxEntropyColoringLaw hmax
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)
  rwa [hμν, hνH] at hμ

end SquareIce.RaySpinka.LargeDiamondTargetIdentification
