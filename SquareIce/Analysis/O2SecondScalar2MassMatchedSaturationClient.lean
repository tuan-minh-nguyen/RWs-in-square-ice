import SquareIce.Analysis.O2SecondScalar2MassMatchedSaturation
import SquareIce.Analysis.O2SecondScalarMassMatchedSaturationClient
import SquareIce.Analysis.SecondFamilyMassZeroScalarStrongClient

set_option warningAsError true
set_option maxHeartbeats 400000

/-!
# Native clients of the second scaled-scalar saturation

The new obstruction concerns raw operator norm.  We place it beside the
already established fixed-vector strong physical `L²` limit of the same
literal second scalar corrector, on the same augmented model and mass
sequence.  The conjunction rules out upgrading that strong limit to the raw
uniform operator topology; it does not assert a new physical limit or a
mass-zero summable convolution.
-/

open scoped Topology ENNReal
open Filter

namespace SquareIce.MassiveMultiplier.SecondScalar2MassMatchedSaturation.Client

open SquareIce MassiveMultiplier InfiniteVolume
open InfiniteVolume.PhaseAugmented InfiniteVolume.PhaseAugmented.StreamResolvent
open MassiveMultiplier.MassZeroSecondScalarStrong
open MassiveMultiplier.SecondScalarMassMatchedSaturation
open MassiveMultiplier.SecondScalarMassMatchedSaturation.Client
open MassiveMultiplier.SecondScalar2MassMatchedSaturation
open SquareIce.Analysis.AugmentedCutoffSpectral
open SquareIce.TorusLimit

noncomputable section

/-- At mass one the second symbol is saturated at the exact period-one
frequency `(1/6,1)`. -/
theorem norm_periodicSecondSymbol2_one :
    ‖periodicSecondSymbol2 (1 : ℝ) (1 / 6 : ℝ) 1‖ = 1 := by
  rw [← massMatchedFrequency_one]
  exact norm_periodicSecondSymbol2_massMatched (by norm_num) (by norm_num)

/-- Every reciprocal mass `1/(n+1)` lies in the sharp range, so the moving
mass-matched witness gives exact norm one at every index, not only eventually. -/
theorem reciprocalMass_norm_secondFamilyMultiplierOperator2 (n : ℕ) :
    ‖secondFamilyMultiplierOperator2
      (1 / ((n : ℝ) + 1)) (by positivity)‖ = 1 := by
  apply norm_secondFamilyMultiplierOperator2 (by positivity)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  linarith

/-- The reciprocal masses satisfy every premise of the second-coordinate
no-operator-norm-limit obstruction, with normalization `1/(n+1)`. -/
theorem reciprocalMass_not_tendsto_secondFamilyMultiplierOperator2_zero :
    ¬ Tendsto (fun n : ℕ => secondFamilyMultiplierOperator2
      (1 / ((n : ℝ) + 1)) (by positivity)) atTop (𝓝 0) := by
  apply not_tendsto_secondFamilyMultiplierOperator2_zero
    (fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- On one actual checkerboard-augmented model, the literal second scaled
corrector tends strongly to zero for each fixed physical `L²` vector, while
its literal raw lattice multipliers do not tend to zero in operator norm.
The first conjunct is the accepted nonperiodic spectral strong limit; the
second is the new moving-frequency obstruction. -/
theorem strong_physical_zero_and_not_raw_operator_norm_zero
    (D : StationaryModel) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) (V : phaseH D) :
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) •
      streamCorrectorTwo D 2 (μ n) V) atTop (𝓝 0) ∧
    ¬ Tendsto (fun n => secondFamilyMultiplierOperator2 (μ n) (hμpos n))
      atTop (𝓝 0) := by
  exact ⟨tendsto_sqrt_smul_streamCorrectorTwo_zero D μ hμpos hμ V,
    not_tendsto_secondFamilyMultiplierOperator2_zero μ hμpos hμ⟩

/-- A nondegenerate intended-model downstream client.  The source and model
are unchanged, and no raw/phase norm identification is made. -/
theorem balancedPlane_strong_zero_and_not_raw_operator_norm_zero
    (E : TorusLimit.E1.BalancedPlaneLimit) (μ : ℕ → ℝ)
    (hμpos : ∀ n, 0 < μ n) (hμ : Tendsto μ atTop (𝓝 0)) :
    Tendsto (fun n => (Real.sqrt (μ n) : ℂ) •
      streamCorrectorTwo E.model 2 (μ n) (phaseObservable E.model)) atTop (𝓝 0) ∧
    phaseObservable E.model ≠ 0 ∧
    ¬ Tendsto (fun n => secondFamilyMultiplierOperator2 (μ n) (hμpos n))
      atTop (𝓝 0) := by
  obtain ⟨hstrong, hnorm⟩ := strong_physical_zero_and_not_raw_operator_norm_zero
    E.model μ hμpos hμ (phaseObservable E.model)
  exact ⟨hstrong, phaseObservable_ne_zero E.model, hnorm⟩

example : ‖secondFamilyMultiplierOperator2 (1 : ℝ) (by norm_num)‖ = 1 :=
  norm_secondFamilyMultiplierOperator2 (by norm_num) (by norm_num)

end

end SquareIce.MassiveMultiplier.SecondScalar2MassMatchedSaturation.Client
