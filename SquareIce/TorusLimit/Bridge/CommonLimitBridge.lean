import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.CommonTorusLimitReversible

/-!
# Common-limit identification from genuine finite entropy bounds

The raw arbitrary-rectangle input and Ray--Spinka maximal-colouring uniqueness
remain explicit.  The two conditional estimates are arguments to the generic
bridge below and are to be discharged by the actual balanced and both-zero
uniform-source calculations, not by conditioning the raw limit.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonTorusLimitReversible

noncomputable section

/-- Balanced log count with the same deterministic fibre correction. -/
def balancedEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) -
    2 * (evenTorusSide k : ℝ) * Real.log 2

/-- Both-zero-winding log count with the same deterministic fibre correction. -/
def zeroWindingEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (ZeroWindingEnvironment (evenTorusSide k))) -
    2 * (evenTorusSide k : ℝ) * Real.log 2

/-- The balanced corrected density has the same limit. -/
theorem tendsto_balancedEntropyLower_div :
    Tendsto (fun k => balancedEntropyLower k /
      (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  have ha : Tendsto (fun k =>
      Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) /
        (evenTorusSide k : ℝ) ^ 2) atTop (𝓝 boxTopologicalEntropy) :=
    tendsto_balancedLogRatio
  simpa only [balancedEntropyLower, evenBoxIndex_add_one] using
    tendsto_sub_two_mul_log_two_div_sq ha tendsto_evenTorusSide_atTop evenTorusSide_pos

/-- The both-zero-winding corrected density has the same limit. -/
theorem tendsto_zeroWindingEntropyLower_div :
    Tendsto (fun k => zeroWindingEntropyLower k /
      (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  have ha : Tendsto (fun k =>
      Real.log (Fintype.card (ZeroWindingEnvironment (evenTorusSide k))) /
        (evenTorusSide k : ℝ) ^ 2) atTop (𝓝 boxTopologicalEntropy) :=
    tendsto_zeroWindingLogRatio
  simpa only [zeroWindingEntropyLower, evenBoxIndex_add_one] using
    tendsto_sub_two_mul_log_two_div_sq ha tendsto_evenTorusSide_atTop evenTorusSide_pos

/-- Balanced stationarity in the same form. -/
lemma measurePreserving_translate_balancedProbability (k : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (balancedProbability k : Measure Environment) (balancedProbability k : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (balancedProbability_map_translate k z)

/-- Both-zero-winding stationarity in the same form. -/
lemma measurePreserving_translate_zeroWindingProbability (k : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (zeroWindingProbability k : Measure Environment)
      (zeroWindingProbability k : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (zeroWindingProbability_map_translate k z)

/-- Recover a full native tendency from the actual finite entropy package and
identify its limit with the supplied raw rectangular law. -/
theorem native_tendsto_of_entropy {πs : ℕ → ProbabilityMeasure Environment}
    {L : ℕ → ℝ} (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hstat : ∀ k z, MeasurePreserving (translate z)
      (πs k : Measure Environment) (πs k : Measure Environment))
    (hL : ∀ k, L k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (πs k)) (2 * k + 1)))
    (hLlim : Tendsto (fun k => L k / (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 boxTopologicalEntropy)) :
    Tendsto πs atTop (𝓝 H.law) := by
  obtain ⟨μ, hmax, _hshift, _hcolor, hnative⟩ :=
    exists_maximalColoring_and_native_limit U
      RectangularTorusLimitInput.tendsto_evenSquareIndex
      (πs := πs) (n := fun k => 2 * k + 1) (L := L) hstat hL hLlim
  have hμ : μ = shiftedColoringLaw H.law :=
    U.eq_of_isMaxEntropyColoringLaw hmax (isMaxEntropyColoringLaw_shifted_rectangularLimit H)
  rw [hμ, anchoredEnvironmentLaw_shiftedColoringLaw] at hnative
  exact hnative

/-- Balanced native tendency, with only its actual finite fibre estimate left
as an explicit derived premise. -/
theorem balanced_native_tendsto (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hL : ∀ k, balancedEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1))) :
    Tendsto balancedProbability atTop (𝓝 H.law) := by
  exact native_tendsto_of_entropy H U measurePreserving_translate_balancedProbability hL
    tendsto_balancedEntropyLower_div

/-- Both-zero-winding native tendency from its own finite fibre estimate. -/
theorem zeroWinding_native_tendsto (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hL : ∀ k, zeroWindingEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1))) :
    Tendsto zeroWindingProbability atTop (𝓝 H.law) := by
  exact native_tendsto_of_entropy H U measurePreserving_translate_zeroWindingProbability hL
    tendsto_zeroWindingEntropyLower_div

/-- Direct certificate construction: no existential is eliminated into `Type`,
and all three fields are full tendencies to the one supplied raw limit. -/
def commonLimitCertificate_of_finite_bounds (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hbal : ∀ k, balancedEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)))
    (hzero : ∀ k, zeroWindingEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1))) :
    CommonLimitCertificate :=
  of_rectangularTorusLimit H (balanced_native_tendsto H U hbal)
    (zeroWinding_native_tendsto H U hzero)

@[simp] theorem commonLimitCertificate_of_finite_bounds_law
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (hbal : ∀ k, balancedEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (balancedProbability k)) (2 * k + 1)))
    (hzero : ∀ k, zeroWindingEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (zeroWindingProbability k)) (2 * k + 1))) :
    (commonLimitCertificate_of_finite_bounds H U hbal hzero).law = H.law := rfl

end
end SquareIce.TorusLimit.CommonLimit.Bridge
