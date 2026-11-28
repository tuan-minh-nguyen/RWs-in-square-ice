import SquareIce.TorusLimit.Bridge.RawUniformFiber
import SquareIce.TorusLimit.Entropy.TorusEntropy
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

/-- Exact positive-even side index used by every finite source. -/
lemma evenBoxIndex_add_one (k : ℕ) : 2 * k + 1 + 1 = evenTorusSide k := by
  unfold evenTorusSide
  omega

/-- Raw log count with the two boundary-arrow rows removed. -/
def iceEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (IceEnvironment (evenTorusSide k))) -
    2 * (evenTorusSide k : ℝ) * Real.log 2

/-- Balanced log count with the same deterministic fibre correction. -/
def balancedEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (BalancedEnvironment (evenTorusSide k))) -
    2 * (evenTorusSide k : ℝ) * Real.log 2

/-- Both-zero-winding log count with the same deterministic fibre correction. -/
def zeroWindingEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (ZeroWindingEnvironment (evenTorusSide k))) -
    2 * (evenTorusSide k : ℝ) * Real.log 2

/-- A linear-in-side correction does not change a quadratic entropy density. -/
lemma tendsto_sub_two_mul_log_two_div_sq {a : ℕ → ℝ} {s : ℕ → ℕ} {h : ℝ}
    (ha : Tendsto (fun k => a k / (s k : ℝ) ^ 2) atTop (𝓝 h))
    (hs : Tendsto (fun k => (s k : ℝ)) atTop atTop)
    (hspos : ∀ k, 0 < s k) :
    Tendsto (fun k => (a k - 2 * (s k : ℝ) * Real.log 2) / (s k : ℝ) ^ 2)
      atTop (𝓝 h) := by
  have ht : Tendsto (fun k => (2 * Real.log 2) / (s k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have hsub := ha.sub ht
  simp only [sub_zero] at hsub
  apply hsub.congr'
  filter_upwards with k
  have hsR : (s k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hspos k))
  field_simp

/-- The raw corrected density has the intrinsic proper-colouring entropy limit. -/
theorem tendsto_iceEntropyLower_div :
    Tendsto (fun k => iceEntropyLower k /
      (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2) atTop (𝓝 boxTopologicalEntropy) := by
  have ha : Tendsto (fun k =>
      Real.log (Fintype.card (IceEnvironment (evenTorusSide k))) /
        (evenTorusSide k : ℝ) ^ 2) atTop (𝓝 boxTopologicalEntropy) :=
    tendsto_iceLogRatio
  simpa only [iceEntropyLower, evenBoxIndex_add_one] using
    tendsto_sub_two_mul_log_two_div_sq ha tendsto_evenTorusSide_atTop evenTorusSide_pos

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

/-- The generic raw bound at the exact positive-even box index. -/
theorem iceEntropyLower_le_probabilityEntropy (k : ℕ) :
    iceEntropyLower k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (torusProbability (2 * k + 1))) (2 * k + 1)) := by
  unfold iceEntropyLower
  have h := log_card_torus_sub_two_mul_le_probabilityEntropy (2 * k + 1)
  simp only [evenBoxIndex_add_one] at h
  convert h using 1
  all_goals
    simp only [evenTorusSide, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    ring

/-- Raw stationarity in the form required by maximal-colouring recovery. -/
lemma measurePreserving_translate_torusProbability (k : ℕ) (z : Lattice) :
    MeasurePreserving (translate z)
      (torusProbability k : Measure Environment) (torusProbability k : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (torusProbability_map_translate k z)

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

/-- The supplied raw rectangular limit has the maximal-entropy shifted colouring
law; this is proved from its raw torus tendency and the raw entropy package. -/
theorem isMaxEntropyColoringLaw_shifted_rectangularLimit
    (H : RectangularTorusLimitInput) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw H.law) := by
  have hn : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    RectangularTorusLimitInput.tendsto_evenSquareIndex
  have hraw : Tendsto (fun k => torusProbability (2 * k + 1)) atTop (𝓝 H.law) := by
    simpa only [Function.comp_def] using H.torus_tendsto.comp hn
  apply isMaxEntropyColoringLaw_of_tendsto
    (ν := fun k => shiftedColoringLaw (torusProbability (2 * k + 1)))
    (n := fun k => 2 * k + 1) (L := iceEntropyLower)
  · exact tendsto_shiftedColoringLaw _ _ hraw
  · exact hn
  · exact fun k z => measurePreserving_nativeColorTranslate_shiftedColoringLaw
      (torusProbability (2 * k + 1)) z
      (measurePreserving_translate_torusProbability (2 * k + 1) z)
  · exact iceEntropyLower_le_probabilityEntropy
  · exact tendsto_iceEntropyLower_div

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
