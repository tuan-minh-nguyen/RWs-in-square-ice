import SquareIce.TorusLimit.Bridge.RawUniformFiber
import SquareIce.TorusLimit.Entropy.TorusEntropy
import SquareIce.TorusLimit.RectangularTorus

/-!
# Maximal colouring entropy of the raw rectangular limit

The finite raw torus entropy estimates identify the shifted colouring law
of the raw rectangular limit as a maximal-entropy law.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7

noncomputable section

/-- Exact positive-even side index used by every finite source. -/
lemma evenBoxIndex_add_one (k : ℕ) : 2 * k + 1 + 1 = evenTorusSide k := by
  unfold evenTorusSide
  omega

/-- Raw log count with the two boundary-arrow rows removed. -/
def iceEntropyLower (k : ℕ) : ℝ :=
  Real.log (Fintype.card (IceEnvironment (evenTorusSide k))) -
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

end
end SquareIce.TorusLimit.CommonLimit.Bridge
