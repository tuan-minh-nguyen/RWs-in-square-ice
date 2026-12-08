import SquareIce.TorusLimit.Bridge.CommonLimitClient
import SquareIce.TorusLimit.Entropy.PositiveBoxEntropy

set_option warningAsError true

/-!
# Finite-volume Shannon entropy densities on the even-square diagonal

The finite fibre estimates give lower bounds on the Shannon entropy of the
actual shifted-colouring box laws, while the number of proper box colourings
gives the matching upper bound. Both comparators have the same limit. This
proves convergence of the three normalized finite-volume entropy sequences
without assuming maximal-entropy uniqueness or constructing a weak limit of
the native arrow laws.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.ShannonEntropy

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

/-- Global addition of one colour on the actual finite proper-box type. -/
def boxColorTranslation (n : ℕ) (t : ZMod 3) (c : BoxColoring n) : BoxColoring n where
  val v := c.1 v + t
  property := by
    intro v w hvw heq
    exact c.2 hvw (add_right_cancel heq)

/-- Box restriction commutes with the global colour translation. -/
lemma boxRestriction_colorTranslation (n : ℕ) (t : ZMod 3) (c : ProperColoring) :
    boxRestriction n (colorTranslation t c) =
      boxColorTranslation n t (boxRestriction n c) := by
  apply Subtype.ext
  rfl

/-- The independently shifted native law is invariant under the corresponding
finite-box colour translation. -/
lemma map_boxColorTranslation (π : ProbabilityMeasure Environment)
    (n : ℕ) (t : ZMod 3) :
    Measure.map (boxColorTranslation n t)
      (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) =
      (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n)) := by
  change Measure.map (boxColorTranslation n t)
    (Measure.map (boxRestriction n) (shiftedColoringLaw π : Measure ProperColoring)) = _
  rw [Measure.map_map Measurable.of_discrete (measurable_boxRestriction n)]
  have hcomm : boxColorTranslation n t ∘ boxRestriction n =
      boxRestriction n ∘ colorTranslation t := by
    funext c
    exact (boxRestriction_colorTranslation n t c).symm
  rw [hcomm, ← Measure.map_map (measurable_boxRestriction n) (measurable_colorTranslation t),
    (measurePreserving_colorTranslation_shiftedColoringLaw π t).map_eq]
  rfl

/-- The one-vertex colour marginal inside an arbitrary positive box. -/
noncomputable def boxOriginColorLaw (μ : ProbabilityMeasure ProperColoring) (n : ℕ) :
    ProbabilityMeasure (ZMod 3) :=
  marginal (boxLaw μ n) (fun c => c.1 (boxOrigin n))

/-- Global colour addition transports the one-vertex marginal of every
independently shifted native law. -/
lemma boxOriginColorLaw_map_add_right (π : ProbabilityMeasure Environment)
    (n : ℕ) (t : ZMod 3) :
    marginal (boxOriginColorLaw (shiftedColoringLaw π) n) (fun a => a + t) =
      boxOriginColorLaw (shiftedColoringLaw π) n := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun a : ZMod 3 => a + t)
    (Measure.map (fun c : BoxColoring n => c.1 (boxOrigin n))
      (boxLaw (shiftedColoringLaw π) n : Measure (BoxColoring n))) = _
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  have hcomm : (fun a : ZMod 3 => a + t) ∘
      (fun c : BoxColoring n => c.1 (boxOrigin n)) =
      (fun c : BoxColoring n => c.1 (boxOrigin n)) ∘ boxColorTranslation n t := rfl
  rw [hcomm, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_boxColorTranslation]
  rfl

/-- Atom masses of a finite one-sided colour translate. -/
lemma measureMass_marginal_add_right {ν : ProbabilityMeasure (ZMod 3)}
    (t a : ZMod 3) :
    measureMass (marginal ν (fun x => x + t)) a = measureMass ν (a - t) := by
  classical
  unfold measureMass marginal
  rw [ProbabilityMeasure.toMeasure_map,
    map_measureReal_apply Measurable.of_discrete (measurableSet_singleton a)]
  have hset : (fun x : ZMod 3 => x + t) ⁻¹' {a} = {a - t} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      rw [← hx]
      abel
    · intro hx
      rw [hx]
      abel
  rw [hset]

/-- All three colours have the same one-vertex mass. -/
lemma measureMass_boxOriginColorLaw_eq (π : ProbabilityMeasure Environment)
    (n : ℕ) (a b : ZMod 3) :
    measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) a =
      measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) b := by
  have h := congrArg (fun ν : ProbabilityMeasure (ZMod 3) => measureMass ν b)
    (boxOriginColorLaw_map_add_right π n (b - a))
  simpa only [measureMass_marginal_add_right, sub_sub_cancel] using h

/-- Every one-vertex colour mass is exactly `1 / 3`, for every native law and
positive box, not merely for a maximal-entropy limit. -/
theorem measureMass_boxOriginColorLaw (π : ProbabilityMeasure Environment)
    (n : ℕ) (a : ZMod 3) :
    measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) a = 1 / 3 := by
  have hc : ∀ t : ZMod 3,
      measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) t =
        measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) 0 :=
    fun t => measureMass_boxOriginColorLaw_eq π n t 0
  have hs := sum_measureMass (boxOriginColorLaw (shiftedColoringLaw π) n)
  simp_rw [hc] at hs
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat] at hs
  have hzero : measureMass (boxOriginColorLaw (shiftedColoringLaw π) n) 0 = 1 / 3 := by
    norm_num at hs ⊢
    linarith
  exact (hc a).trans hzero

/-- The one-vertex colour entropy is exactly `log 3`. -/
theorem probabilityEntropy_boxOriginColorLaw (π : ProbabilityMeasure Environment)
    (n : ℕ) : probabilityEntropy (boxOriginColorLaw (shiftedColoringLaw π) n) =
      Real.log 3 := by
  have hm := measureMass_boxOriginColorLaw π n
  unfold probabilityEntropy entropy
  simp_rw [hm]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_ofNat, Real.negMulLog]
  rw [one_div, Real.log_inv]
  norm_num
  ring

/-- Data processing gives a strictly positive lower bound for every actual
finite shifted-colouring box law. -/
theorem log_three_le_probabilityEntropy_shiftedBoxLaw
    (π : ProbabilityMeasure Environment) (n : ℕ) :
    Real.log 3 ≤ probabilityEntropy (boxLaw (shiftedColoringLaw π) n) := by
  have h := probabilityEntropy_marginal_le (boxLaw (shiftedColoringLaw π) n)
    (fun c : BoxColoring n => c.1 (boxOrigin n))
  change probabilityEntropy (boxOriginColorLaw (shiftedColoringLaw π) n) ≤ _ at h
  rwa [probabilityEntropy_boxOriginColorLaw] at h

/-- Shannon entropy per site of the shifted proper-colouring law on the box
whose side is the actual even torus side `2 * (k + 1)`. -/
def shiftedBoxEntropyDensity (πs : ℕ → ProbabilityMeasure Environment) (k : ℕ) : ℝ :=
  probabilityEntropy (boxLaw (shiftedColoringLaw (πs k)) (2 * k + 1)) /
    (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2

/-- Every actual finite-volume entropy density is strictly positive. The
independent global colour alone already contributes `log 3` before dividing
by the positive box area. -/
theorem shiftedBoxEntropyDensity_pos (πs : ℕ → ProbabilityMeasure Environment)
    (k : ℕ) : 0 < shiftedBoxEntropyDensity πs k := by
  apply div_pos
  · exact (Real.log_pos (by norm_num : (1 : ℝ) < 3)).trans_le
      (log_three_le_probabilityEntropy_shiftedBoxLaw (πs k) (2 * k + 1))
  · positivity

/-- The universal proper-colouring upper comparator for the actual finite-box
Shannon entropy density. -/
lemma shiftedBoxEntropyDensity_le_boxEntropyRatio
    (πs : ℕ → ProbabilityMeasure Environment) (k : ℕ) :
    shiftedBoxEntropyDensity πs k ≤ boxEntropyRatio (2 * k + 1) := by
  unfold shiftedBoxEntropyDensity boxEntropyRatio boxLogCount
  have h := div_le_div_of_nonneg_right
    (probabilityEntropy_boxLaw_le_log_card (shiftedColoringLaw (πs k)) (2 * k + 1))
    (sq_nonneg (((2 * k + 1 + 1 : ℕ) : ℝ)))
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- A lower comparator with the topological-entropy limit identifies the full
normalized finite-volume Shannon entropy sequence. No weak limit or
uniqueness premise is used. -/
theorem tendsto_shiftedBoxEntropyDensity_of_lower
    {πs : ℕ → ProbabilityMeasure Environment} {L : ℕ → ℝ}
    (hL : ∀ k, L k ≤ probabilityEntropy
      (boxLaw (shiftedColoringLaw (πs k)) (2 * k + 1)))
    (hLlim : Tendsto (fun k => L k / (((2 * k + 1 + 1 : ℕ) : ℝ)) ^ 2)
      atTop (𝓝 boxTopologicalEntropy)) :
    Tendsto (shiftedBoxEntropyDensity πs) atTop (𝓝 boxTopologicalEntropy) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hLlim
    (tendsto_boxEntropyRatio.comp RectangularTorusLimitInput.tendsto_evenSquareIndex)
  · intro k
    exact div_le_div_of_nonneg_right (hL k) (sq_nonneg _)
  · exact shiftedBoxEntropyDensity_le_boxEntropyRatio πs

/-- The actual unrestricted positive-even torus Shannon entropy densities
converge to the proper three-colouring topological entropy. -/
theorem tendsto_evenTorus_shiftedBoxEntropyDensity :
    Tendsto (shiftedBoxEntropyDensity evenTorusProbability) atTop
      (𝓝 boxTopologicalEntropy) := by
  apply tendsto_shiftedBoxEntropyDensity_of_lower (L := iceEntropyLower)
  · intro k
    simpa only [evenTorusProbability_eq_torusProbability] using
      iceEntropyLower_le_probabilityEntropy k
  · exact tendsto_iceEntropyLower_div

/-- The actual DKKLM-balanced positive-even torus Shannon entropy densities
have the same limit. -/
theorem tendsto_balanced_shiftedBoxEntropyDensity :
    Tendsto (shiftedBoxEntropyDensity balancedProbability) atTop
      (𝓝 boxTopologicalEntropy) := by
  exact tendsto_shiftedBoxEntropyDensity_of_lower
    balancedEntropyLower_le_probabilityEntropy tendsto_balancedEntropyLower_div

/-- The actual both-zero-winding positive-even torus Shannon entropy densities
also have that limit. -/
theorem tendsto_zeroWinding_shiftedBoxEntropyDensity :
    Tendsto (shiftedBoxEntropyDensity zeroWindingProbability) atTop
      (𝓝 boxTopologicalEntropy) := by
  exact tendsto_shiftedBoxEntropyDensity_of_lower
    zeroWindingEntropyLower_le_probabilityEntropy tendsto_zeroWindingEntropyLower_div

/-- All three genuine finite-volume entropy sequences converge, without the
native-law uniqueness theorem that remains separate. -/
theorem tendsto_evenTorus_shannonEntropies :
    Tendsto (shiftedBoxEntropyDensity evenTorusProbability) atTop
        (𝓝 boxTopologicalEntropy) ∧
      Tendsto (shiftedBoxEntropyDensity balancedProbability) atTop
        (𝓝 boxTopologicalEntropy) ∧
      Tendsto (shiftedBoxEntropyDensity zeroWindingProbability) atTop
        (𝓝 boxTopologicalEntropy) :=
  ⟨tendsto_evenTorus_shiftedBoxEntropyDensity,
    tendsto_balanced_shiftedBoxEntropyDensity,
    tendsto_zeroWinding_shiftedBoxEntropyDensity⟩

end

end SquareIce.TorusLimit.CommonLimit.ShannonEntropy
