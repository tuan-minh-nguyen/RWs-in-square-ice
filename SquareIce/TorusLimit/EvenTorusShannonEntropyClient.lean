import SquareIce.TorusLimit.EvenTorusShannonEntropy

set_option warningAsError true

/-!
# Nonempty side-two client of the even-square entropy convergence

The box index `2 * 0 + 1 = 1` is the genuine proper-colouring finite cylinder
on a square of side two. Its cardinality upper comparator is strictly
positive, and the actual unrestricted even-torus entropy satisfies both sides
of the proved sandwich. This is a finite-model check, not a weak-limit
construction.
-/

open scoped BigOperators ENNReal ProbabilityTheory Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimit.ShannonEntropy

noncomputable section

/-- The side-two proper-colouring carrier is nonempty. -/
theorem sideTwo_box_nonempty : Nonempty (BoxColoring (2 * 0 + 1)) := by
  simpa using (inferInstance : Nonempty (BoxColoring 1))

/-- The side-two area normalization is positive. -/
theorem sideTwo_denominator_pos :
    0 < (((2 * 0 + 1 + 1 : ℕ) : ℝ)) ^ 2 := by
  norm_num

/-- The proper-colouring entropy upper comparator at side two is strictly
positive, by the proved independent binary-choice lower bound. -/
theorem sideTwo_boxEntropyRatio_pos : 0 < boxEntropyRatio (2 * 0 + 1) := by
  have hpos : 0 < Real.log 2 / 4 := by positivity
  have h := log_two_div_four_le_boxEntropyRatio 1
  norm_num at h ⊢
  exact hpos.trans_le h

/-- The actual side-two raw entropy density is strictly positive. -/
theorem sideTwo_raw_entropy_pos :
    0 < shiftedBoxEntropyDensity evenTorusProbability 0 := by
  exact shiftedBoxEntropyDensity_pos evenTorusProbability 0

/-- The actual raw side-two finite-cylinder Shannon entropy is between its
fibre lower bound and the proper-colouring cardinality upper bound. -/
theorem sideTwo_raw_entropy_sandwich :
    iceEntropyLower 0 / (((2 * 0 + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤
        shiftedBoxEntropyDensity evenTorusProbability 0 ∧
      shiftedBoxEntropyDensity evenTorusProbability 0 ≤ boxEntropyRatio 1 := by
  constructor
  · have h := div_le_div_of_nonneg_right (iceEntropyLower_le_probabilityEntropy 0)
      (sq_nonneg (((2 * 0 + 1 + 1 : ℕ) : ℝ)))
    simpa only [shiftedBoxEntropyDensity, evenTorusProbability_eq_torusProbability] using h
  · simpa using shiftedBoxEntropyDensity_le_boxEntropyRatio evenTorusProbability 0

/-- One nonempty client containing the carrier, positive normalizer and upper
comparator, and the actual raw entropy sandwich. -/
theorem sideTwo_finite_client :
    Nonempty (BoxColoring (2 * 0 + 1)) ∧
      0 < (((2 * 0 + 1 + 1 : ℕ) : ℝ)) ^ 2 ∧
      0 < shiftedBoxEntropyDensity evenTorusProbability 0 ∧
      0 < boxEntropyRatio (2 * 0 + 1) ∧
      (iceEntropyLower 0 / (((2 * 0 + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤
          shiftedBoxEntropyDensity evenTorusProbability 0 ∧
        shiftedBoxEntropyDensity evenTorusProbability 0 ≤ boxEntropyRatio 1) :=
  ⟨sideTwo_box_nonempty, sideTwo_denominator_pos, sideTwo_raw_entropy_pos,
    sideTwo_boxEntropyRatio_pos, sideTwo_raw_entropy_sandwich⟩

end

end SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client

#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.boxColorTranslation
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.boxRestriction_colorTranslation
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.map_boxColorTranslation
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.boxOriginColorLaw
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.boxOriginColorLaw_map_add_right
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.measureMass_marginal_add_right
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.measureMass_boxOriginColorLaw_eq
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.measureMass_boxOriginColorLaw
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.probabilityEntropy_boxOriginColorLaw
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.log_three_le_probabilityEntropy_shiftedBoxLaw
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.shiftedBoxEntropyDensity
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.shiftedBoxEntropyDensity_pos
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.shiftedBoxEntropyDensity_le_boxEntropyRatio
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.tendsto_shiftedBoxEntropyDensity_of_lower
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.tendsto_evenTorus_shiftedBoxEntropyDensity
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.tendsto_balanced_shiftedBoxEntropyDensity
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.tendsto_zeroWinding_shiftedBoxEntropyDensity
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.tendsto_evenTorus_shannonEntropies
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_box_nonempty
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_denominator_pos
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_boxEntropyRatio_pos
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_raw_entropy_pos
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_raw_entropy_sandwich
#print axioms SquareIce.TorusLimit.CommonLimit.ShannonEntropy.Client.sideTwo_finite_client
