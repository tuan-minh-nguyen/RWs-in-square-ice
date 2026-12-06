import SquareIce.Probability.RaySpinkaQuadReflectedAlternatingLaw
import SquareIce.Probability.RaySpinkaProperLimitIdentification

set_option warningAsError true
set_option autoImplicit false

/-!
# Target-law identification of the four-source maximal-entropy approximants

The supplied maximal-entropy uniqueness input compares the four-source limit
with the independently proved shifted rectangular maximal-entropy law.  The
balanced E1 law is then identified through the existing full balanced
convergence theorem.  No maximal-entropy premise on a large-diamond limit is
used.

The deterministic colouring/ice dictionary is continuous in the cylinder
topologies.  Consequently the identification also gives genuine weak
convergence of the anchored native-arrow laws, of the joint arrow/origin-colour
laws, and of the origin-colour laws.  This module does not assert the missing
large-diamond maximal-entropy property or an infinite-exterior DLR kernel.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7

namespace SquareIce.RaySpinka.QuadTargetLawIdentification

open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

/-- A map into full-plane environments is continuous as soon as all of its
arrow coordinates are continuous.  This is the continuity counterpart of
`InfiniteVolume.measurable_toEnvironment`, using the actual bit-field-induced
cylinder topology. -/
lemma continuous_toEnvironment {α : Type*} [TopologicalSpace α]
    {f : α → Environment}
    (h : ∀ i x, Continuous (fun a => arrow i (f a) x)) : Continuous f := by
  rw [EnvironmentCompact.isInducing_bitField.continuous_iff]
  apply continuous_pi
  rintro ⟨i, x⟩
  change Continuous (fun a => EnvironmentCompact.bitOfInt (arrow i (f a) x))
  exact (continuous_of_discreteTopology : Continuous EnvironmentCompact.bitOfInt).comp
    (h i x)

/-- Subtracting the random origin colour is continuous pointwise. -/
lemma continuous_centeredColoring : Continuous centeredColoring := by
  unfold centeredColoring
  exact continuous_shiftProperColoring.comp
    (continuous_id.prodMk
      (((continuous_apply 0).comp continuous_subtype_val).neg))

private lemma continuous_centered_eval (v : Lattice) :
    Continuous (fun c : ProperColoring => (centeredColoring c).1 v) :=
  ((continuous_apply v).comp continuous_subtype_val).comp continuous_centeredColoring

private lemma continuous_colorIncrement_comp {α : Type*} [TopologicalSpace α]
    {a b : α → ZMod 3} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => colorIncrement (a x) (b x)) :=
  (continuous_of_discreteTopology :
    Continuous (fun p : ZMod 3 × ZMod 3 => colorIncrement p.1 p.2)).comp
      (ha.prodMk hb)

private lemma continuous_centered_eastStep (v : Lattice) :
    Continuous (fun c : ProperColoring => eastStep (centeredColoring c).1 v) :=
  continuous_colorIncrement_comp (continuous_centered_eval v)
    (continuous_centered_eval (east v))

private lemma continuous_centered_northStep (v : Lattice) :
    Continuous (fun c : ProperColoring => northStep (centeredColoring c).1 v) :=
  continuous_colorIncrement_comp (continuous_centered_eval v)
    (continuous_centered_eval (north v))

private lemma continuous_natLineSum_family {α : Type*} [TopologicalSpace α]
    (a : ℤ → α → ℤ) (ha : ∀ z, Continuous (a z)) (n : ℕ) :
    Continuous (fun x => natLineSum (fun z => a z x) n) := by
  induction n with
  | zero => simpa [natLineSum] using
      (continuous_const : Continuous (fun _ : α => (0 : ℤ)))
  | succ n ih =>
      change Continuous ((fun x => natLineSum (fun z => a z x) n) + a (n : ℤ))
      exact ih.add (ha n)

private lemma continuous_primitive_family {α : Type*} [TopologicalSpace α]
    (a : ℤ → α → ℤ) (ha : ∀ z, Continuous (a z)) (z : ℤ) :
    Continuous (fun x => primitive (fun k => a k x) z) := by
  cases z with
  | ofNat n => exact continuous_natLineSum_family a ha n
  | negSucc n =>
      exact (continuous_natLineSum_family (fun k x => a (-k - 1) x)
        (fun k => ha (-k - 1)) (n + 1)).neg

/-- Every evaluation of the anchored integer height reconstructed from a proper
colouring is continuous: only finitely many colour coordinates occur. -/
lemma continuous_disintegratedHeight_apply (v : Lattice) :
    Continuous (fun c : ProperColoring =>
      normalizedHeight (environmentOfColoring c) v) := by
  simp only [normalizedHeight_environmentOfColoring]
  change Continuous (fun c : ProperColoring =>
    0 + primitive (fun x => eastStep (centeredColoring c).1 (x, 0)) v.1 +
      primitive (fun y => northStep (centeredColoring c).1 (v.1, y)) v.2)
  exact (continuous_const.add (continuous_primitive_family
    (fun x c => eastStep (centeredColoring c).1 (x, 0))
    (fun x => continuous_centered_eastStep (x, 0)) v.1)).add
      (continuous_primitive_family
        (fun y c => northStep (centeredColoring c).1 (v.1, y))
        (fun y => continuous_centered_northStep (v.1, y)) v.2)

/-- The native anchored-arrow reconstruction is continuous, not merely
measurable, on the actual proper-colouring carrier. -/
lemma continuous_environmentOfColoring : Continuous environmentOfColoring := by
  apply continuous_toEnvironment
  intro i x
  fin_cases i
  · change Continuous (fun c : ProperColoring => arrow 0 (environmentOfColoring c) x)
    have heq : (fun c : ProperColoring => arrow 0 (environmentOfColoring c) x) =
        (fun c => normalizedHeight (environmentOfColoring c) x -
          normalizedHeight (environmentOfColoring c) (x - (0, 1))) := by
      funext c
      exact (normalizedHeight_rep (environmentOfColoring c) x).1
    rw [heq]
    exact (continuous_disintegratedHeight_apply x).sub
      (continuous_disintegratedHeight_apply (x - (0, 1)))
  · change Continuous (fun c : ProperColoring => arrow 1 (environmentOfColoring c) x)
    have heq : (fun c : ProperColoring => arrow 1 (environmentOfColoring c) x) =
        (fun c => normalizedHeight (environmentOfColoring c) (x - (1, 0)) -
          normalizedHeight (environmentOfColoring c) x) := by
      funext c
      exact (normalizedHeight_rep (environmentOfColoring c) x).2
    rw [heq]
    exact (continuous_disintegratedHeight_apply (x - (1, 0))).sub
      (continuous_disintegratedHeight_apply x)

/-- The full disintegration into anchored arrows and the colour at the origin
is continuous. -/
lemma continuous_coloringIceMeasurableEquiv_symm :
    Continuous coloringIceMeasurableEquiv.symm := by
  exact continuous_environmentOfColoring.prodMk
    ((continuous_apply 0).comp continuous_subtype_val)

/-- Every weak cluster of the four-source sequence is already the independently
colour-shifted supplied balanced E1 law.  The entropy package is evaluated on
the actual cluster subsequence; no full-convergence assumption is made. -/
theorem quadEntropyApproximant_cluster_eq_shifted_balancedLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : Tendsto (quadEntropyApproximant ∘ φ) atTop (𝓝 μ)) :
    μ = shiftedColoringLaw E.law := by
  have hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ :=
    isMaxEntropyColoringLaw_of_cluster hφ hμ quadEntropyBoxSide_tendsto
      quadEntropyApproximant_stationary quadEntropyLower_le_probabilityEntropy
      tendsto_quadEntropyLower_ratio
  exact coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax

/-- The four-source approximants converge in full to the shifted balanced E1
law.  The only law-level inputs are the rectangular limit, the cited
maximal-entropy uniqueness theorem, and the supplied balanced E1 limit. -/
theorem tendsto_quadEntropyApproximant_shifted_balancedLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto quadEntropyApproximant atTop (𝓝 (shiftedColoringLaw E.law)) := by
  obtain ⟨μ, hmax, hμ⟩ :=
    exists_isMaxEntropyColoringLaw_and_tendsto_quadEntropyApproximant U
  have heq : μ = shiftedColoringLaw E.law :=
    coloringLaw_eq_shifted_balancedLaw_of_maxEntropy H U E hmax
  rwa [heq] at hμ

/-- The uniquely identified limit also retains its maximal-entropy
certificate. -/
theorem isMaxEntropyColoringLaw_shifted_balancedLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw E.law) := by
  rw [balancedLaw_eq_rectangularLaw H U E]
  exact isMaxEntropyColoringLaw_shifted_rectangularLimit H

/-- Native anchored-arrow weak convergence for the actual four-source
approximants. -/
theorem tendsto_quadEntropyApproximant_anchoredEnvironmentLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto (fun k => anchoredEnvironmentLaw (quadEntropyApproximant k)) atTop
      (𝓝 E.law) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    quadEntropyApproximant (shiftedColoringLaw E.law)
    (tendsto_quadEntropyApproximant_shifted_balancedLaw H U E)
    continuous_environmentOfColoring
  change Tendsto (fun k => anchoredEnvironmentLaw (quadEntropyApproximant k)) atTop
    (𝓝 (anchoredEnvironmentLaw (shiftedColoringLaw E.law))) at hmap
  have heq : anchoredEnvironmentLaw (shiftedColoringLaw E.law) = E.law :=
    anchoredEnvironmentLaw_shiftedColoringLaw E.law
  rw [heq] at hmap
  exact hmap

/-- The joint law of anchored arrows and the colour at the origin converges to
the manuscript product law `E.law ⊗ Unif{0,1,2}`. -/
theorem tendsto_quadEntropyApproximant_disintegratedColoringLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto (fun k => disintegratedColoringLaw (quadEntropyApproximant k)) atTop
      (𝓝 (E.law.prod uniformShiftProbability)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    quadEntropyApproximant (shiftedColoringLaw E.law)
    (tendsto_quadEntropyApproximant_shifted_balancedLaw H U E)
    continuous_coloringIceMeasurableEquiv_symm
  change Tendsto (fun k => disintegratedColoringLaw (quadEntropyApproximant k)) atTop
    (𝓝 (disintegratedColoringLaw (shiftedColoringLaw E.law))) at hmap
  rw [disintegratedColoringLaw_shiftedColoringLaw] at hmap
  exact hmap

/-- The origin-colour marginal converges to the uniform law on all three
colours, independently of the anchored environment in the preceding theorem. -/
theorem tendsto_quadEntropyApproximant_originColorLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto (fun k => originColorLaw (quadEntropyApproximant k)) atTop
      (𝓝 uniformShiftProbability) := by
  have hc : Continuous (fun c : ProperColoring => c.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    quadEntropyApproximant (shiftedColoringLaw E.law)
    (tendsto_quadEntropyApproximant_shifted_balancedLaw H U E) hc
  change Tendsto (fun k => originColorLaw (quadEntropyApproximant k)) atTop
    (𝓝 (originColorLaw (shiftedColoringLaw E.law))) at hmap
  rw [originColorLaw_shiftedColoringLaw] at hmap
  exact hmap

/-- One compiled package containing the full target-law identification and its
three measure-level consequences. -/
theorem quadEntropyApproximant_balancedTargetLaw
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) :
    Tendsto quadEntropyApproximant atTop (𝓝 (shiftedColoringLaw E.law)) ∧
      IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw E.law) ∧
      Tendsto (fun k => anchoredEnvironmentLaw (quadEntropyApproximant k)) atTop
        (𝓝 E.law) ∧
      Tendsto (fun k => disintegratedColoringLaw (quadEntropyApproximant k)) atTop
        (𝓝 (E.law.prod uniformShiftProbability)) ∧
      Tendsto (fun k => originColorLaw (quadEntropyApproximant k)) atTop
        (𝓝 uniformShiftProbability) := by
  exact ⟨tendsto_quadEntropyApproximant_shifted_balancedLaw H U E,
    isMaxEntropyColoringLaw_shifted_balancedLaw H U E,
    tendsto_quadEntropyApproximant_anchoredEnvironmentLaw H U E,
    tendsto_quadEntropyApproximant_disintegratedColoringLaw H U E,
    tendsto_quadEntropyApproximant_originColorLaw H U E⟩

end

end SquareIce.RaySpinka.QuadTargetLawIdentification
