import SquareIce.TorusLimit.EvenTorusShannonEntropy
import SquareIce.TorusLimit.MaxEntropyMixtureRigidity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong

set_option warningAsError true

/-!
# Quantitative finite-box entropy obstructions for raw even-torus clusters

The midpoint Jensen--Shannon gain controls every atom of a finite probability
space. The constant `1 / 8` comes from strong concavity of `negMulLog` on the
unit interval. We then specialize this finite inequality to the actual
unrestricted positive-even square-torus colouring laws.

This does not prove maximal-entropy uniqueness or raw full-sequence
convergence. The remaining convergence input is isolated as vanishing of the
midpoint gain between a reference maximal law and every raw weak cluster on
every finite box.
-/

open scoped BigOperators ENNReal ProbabilityTheory unitInterval Classical
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.CommonLimit.RawConvergence

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.ShannonEntropy
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

/-- `x ↦ -x log x` is `1`-strongly concave on `[0,1]`. -/
theorem strongConcaveOn_negMulLog_unit :
    StrongConcaveOn (Set.Icc 0 1) 1 Real.negMulLog := by
  rw [strongConcaveOn_iff_convex]
  have heq : (fun x : ℝ => Real.negMulLog x + (1 : ℝ) / 2 * ‖x‖ ^ 2) =
      (fun x : ℝ => Real.negMulLog x + (1 : ℝ) / 2 * x ^ 2) := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq]
  apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun x : ℝ => -Real.log x - 1 + x) (f'' := fun x : ℝ => -x⁻¹ + 1)
  · exact (Real.continuous_negMulLog.add
      ((continuous_id.pow 2).const_mul ((1 : ℝ) / 2))).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    convert ((Real.hasDerivAt_negMulLog hx0).add
      (((hasDerivAt_id x).pow 2).const_mul ((1 : ℝ) / 2))).hasDerivWithinAt using 1
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · funext y
      rfl
    · simp only [id_eq]
      ring
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : x ≠ 0 := ne_of_gt hx.1
    convert (((Real.hasDerivAt_log hx0).neg.sub_const 1).add
      (hasDerivAt_id x)).hasDerivWithinAt using 1
    · with_unfolding_all rfl
    · with_unfolding_all rfl
    · funext y
      rfl
  · intro x hx
    rw [interior_Icc] at hx
    have hi : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx.1).2 hx.2.le
    linarith

/-- The scalar midpoint entropy gain bounds the squared displacement. -/
theorem sq_div_eight_le_negMulLog_midpoint_sub {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (x - y) ^ 2 / 8 ≤ Real.negMulLog ((x + y) / 2) -
      (Real.negMulLog x + Real.negMulLog y) / 2 := by
  have h := strongConcaveOn_negMulLog_unit.2
    (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx0, hx1⟩)
    (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy0, hy1⟩)
    (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    (show 0 ≤ (1 : ℝ) / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at h
  have hmid : (1 : ℝ) / 2 * x + 1 / 2 * y = (x + y) / 2 := by ring
  rw [hmid] at h
  nlinarith [h]

/-- The equal midpoint weight as an element of the unit interval. -/
def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

@[simp] lemma coe_half : (half : ℝ) = 1 / 2 := rfl

@[simp] lemma measureMass_probabilityMix_half {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : ProbabilityMeasure α) (a : α) :
    measureMass (probabilityMix half μ ν) a =
      (measureMass μ a + measureMass ν a) / 2 := by
  rw [measureMass_probabilityMix]
  simp only [coe_half]
  ring

/-- The exact total squared-mass bound by the midpoint entropy gain. -/
theorem sum_sq_div_eight_le_probabilityEntropy_probabilityMix_half_sub
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : ProbabilityMeasure α) :
    (∑ a, (measureMass μ a - measureMass ν a) ^ 2 / 8) ≤
      probabilityEntropy (probabilityMix half μ ν) -
        (probabilityEntropy μ + probabilityEntropy ν) / 2 := by
  calc
    (∑ a, (measureMass μ a - measureMass ν a) ^ 2 / 8) ≤
        ∑ a, (Real.negMulLog ((measureMass μ a + measureMass ν a) / 2) -
          (Real.negMulLog (measureMass μ a) + Real.negMulLog (measureMass ν a)) / 2) := by
      apply Finset.sum_le_sum
      intro a _
      exact sq_div_eight_le_negMulLog_midpoint_sub
        (measureMass_nonneg μ a) (measureMass_le_one μ a)
        (measureMass_nonneg ν a) (measureMass_le_one ν a)
    _ = probabilityEntropy (probabilityMix half μ ν) -
        (probabilityEntropy μ + probabilityEntropy ν) / 2 := by
      unfold probabilityEntropy entropy
      simp_rw [measureMass_probabilityMix_half]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]

/-- Every individual atom has the same quantitative midpoint-gain bound. -/
theorem sq_div_eight_le_probabilityEntropy_probabilityMix_half_sub_apply
    {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ ν : ProbabilityMeasure α) (a : α) :
    (measureMass μ a - measureMass ν a) ^ 2 / 8 ≤
      probabilityEntropy (probabilityMix half μ ν) -
        (probabilityEntropy μ + probabilityEntropy ν) / 2 := by
  apply le_trans _ (sum_sq_div_eight_le_probabilityEntropy_probabilityMix_half_sub μ ν)
  exact Finset.single_le_sum
    (fun b _ => div_nonneg (sq_nonneg (measureMass μ b - measureMass ν b)) (by norm_num))
    (Finset.mem_univ a)

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence


namespace SquareIce.TorusLimit.CommonLimit.RawConvergence

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.ShannonEntropy
open SquareIce.TorusLimit.CommonLimit.Bridge

noncomputable section

/-- Midpoint Jensen--Shannon gain on a finite probability space. -/
def midpointEntropyGain {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : ProbabilityMeasure α) : ℝ :=
  probabilityEntropy (probabilityMix half μ ν) -
    (probabilityEntropy μ + probabilityEntropy ν) / 2

lemma midpointEntropyGain_nonneg {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : ProbabilityMeasure α) :
    0 ≤ midpointEntropyGain μ ν := by
  have h := weighted_probabilityEntropy_le half μ ν
  simp only [coe_half] at h
  unfold midpointEntropyGain
  nlinarith

@[simp] lemma midpointEntropyGain_self {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : ProbabilityMeasure α) :
    midpointEntropyGain μ μ = 0 := by
  unfold midpointEntropyGain probabilityEntropy entropy
  simp_rw [measureMass_probabilityMix_half]
  have h (a : α) : (measureMass μ a + measureMass μ a) / 2 = measureMass μ a := by
    ring
  simp_rw [h]
  ring

lemma measureMass_eq_of_midpointEntropyGain_eq_zero {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ ν : ProbabilityMeasure α} (h : midpointEntropyGain μ ν = 0) (a : α) :
    measureMass μ a = measureMass ν a := by
  have hbound := sq_div_eight_le_probabilityEntropy_probabilityMix_half_sub_apply μ ν a
  change (measureMass μ a - measureMass ν a) ^ 2 / 8 ≤ midpointEntropyGain μ ν at hbound
  rw [h] at hbound
  have hsq : (measureMass μ a - measureMass ν a) ^ 2 = 0 := by
    nlinarith [sq_nonneg (measureMass μ a - measureMass ν a)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Zero gain on every positive box identifies two stationary colouring laws. -/
theorem probabilityMeasure_eq_of_boxMidpointEntropyGain_eq_zero
    {μ ν : ProbabilityMeasure ProperColoring}
    (hμ : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring))
    (hν : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (ν : Measure ProperColoring) (ν : Measure ProperColoring))
    (h : ∀ m, midpointEntropyGain (boxLaw μ m) (boxLaw ν m) = 0) : μ = ν := by
  apply probabilityMeasure_eq_of_boxLaw_eq hμ hν
  intro m
  apply ProbabilityMeasure.toMeasure_injective
  apply MeasureTheory.Measure.ext_of_measureReal_singleton
  intro c
  exact measureMass_eq_of_midpointEntropyGain_eq_zero (h m) c

/-- Every raw even-square weak cluster has the maximal-entropy colouring
interface. This is the existing finite fibre estimate, not an extra uniqueness
premise. -/
theorem isMaxEntropyColoringLaw_shifted_evenTorus_cluster
    {ρ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hρ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 ρ)) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy (shiftedColoringLaw ρ) := by
  apply isMaxEntropyColoringLaw_of_cluster
    (ν := fun k => shiftedColoringLaw (evenTorusProbability k))
    (n := fun k => 2 * k + 1) (L := iceEntropyLower) hφ
  · simpa only [Function.comp_def] using
      tendsto_shiftedColoringLaw (evenTorusProbability ∘ φ) ρ hρ
  · exact RectangularTorusLimitInput.tendsto_evenSquareIndex
  · intro k z
    rw [evenTorusProbability_eq_torusProbability]
    exact measurePreserving_nativeColorTranslate_shiftedColoringLaw
      (torusProbability (2 * k + 1)) z
      (measurePreserving_translate_torusProbability (2 * k + 1) z)
  · intro k
    simpa only [evenTorusProbability_eq_torusProbability] using
      iceEntropyLower_le_probabilityEntropy k
  · exact tendsto_iceEntropyLower_div

/-- A new explicit finite/full-sequence inequality for any two laws, hence in
particular for any two raw even-torus cluster laws. -/
theorem sq_div_eight_le_raw_boxMidpointEntropyGain
    (μ ν : ProbabilityMeasure Environment) (m : ℕ) (c : BoxColoring m) :
    (measureMass (boxLaw (shiftedColoringLaw μ) m) c -
      measureMass (boxLaw (shiftedColoringLaw ν) m) c) ^ 2 / 8 ≤
    midpointEntropyGain (boxLaw (shiftedColoringLaw μ) m)
      (boxLaw (shiftedColoringLaw ν) m) :=
  sq_div_eight_le_probabilityEntropy_probabilityMix_half_sub_apply _ _ c

/-- The same inequality at two actual finite unrestricted even-square stages. -/
theorem sq_div_eight_le_evenTorus_finite_boxMidpointEntropyGain
    (k l m : ℕ) (c : BoxColoring m) :
    (measureMass (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m) c -
      measureMass (boxLaw (shiftedColoringLaw (evenTorusProbability l)) m) c) ^ 2 / 8 ≤
    midpointEntropyGain (boxLaw (shiftedColoringLaw (evenTorusProbability k)) m)
      (boxLaw (shiftedColoringLaw (evenTorusProbability l)) m) :=
  sq_div_eight_le_raw_boxMidpointEntropyGain _ _ m c

/-- Two distinct raw even-torus weak clusters are separated by an explicit
finite-box atom, with a strictly positive quantitative entropy witness. -/
theorem exists_box_atom_ne_and_pos_gain_of_evenTorus_cluster_ne
    {μ ν : ProbabilityMeasure Environment} {φ ψ : ℕ → ℕ}
    (hφ : StrictMono φ) (hμ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 μ))
    (hψ : StrictMono ψ) (hν : Tendsto (evenTorusProbability ∘ ψ) atTop (𝓝 ν))
    (hne : μ ≠ ν) :
    ∃ (m : ℕ) (c : BoxColoring m),
      measureMass (boxLaw (shiftedColoringLaw μ) m) c ≠
        measureMass (boxLaw (shiftedColoringLaw ν) m) c ∧
      0 < midpointEntropyGain (boxLaw (shiftedColoringLaw μ) m)
        (boxLaw (shiftedColoringLaw ν) m) := by
  have hμmax := isMaxEntropyColoringLaw_shifted_evenTorus_cluster hφ hμ
  have hνmax := isMaxEntropyColoringLaw_shifted_evenTorus_cluster hψ hν
  have hsne : shiftedColoringLaw μ ≠ shiftedColoringLaw ν := by
    intro h
    exact hne (shiftedColoringLaw_injective h)
  obtain ⟨m, hm⟩ := exists_boxLaw_ne_of_ne hμmax.1 hνmax.1 hsne
  have hc : ∃ c : BoxColoring m,
      measureMass (boxLaw (shiftedColoringLaw μ) m) c ≠
        measureMass (boxLaw (shiftedColoringLaw ν) m) c := by
    by_contra h
    push Not at h
    apply hm
    apply ProbabilityMeasure.toMeasure_injective
    exact MeasureTheory.Measure.ext_of_measureReal_singleton h
  obtain ⟨c, hc⟩ := hc
  refine ⟨m, c, hc, ?_⟩
  have hsq : 0 < (measureMass (boxLaw (shiftedColoringLaw μ) m) c -
      measureMass (boxLaw (shiftedColoringLaw ν) m) c) ^ 2 / 8 :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hc)) (by norm_num)
  exact hsq.trans_le (sq_div_eight_le_raw_boxMidpointEntropyGain μ ν m c)

/-- A finite-box convergence criterion for the actual unrestricted positive-even
sequence. Relative to one raw cluster, it suffices to prove that the midpoint
entropy gain against every other raw cluster vanishes on every fixed box. The
criterion does not assume full-sequence convergence or global maximal-entropy
uniqueness as an input. -/
theorem tendsto_evenTorusProbability_of_boxMidpointEntropyGain_eq_zero
    {μ : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hμ : Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 μ))
    (hgain : ∀ (ν : ProbabilityMeasure Environment) (ψ : ℕ → ℕ),
      StrictMono ψ → Tendsto (evenTorusProbability ∘ ψ) atTop (𝓝 ν) →
      ∀ m, midpointEntropyGain (boxLaw (shiftedColoringLaw μ) m)
        (boxLaw (shiftedColoringLaw ν) m) = 0) :
    Tendsto evenTorusProbability atTop (𝓝 μ) := by
  apply tendsto_of_cluster_eq evenTorusProbability μ
  intro ν ψ hψ hν
  by_contra hne
  obtain ⟨m, _c, _hc, hpos⟩ :=
    exists_box_atom_ne_and_pos_gain_of_evenTorus_cluster_ne hφ hμ hψ hν
      (fun h => hne h.symm)
  exact hpos.ne' (hgain ν ψ hψ hν m)

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence


namespace SquareIce.TorusLimit.CommonLimit.RawConvergence

open InfiniteVolume EnvironmentCompact
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.FiniteEntropy
open SquareIce.TorusLimit.M7

noncomputable section

/-- Exact finite-box characterization of existence of the raw full even-square
limit. The forward direction is a consistency/non-vacuity check on the zero
midpoint-gain condition; the reverse direction uses compactness only to select
the reference cluster, never as the conclusion. -/
theorem exists_evenTorusLimit_iff_pairwise_boxMidpointEntropyGain_eq_zero :
    (∃ π : ProbabilityMeasure Environment,
      Tendsto evenTorusProbability atTop (𝓝 π)) ↔
    (∀ (μ : ProbabilityMeasure Environment) (φ : ℕ → ℕ),
      StrictMono φ → Tendsto (evenTorusProbability ∘ φ) atTop (𝓝 μ) →
      ∀ (ν : ProbabilityMeasure Environment) (ψ : ℕ → ℕ),
      StrictMono ψ → Tendsto (evenTorusProbability ∘ ψ) atTop (𝓝 ν) →
      ∀ m, midpointEntropyGain (boxLaw (shiftedColoringLaw μ) m)
        (boxLaw (shiftedColoringLaw ν) m) = 0) := by
  constructor
  · rintro ⟨π, hπ⟩ μ φ hφ hμ ν ψ hψ hν m
    have hμπ : μ = π := by
      apply tendsto_nhds_unique hμ
      simpa only [Function.comp_def] using hπ.comp hφ.tendsto_atTop
    have hνπ : ν = π := by
      apply tendsto_nhds_unique hν
      simpa only [Function.comp_def] using hπ.comp hψ.tendsto_atTop
    subst μ
    subst ν
    exact midpointEntropyGain_self _
  · intro hgain
    obtain ⟨μ, φ, hφ, hμ⟩ := SeqCompactSpace.tendsto_subseq evenTorusProbability
    refine ⟨μ, tendsto_evenTorusProbability_of_boxMidpointEntropyGain_eq_zero
      hφ hμ ?_⟩
    intro ν ψ hψ hν m
    exact hgain μ φ hφ hμ ν ψ hψ hν m

end

end SquareIce.TorusLimit.CommonLimit.RawConvergence
