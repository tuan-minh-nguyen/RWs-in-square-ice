import SquareIce.Probability.RaySpinkaFiniteInteriorConditional
import SquareIce.Probability.RaySpinkaNativeColoringCoupling
import SquareIce.TorusLimit.ShiftedColoringLawM7
import SquareIce.TorusLimit.Bridge.CommonFinitePatternExchange

set_option warningAsError true
set_option autoImplicit false

/-!
# Finite-interior DLR identities for the anchored native arrow law

This module transports the actual simultaneous finite-interior posterior to
square-ice arrows through `M7.environmentOfColoring`.  A finite arrow event
supported on `I ∪ J`, conditioned on the observed exterior colours on `J`, is
therefore the explicit fraction of locally compatible interior colour patterns
which realize that event.  Both the arrows and the two-vertex local arrow
support are native definitions.

This is a finite-observation DLR identity for the alternating large-diamond
limit.  It does not identify that limit with the balanced torus limit, assert
an infinite-exterior disintegration, or establish maximal entropy.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume

namespace SquareIce.RaySpinka.FiniteInteriorArrowDLR

open SquareIce.RaySpinka SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.OneSiteConditional
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.FiniteInteriorConditional
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.TorusLimit.CommonLimit.FinitePatternExchange

noncomputable section

local instance finiteInteriorArrowPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Complete an interior pattern by the observed exterior colours. -/
noncomputable def completedPattern (I : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (α : InteriorPattern I) : ℤ × ℤ → ZMod 3 := by
  classical
  exact fun w => if hw : w ∈ I then α ⟨w, hw⟩ else ξ w

@[simp] lemma completedPattern_of_mem {I : Finset (ℤ × ℤ)}
    {ξ : ℤ × ℤ → ZMod 3} {α : InteriorPattern I} {w : ℤ × ℤ} (hw : w ∈ I) :
    completedPattern I ξ α w = α ⟨w, hw⟩ := by
  simp [completedPattern, hw]

@[simp] lemma completedPattern_of_not_mem {I : Finset (ℤ × ℤ)}
    {ξ : ℤ × ℤ → ZMod 3} {α : InteriorPattern I} {w : ℤ × ℤ} (hw : w ∉ I) :
    completedPattern I ξ α w = ξ w := by
  simp [completedPattern, hw]

lemma completedPattern_eq_of_mem_cylinder {I J : Finset (ℤ × ℤ)}
    {ξ : ℤ × ℤ → ZMod 3} {α : InteriorPattern I} {c : ProperColoring}
    (_hIJ : Disjoint I J) (hc : c ∈ finiteInteriorCylinder I J ξ α)
    {w : ℤ × ℤ} (hw : w ∈ I ∪ J) :
    c.1 w = completedPattern I ξ α w := by
  by_cases hwI : w ∈ I
  · rw [completedPattern_of_mem hwI]
    exact globalizePattern_eq_of_mem_cylinder hc.2 ⟨w, hwI⟩
  · have hwJ : w ∈ J := (Finset.mem_union.mp hw).resolve_left hwI
    rw [completedPattern_of_not_mem hwI]
    exact hc.1 w hwJ

/-- The two-colour formula for a native arrow, before applying it to a proper
colouring. -/
def colourArrowValue (γ : ℤ × ℤ → ZMod 3) : Axis × Lattice → ℤ
  | (0, x) => colorIncrement (γ (x - (0, 1))) (γ x)
  | (1, x) => colorIncrement (γ x) (γ (x - (1, 0)))

lemma colourArrowValue_environmentOfColoring (c : ProperColoring) (q : Axis × Lattice) :
    arrow q.1 (environmentOfColoring c) q.2 = colourArrowValue c.1 q := by
  rcases q with ⟨i, x⟩
  fin_cases i
  · exact arrow_zero_environmentOfColoring c x
  · exact arrow_one_environmentOfColoring c x

lemma colourArrowValue_congr_on_support (γ δ : ℤ × ℤ → ZMod 3)
    (q : Axis × Lattice)
    (h : ∀ x ∈ arrowColorSupport q, γ x = δ x) :
    colourArrowValue γ q = colourArrowValue δ q := by
  rcases q with ⟨i, x⟩
  have hx := h (i, x).2 (mem_arrowColorSupport_self (i, x))
  have hp := h ((i, x).2 - arrowPrevious (i, x).1)
    (mem_arrowColorSupport_previous (i, x))
  fin_cases i
  · have hp' : γ (x - (0, 1)) = δ (x - (0, 1)) := by
      simpa only [arrowPrevious] using hp
    exact congrArg₂ colorIncrement hp' hx
  · have hp' : γ (x - (1, 0)) = δ (x - (1, 0)) := by
      simpa only [arrowPrevious] using hp
    exact congrArg₂ colorIncrement hx hp'

/-- Realization of a prescribed finite arrow event by an arbitrary colour
assignment. -/
def ArrowRealizedOnColours (γ : ℤ × ℤ → ZMod 3)
    (S : Finset (Axis × Lattice)) (a : S → ℤ) : Prop :=
  ∀ q : S, colourArrowValue γ q.1 = a q

@[simp] lemma ArrowRealizedOnColours_iff_mem (c : ProperColoring)
    (S : Finset (Axis × Lattice)) (a : S → ℤ) :
    ArrowRealizedOnColours c.1 S a ↔
      environmentOfColoring c ∈ finiteArrowPattern S a := by
  constructor
  · intro h q
    rw [colourArrowValue_environmentOfColoring]
    exact h q
  · intro h q
    rw [← colourArrowValue_environmentOfColoring]
    exact h q

/-- Locally compatible patterns which realize the requested native arrows. -/
noncomputable def arrowRealizingInteriorPatterns (I : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (S : Finset (Axis × Lattice)) (a : S → ℤ) :
    Finset (InteriorPattern I) := by
  classical
  exact (compatibleInteriorPatterns I ξ).filter fun α =>
    ArrowRealizedOnColours (completedPattern I ξ α) S a

@[simp] lemma mem_arrowRealizingInteriorPatterns {I : Finset (ℤ × ℤ)}
    {ξ : ℤ × ℤ → ZMod 3} {S : Finset (Axis × Lattice)} {a : S → ℤ}
    {α : InteriorPattern I} :
    α ∈ arrowRealizingInteriorPatterns I ξ S a ↔
      FiniteInteriorCompatible I ξ α ∧ ArrowRealizedOnColours (completedPattern I ξ α) S a := by
  classical
  simp [arrowRealizingInteriorPatterns]

/-- The part of one interior-pattern cylinder which realizes the arrow event. -/
def arrowInteriorCylinder (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (S : Finset (Axis × Lattice)) (a : S → ℤ) (α : InteriorPattern I) :
    Set ProperColoring :=
  if ArrowRealizedOnColours (completedPattern I ξ α) S a then
    finiteInteriorCylinder I J ξ α else ∅

lemma isClopen_arrowInteriorCylinder (I J : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (α : InteriorPattern I) : IsClopen (arrowInteriorCylinder I J ξ S a α) := by
  unfold arrowInteriorCylinder
  split_ifs
  · exact isClopen_finiteInteriorCylinder I J ξ α
  · exact isClopen_empty

lemma arrowInteriorCylinder_subset (I J : Finset (ℤ × ℤ))
    (ξ : ℤ × ℤ → ZMod 3) (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (α : InteriorPattern I) :
    arrowInteriorCylinder I J ξ S a α ⊆ finiteInteriorCylinder I J ξ α := by
  intro c hc
  unfold arrowInteriorCylinder at hc
  split_ifs at hc
  · exact hc
  · exact hc.elim

/-- Exact decomposition of the exterior-and-arrow cylinder by finite interior
patterns, under the literal two-vertex arrow-support bound. -/
theorem exterior_arrow_preimage_eq_iUnion
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (hIJ : Disjoint I J)
    (hsupport : ∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) :
    finiteColoringCylinder J ξ ∩
        environmentOfColoring ⁻¹' finiteArrowPattern S a =
      ⋃ α : InteriorPattern I, arrowInteriorCylinder I J ξ S a α := by
  classical
  ext c
  constructor
  · rintro ⟨hcJ, hcA⟩
    simp only [Set.mem_iUnion]
    let α : InteriorPattern I := fun v => c.1 v.1
    have hcI : c ∈ finiteColoringCylinder I (globalizePattern α) := by
      intro w hwI
      rw [globalizePattern_of_mem α hwI]
    have hcCyl : c ∈ finiteInteriorCylinder I J ξ α := ⟨hcJ, hcI⟩
    have hcongr (q : S) (x : ℤ × ℤ) (hx : x ∈ arrowColorSupport q.1) :
        c.1 x = completedPattern I ξ α x :=
      completedPattern_eq_of_mem_cylinder hIJ hcCyl (hsupport q x hx)
    have hreal : ArrowRealizedOnColours (completedPattern I ξ α) S a := by
      intro q
      rw [← colourArrowValue_congr_on_support c.1 (completedPattern I ξ α) q.1
        (hcongr q)]
      exact (ArrowRealizedOnColours_iff_mem c S a).mpr hcA q
    refine ⟨α, ?_⟩
    simp [arrowInteriorCylinder, hreal, hcCyl]
  · intro hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨α, hc⟩ := hc
    have hcCyl := arrowInteriorCylinder_subset I J ξ S a α hc
    refine ⟨hcCyl.1, ?_⟩
    have hreal : ArrowRealizedOnColours (completedPattern I ξ α) S a := by
      unfold arrowInteriorCylinder at hc
      split_ifs at hc
      · assumption
      · exact hc.elim
    apply (ArrowRealizedOnColours_iff_mem c S a).mp
    intro q
    rw [colourArrowValue_congr_on_support c.1 (completedPattern I ξ α) q.1]
    · exact hreal q
    · intro x hx
      exact completedPattern_eq_of_mem_cylinder hIJ hcCyl (hsupport q x hx)

lemma pairwiseDisjoint_arrowInteriorCylinders
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (S : Finset (Axis × Lattice)) (a : S → ℤ) :
    Pairwise (fun α β : InteriorPattern I => Disjoint
      (arrowInteriorCylinder I J ξ S a α) (arrowInteriorCylinder I J ξ S a β)) := by
  intro α β hαβ
  exact Set.disjoint_of_subset
    (arrowInteriorCylinder_subset I J ξ S a α)
    (arrowInteriorCylinder_subset I J ξ S a β)
    (pairwiseDisjoint_finiteInteriorCylinders I J ξ hαβ)

/-- Per-pattern arrow mass, including zero for incompatible or non-realizing
patterns. -/
theorem largeDiamond_arrowInteriorCylinder
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (S : Finset (Axis × Lattice)) (a : S → ℤ) (α : InteriorPattern I) :
    (μ : Measure ProperColoring).real (arrowInteriorCylinder I J ξ S a α) =
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
        if α ∈ arrowRealizingInteriorPatterns I ξ S a then
          (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) else 0 := by
  classical
  by_cases hmem : α ∈ arrowRealizingInteriorPatterns I ξ S a
  · rw [if_pos hmem]
    have hm := mem_arrowRealizingInteriorPatterns.mp hmem
    rw [arrowInteriorCylinder, if_pos hm.2,
      largeDiamond_finiteInterior_posterior hμ I J ξ hIJ hboundary α, if_pos hm.1]
  · rw [if_neg hmem]
    by_cases hreal : ArrowRealizedOnColours (completedPattern I ξ α) S a
    · have hncomp : ¬ FiniteInteriorCompatible I ξ α := by
        intro hcomp
        exact hmem (mem_arrowRealizingInteriorPatterns.mpr ⟨hcomp, hreal⟩)
      rw [arrowInteriorCylinder, if_pos hreal,
        largeDiamond_finiteInterior_posterior hμ I J ξ hIJ hboundary α,
        if_neg hncomp, mul_zero]
    · rw [arrowInteriorCylinder, if_neg hreal]
      simp

lemma measureReal_exterior_arrow_eq_sum
    (μ : Measure ProperColoring) [IsFiniteMeasure μ]
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (hIJ : Disjoint I J)
    (hsupport : ∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) :
    μ.real (finiteColoringCylinder J ξ ∩
        environmentOfColoring ⁻¹' finiteArrowPattern S a) =
      ∑ α : InteriorPattern I, μ.real (arrowInteriorCylinder I J ξ S a α) := by
  rw [exterior_arrow_preimage_eq_iUnion I J ξ S a hIJ hsupport]
  exact measureReal_iUnion_fintype (pairwiseDisjoint_arrowInteriorCylinders I J ξ S a)
    (fun _ => (isClopen_arrowInteriorCylinder _ _ _ _ _ _).1.measurableSet)

/-- **Finite-interior DLR formula for native square-ice arrows.**  On the
charged exterior-colour fibre, the mass of any finite arrow event supported on
`I ∪ J` is the exterior mass times the exact fraction of compatible interior
patterns realizing that event. -/
theorem largeDiamond_nativeArrow_finiteInteriorDLR
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (hsupport : ∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) :
    (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ ∩
        environmentOfColoring ⁻¹' finiteArrowPattern S a) =
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
        ((arrowRealizingInteriorPatterns I ξ S a).card : ℝ) *
          (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) := by
  classical
  rw [measureReal_exterior_arrow_eq_sum (μ : Measure ProperColoring)
    I J ξ S a hIJ hsupport]
  simp_rw [largeDiamond_arrowInteriorCylinder hμ I J ξ hIJ hboundary S a]
  rw [← Finset.sum_subset (Finset.subset_univ (arrowRealizingInteriorPatterns I ξ S a))]
  · calc
      (∑ α ∈ arrowRealizingInteriorPatterns I ξ S a,
        (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
          if α ∈ arrowRealizingInteriorPatterns I ξ S a then
            (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) else 0) =
          ∑ _α ∈ arrowRealizingInteriorPatterns I ξ S a,
            (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
              (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) := by
        apply Finset.sum_congr rfl
        intro α hα
        rw [if_pos hα]
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  · intro α _hα hnot
    rw [if_neg hnot, mul_zero]

/-- The same identity as a conditional ratio on a positively charged exterior.
This is a genuine finite-interior conditional law, including arrows incident
to the separating layer, not an independence assertion. -/
theorem largeDiamond_nativeArrow_conditionalRatio
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (hpos : 0 < (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ))
    (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (hsupport : ∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) :
    (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ ∩
        environmentOfColoring ⁻¹' finiteArrowPattern S a) /
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) =
        ((arrowRealizingInteriorPatterns I ξ S a).card : ℝ) *
          (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) := by
  rw [largeDiamond_nativeArrow_finiteInteriorDLR hμ I J ξ hIJ hboundary S a hsupport]
  have hne : (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) ≠ 0 :=
    hpos.ne'
  field_simp


/-- The anchored native arrow law pushed forward from one exterior subprobability
has the explicit finite-pattern DLR mass. -/
theorem largeDiamond_anchoredArrowLawOnExterior
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ))
    (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3)
    (hIJ : Disjoint I J) (hboundary : ObservedExteriorBoundary I J)
    (S : Finset (Axis × Lattice)) (a : S → ℤ)
    (hsupport : ∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) :
    (Measure.map environmentOfColoring
      ((μ : Measure ProperColoring).restrict (finiteColoringCylinder J ξ))).real
        (finiteArrowPattern S a) =
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
        ((arrowRealizingInteriorPatterns I ξ S a).card : ℝ) *
          (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹) := by
  change ((Measure.map environmentOfColoring
    ((μ : Measure ProperColoring).restrict (finiteColoringCylinder J ξ)))
      (finiteArrowPattern S a)).toReal = _
  rw [Measure.map_apply measurable_environmentOfColoring
    (isClopen_finiteArrowPattern S a).1.measurableSet,
    Measure.restrict_apply ((isClopen_finiteArrowPattern S a).1.measurableSet.preimage
      measurable_environmentOfColoring)]
  simpa only [Measure.real, Set.inter_comm] using
    largeDiamond_nativeArrow_finiteInteriorDLR hμ I J ξ hIJ hboundary S a hsupport

/-- Public native-arrow finite-interior DLR property. -/
def HasNativeArrowFiniteInteriorDLR (μ : ProbabilityMeasure ProperColoring) : Prop :=
  ∀ (I J : Finset (ℤ × ℤ)) (ξ : ℤ × ℤ → ZMod 3),
    Disjoint I J → ObservedExteriorBoundary I J →
    ∀ (S : Finset (Axis × Lattice)) (a : S → ℤ),
      (∀ q : S, ∀ x ∈ arrowColorSupport q.1, x ∈ I ∪ J) →
      (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ ∩
          environmentOfColoring ⁻¹' finiteArrowPattern S a) =
        (μ : Measure ProperColoring).real (finiteColoringCylinder J ξ) *
          ((arrowRealizingInteriorPatterns I ξ S a).card : ℝ) *
            (((compatibleInteriorPatterns I ξ).card : ℝ)⁻¹)

/-- Every actual large-diamond weak limit realizes the public native-arrow
finite-interior DLR interface. -/
theorem largeDiamond_hasNativeArrowFiniteInteriorDLR
    {μ : ProbabilityMeasure ProperColoring}
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) :
    HasNativeArrowFiniteInteriorDLR μ := by
  intro I J ξ hIJ hboundary S a hsupport
  exact largeDiamond_nativeArrow_finiteInteriorDLR hμ I J ξ hIJ hboundary S a hsupport

end
end SquareIce.RaySpinka.FiniteInteriorArrowDLR
