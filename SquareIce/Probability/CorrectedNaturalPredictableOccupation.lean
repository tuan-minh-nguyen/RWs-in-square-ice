/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the upstream licence, reproduced
in SquareIce/THIRD_PARTY_NOTICES.md.
Authors: The Tau Ceti contributors

The generic strict-left-sampling argument below is adapted from TauCeti PR31917,
commit e480c6bf8faa793fca778fd6df7238945729ab4f.  See PROVENANCE.md.
-/
import SquareIce.Probability.CorrectedNaturalContinuousOccupation
import Mathlib.Probability.Process.Predictable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace

/-- Strict left endpoint sampling, private to this occupation module.  Unlike
floor sampling on half-open intervals, every positive partition node is sampled
from its strict past, so the cells are predictable rectangles `(s,t]`. -/
private noncomputable def wave88LeftSample (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma wave88LeftSample_eq_natCast_div (n : ℕ) (t : ℝ≥0) :
    wave88LeftSample n t = ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1) := rfl

private lemma wave88LeftSample_mem (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (wave88LeftSample n t) (wave88LeftSample n t + 1 / (n + 1)) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn)
  have hh := (Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl
  constructor
  · exact (div_lt_iff₀ hn).mpr hh.1
  · rw [wave88LeftSample, ← add_div, le_div_iff₀ hn]
    have he : ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * (n + 1)⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel hc
    rw [he]
    exact hh.2

private lemma wave88LeftSample_zero (n : ℕ) : wave88LeftSample n 0 = 0 := by
  simp [wave88LeftSample]

private lemma wave88LeftSample_le (n : ℕ) (t : ℝ≥0) : wave88LeftSample n t ≤ t := by
  by_cases ht : t = 0
  · simp [ht, wave88LeftSample_zero]
  · exact (wave88LeftSample_mem n (pos_iff_ne_zero.mpr ht)).1.le

private lemma wave88LeftSample_eq (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1))) :
    wave88LeftSample n t = k / (n + 1) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : ⌈t * (n + 1)⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2)
  simp [wave88LeftSample, hc]

private lemma tendsto_wave88LeftSample (t : ℝ≥0) :
    Tendsto (fun n => wave88LeftSample n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun n : ℕ => (t : ℝ) - 1 / (n + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    by_cases ht : t = 0
    · simp only [ht, wave88LeftSample_zero, NNReal.coe_zero, zero_sub, neg_nonpos]
      positivity
    · have h := (wave88LeftSample_mem n (pos_iff_ne_zero.mpr ht)).2
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  · intro n
    exact_mod_cast wave88LeftSample_le n t

variable {Ω E : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
  [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_wave88LeftSample {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u) (n : ℕ) :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => u (wave88LeftSample n p.1) p.2) := by
  intro A hA
  have he : (fun p : ℝ≥0 × Ω => u (wave88LeftSample n p.1) p.2) ⁻¹' A =
      ({0} ×ˢ (u 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
        Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1)) ×ˢ
          (u (k / (n + 1)) ⁻¹' A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_iUnion]
    constructor
    · intro hp
      by_cases ht : p.1 = 0
      · exact Or.inl ⟨ht, by simpa [ht, wave88LeftSample_zero] using hp⟩
      · refine Or.inr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_, ?_⟩
        · have h := wave88LeftSample_mem n (pos_iff_ne_zero.mpr ht)
          convert h using 1
          simp only [wave88LeftSample_eq_natCast_div, Nat.cast_add, Nat.cast_one, add_div, one_div]
        · simpa only [wave88LeftSample_eq_natCast_div] using hp
    · rintro (⟨ht, hp⟩ | ⟨k, ht, hp⟩)
      · simpa [ht, wave88LeftSample_zero] using hp
      · simpa only [wave88LeftSample_eq n k ht] using hp
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod ((hu 0).measurable hA)).union
    (.iUnion fun k => measurableSet_predictable_Ioc_prod _ _ ((hu _).measurable hA))

private lemma stronglyMeasurable_wave88LeftSample {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u) (n : ℕ) :
    StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => u (wave88LeftSample n p.1) p.2) := by
  have hs : IsSeparable (⋃ k : ℕ, Set.range (u (k / (n + 1)))) :=
    .iUnion fun k => (hu (k / (n + 1))).isSeparable_range
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨measurable_wave88LeftSample hu n, hs.mono ?_⟩
  rintro _ ⟨p, rfl⟩
  refine Set.mem_iUnion.mpr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_⟩
  dsimp only
  rw [wave88LeftSample_eq_natCast_div]
  exact Set.mem_range_self p.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- A strongly adapted process with AE left-continuous paths has a strongly
predictable indistinguishable version on the same raw filtration.  The selected
version need not be left-continuous on exceptional paths. -/
theorem stronglyAdapted_exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
    [Nonempty E] [IsCompletelyMetrizableSpace E]
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} {P : Measure Ω}
    (hu : StronglyAdapted ℱ u)
    (hc : ∀ᵐ ω ∂P, ∀ t, ContinuousWithinAt (fun s => u s ω) (Iio t) t) :
    ∃ v : ℝ≥0 → Ω → E, IsStronglyPredictable ℱ v ∧
      ∀ᵐ ω ∂P, ∀ t, v t ω = u t ω := by
  borelize E
  let v t ω := limUnder atTop (fun n => u (wave88LeftSample n t) ω)
  refine ⟨v, ?_, ?_⟩
  · let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    exact StronglyMeasurable.limUnder (stronglyMeasurable_wave88LeftSample hu)
  · filter_upwards [hc] with ω hω
    intro t
    exact ((continuousWithinAt_Iio_iff_Iic.mp (hω t)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_wave88LeftSample t, .of_forall fun n => wave88LeftSample_le n t⟩)).limUnder_eq

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation

namespace SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTime
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.PhysicalNaturalPrefixOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalContinuousOccupation

/-- **Strongly predictable corrected-natural occupation version.**  Given the
same explicit prefix reconstruction as the continuous-version theorem, there
is a process on the original raw corrected-natural filtration which is strongly
predictable and indistinguishable from the literal continuous occupation.  The
last clause separately records every fixed-time AE version statement.

The proof intersects the strict-left-sampling consistency event with the Wave
87 all-times occupation-identification event.  It does not infer an all-times
statement from the fixed-time versions, enlarge the filtration, or assert
predictability of the unreconstructed literal process. -/
theorem exists_isStronglyPredictable_occupationVersion
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s) :
    ∃ A : ℝ≥0 → QuenchedSpace → ℝ,
      IsStronglyPredictable (correctedNaturalFiltration i F ω start) A ∧
      (∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
        A t z = fixedTimePhysicalBracketOccupation i F ω start t z) ∧
      ∀ t, A t =ᵐ[independentQuenchedLaw ω start]
        fixedTimePhysicalBracketOccupation i F ω start t := by
  obtain ⟨Y, hY, _hfixedTime, hcontinuous, hliteral⟩ :=
    exists_continuous_stronglyAdapted_occupationVersion R
  have hleft : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      ContinuousWithinAt (fun s => Y s z) (Iio t) t := by
    filter_upwards [hcontinuous] with z hz
    intro t
    exact hz.1.continuousWithinAt
  obtain ⟨A, hA, hAY⟩ :=
    stronglyAdapted_exists_isStronglyPredictable_indist_of_ae_isLeftContinuous hY hleft
  have hliteral' : ∀ᵐ z ∂independentQuenchedLaw ω start, ∀ t,
      A t z = fixedTimePhysicalBracketOccupation i F ω start t z := by
    filter_upwards [hAY, hliteral] with z hAYz hliteralz
    intro t
    exact (hAYz t).trans (hliteralz t)
  refine ⟨A, hA, hliteral', ?_⟩
  intro t
  filter_upwards [hliteral'] with z hz
  exact hz t

end

end SquareIce.FullPlaneWalk.CorrectedNaturalPredictableOccupation
