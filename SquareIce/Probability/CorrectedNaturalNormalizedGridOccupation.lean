/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.

The strict-left-sampling argument is natively re-elaborated from TauCeti
PR31917, commit e480c6bf8faa793fca778fd6df7238945729ab4f,
`TauCeti/Probability/Process/Predictable/Basic.lean` (Apache-2.0).
No foreign compiled artifact is used; the native toolchain here is 4.33.1,
not the upstream source's 4.36.0-rc2 toolchain.
-/
import SquareIce.Probability.CorrectedNaturalFittedCompensatedSquare
import SquareIce.Probability.ContinuousNaturalTimeGridCovariation
import SquareIce.Probability.PhysicalNormalizedDiagonalBracket
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Literal physical occupation and its normalized finite-grid identification

Strict-left sampling proves that a strongly adapted process with left-continuous
sample paths is itself strongly predictable.  Applied to the literal physical
occupation, the result uses the existing reconstruction and null-visibility
premises and does not pass through an AE-modification.

On every finite natural-time grid, the normalized Hermitian diagonal Doob
compensator is then identified by conditional occupation increments and the
complete remaining-current/unfinished self-cross correction.  No mesh limit,
occupation-only continuous bracket, residue negligibility or tightness is
claimed.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set Topology TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory Interval ComplexConjugate

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

noncomputable section

/-- Positive-grid strict-left sampling used for an every-path predictable
selection. -/
private noncomputable def wave93LeftSample (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) / (n + 1)

private lemma wave93LeftSample_mem (n : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    t ∈ Ioc (wave93LeftSample n t) (wave93LeftSample n t + 1 / (n + 1)) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : 1 ≤ ⌈t * (n + 1)⌉₊ := Nat.one_le_ceil_iff.mpr (mul_pos ht hn)
  have hh := (Nat.ceil_eq_iff (by omega : ⌈t * (n + 1)⌉₊ ≠ 0)).mp rfl
  constructor
  · exact (div_lt_iff₀ hn).mpr hh.1
  · rw [wave93LeftSample, ← add_div, le_div_iff₀ hn]
    have he : ((⌈t * (n + 1)⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * (n + 1)⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel hc
    rw [he]
    exact hh.2

private lemma wave93LeftSample_zero (n : ℕ) : wave93LeftSample n 0 = 0 := by
  simp [wave93LeftSample]

private lemma wave93LeftSample_le (n : ℕ) (t : ℝ≥0) : wave93LeftSample n t ≤ t := by
  by_cases ht : t = 0
  · simp [ht, wave93LeftSample_zero]
  · exact (wave93LeftSample_mem n (pos_iff_ne_zero.mpr ht)).1.le

private lemma wave93LeftSample_eq (n k : ℕ) {t : ℝ≥0}
    (ht : t ∈ Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1))) :
    wave93LeftSample n t = k / (n + 1) := by
  have hn : (0 : ℝ≥0) < n + 1 := by positivity
  have hc : ⌈t * (n + 1)⌉₊ = k + 1 := by
    apply (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr
    simpa using And.intro ((div_lt_iff₀ hn).mp ht.1) ((le_div_iff₀ hn).mp ht.2)
  simp [wave93LeftSample, hc]

private lemma tendsto_wave93LeftSample (t : ℝ≥0) :
    Tendsto (fun n => wave93LeftSample n t) atTop (𝓝 t) := by
  apply NNReal.tendsto_coe.mp
  have hi : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) := by
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hlo : Tendsto (fun n : ℕ => (t : ℝ) - 1 / (n + 1)) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro n
    by_cases ht : t = 0
    · simp only [ht, wave93LeftSample_zero, NNReal.coe_zero, zero_sub, neg_nonpos]
      positivity
    · have h := (wave93LeftSample_mem n (pos_iff_ne_zero.mpr ht)).2
      exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  · intro n
    exact_mod_cast wave93LeftSample_le n t

variable {Ω E : Type*} {m : MeasurableSpace Ω} [TopologicalSpace E]
  [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma measurable_wave93LeftSample {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u) (n : ℕ) :
    Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω => u (wave93LeftSample n p.1) p.2) := by
  intro A hA
  have he : (fun p : ℝ≥0 × Ω => u (wave93LeftSample n p.1) p.2) ⁻¹' A =
      ({0} ×ˢ (u 0 ⁻¹' A)) ∪ ⋃ k : ℕ,
        Ioc ((k : ℝ≥0) / (n + 1)) ((k + 1 : ℕ) / (n + 1)) ×ˢ
          (u (k / (n + 1)) ⁻¹' A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_iUnion]
    constructor
    · intro hp
      by_cases ht : p.1 = 0
      · exact Or.inl ⟨ht, by simpa [ht, wave93LeftSample_zero] using hp⟩
      · refine Or.inr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_, ?_⟩
        · have h := wave93LeftSample_mem n (pos_iff_ne_zero.mpr ht)
          convert h using 1
          simp [wave93LeftSample, Nat.cast_add, add_div]
        · simpa only [wave93LeftSample] using hp
    · rintro (⟨ht, hp⟩ | ⟨k, ht, hp⟩)
      · simpa [ht, wave93LeftSample_zero] using hp
      · simpa only [wave93LeftSample_eq n k ht] using hp
  rw [he]
  exact (measurableSet_predictable_singleton_bot_prod ((hu 0).measurable hA)).union
    (.iUnion fun k => measurableSet_predictable_Ioc_prod _ _ ((hu _).measurable hA))

private lemma stronglyMeasurable_wave93LeftSample {ℱ : Filtration ℝ≥0 m}
    {u : ℝ≥0 → Ω → E} (hu : StronglyAdapted ℱ u) (n : ℕ) :
    StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω => u (wave93LeftSample n p.1) p.2) := by
  have hs : IsSeparable (⋃ k : ℕ, Set.range (u (k / (n + 1)))) :=
    .iUnion fun k => (hu (k / (n + 1))).isSeparable_range
  refine stronglyMeasurable_iff_measurable_separable.mpr
    ⟨measurable_wave93LeftSample hu n, hs.mono ?_⟩
  rintro _ ⟨p, rfl⟩
  refine Set.mem_iUnion.mpr ⟨⌈p.1 * (n + 1)⌉₊ - 1, ?_⟩
  dsimp only [wave93LeftSample]
  exact Set.mem_range_self p.2

omit [MeasurableSpace E] [BorelSpace E] in
/-- A strongly adapted process whose every sample path is left-continuous is
strongly predictable on the same raw filtration.  Unlike an AE-modification
argument, the strict-left limit is equal to the original process at every path
and time. -/
theorem isStronglyPredictable_of_stronglyAdapted_of_isLeftContinuous
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E}
    (hu : StronglyAdapted ℱ u)
    (hc : ∀ ω t, ContinuousWithinAt (fun s => u s ω) (Iio t) t) :
    IsStronglyPredictable ℱ u := by
  borelize E
  apply stronglyMeasurable_of_tendsto atTop (stronglyMeasurable_wave93LeftSample hu)
  apply tendsto_pi_nhds.mpr
  intro p
  exact (continuousWithinAt_Iio_iff_Iic.mp (hc p.2 p.1)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_wave93LeftSample p.1, .of_forall fun n => wave93LeftSample_le n p.1⟩)

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

/-- The literal physical occupation is strongly predictable, not merely an
AE-indistinguishable selected version, under the same reconstruction and
null-visibility hypotheses that make it literally strongly adapted. -/
theorem isStronglyPredictable_fixedTimePhysicalBracketOccupation_of_reconstruction
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    IsStronglyPredictable (correctedNaturalFiltration i F ω start)
      (fixedTimePhysicalBracketOccupation i F ω start) := by
  apply isStronglyPredictable_of_stronglyAdapted_of_isLeftContinuous
    (stronglyAdapted_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull)
  intro z t
  exact (continuous_fixedTimePhysicalBracketOccupation i F ω start z).continuousWithinAt

/-- The exact every-fibre path package required of a continuous diagonal Whitt
candidate.  Only the compensated-product martingale is deliberately absent. -/
theorem fixedTimePhysicalBracketOccupation_whittPathPackage
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    IsStronglyPredictable (correctedNaturalFiltration i F ω start)
        (fixedTimePhysicalBracketOccupation i F ω start) ∧
      (∀ t, Integrable (fixedTimePhysicalBracketOccupation i F ω start t)
        (independentQuenchedLaw ω start)) ∧
      (∀ z, LocallyBoundedVariationOn
        (fun t => fixedTimePhysicalBracketOccupation i F ω start t z) Set.univ) ∧
      (∀ z, Continuous (fun t => fixedTimePhysicalBracketOccupation i F ω start t z)) ∧
      (∀ z, fixedTimePhysicalBracketOccupation i F ω start 0 z = 0) ∧
      (∀ T z, realPathMaxJump
        (fun t => fixedTimePhysicalBracketOccupation i F ω start t z) T = 0) := by
  exact ⟨isStronglyPredictable_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull,
    integrable_fixedTimePhysicalBracketOccupation i F ω start,
    locallyBoundedVariationOn_fixedTimePhysicalBracketOccupation i F ω start,
    continuous_fixedTimePhysicalBracketOccupation i F ω start,
    fixedTimePhysicalBracketOccupation_zero i F ω start,
    realPathMaxJump_fixedTimePhysicalBracketOccupation i F ω start⟩

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.NaturalPhysicalOccupationCandidate
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.PhysicalOccupationConditionalDefect
open SquareIce.FullPlaneWalk.PhysicalOccupationFittedIncrement
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.RealTimeSecondMoment

private lemma condExp_mul_conj_self_eq_ofReal_grid
    {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : MeasurableSpace Ω} {G : Ω → ℂ}
    (hG : MemLp G 2 P) :
    P[fun z => G z * conj (G z) | m] =ᵐ[P]
      fun z => (P[fun w => Complex.normSq (G w) | m] z : ℂ) := by
  have hGstar : MemLp (fun z => conj (G z)) 2 P := by
    change MemLp (star G) 2 P
    exact hG.star
  have hprod : Integrable (fun z => G z * conj (G z)) P :=
    hG.integrable_mul hGstar
  have hnorm : Integrable (fun z => Complex.normSq (G z)) P := by
    have h := hG.norm.integrable_sq
    simpa only [Complex.normSq_eq_norm_sq] using h
  have hcomm := Complex.ofRealCLM.comp_condExp_comm (μ := P) (m := m) hnorm
  have heq : (fun z => G z * conj (G z)) =
      (Complex.ofRealCLM ∘ fun z => Complex.normSq (G z)) := by
    funext z
    exact Complex.mul_conj (G z)
  rw [heq]
  filter_upwards [hcomm] with z hz
  exact hz.symm

/-- **Normalized random finite-grid occupation identification, one step.**
The conditional future occupation increment is accompanied by both endpoints
of the full current/unfinished-residue correction.  In particular this is not
the realised occupation increment and not an expectation-only formula. -/
theorem normalizedContinuousWindowGridCovariation_add_one_eq_physicalOccupation_currentResidue
    (a : ℝ) {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i i F ω start s δ (n + 1) =ᵐ[
      independentQuenchedLaw ω start] fun z =>
      normalizedContinuousWindowGridCovariation a i i F ω start s δ n z +
        (a ^ 2)⁻¹ • (((
          (independentQuenchedLaw ω start)[
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ (n + 1)) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ n)] z -
          fixedTimePhysicalBracketOccupation i F ω start (correctedGridTime s δ n) z +
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start
              (correctedGridTime s δ (n + 1)) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ n)] z -
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start (correctedGridTime s δ n) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ n)] z) : ℝ) : ℂ) := by
  let P := independentQuenchedLaw ω start
  let N := jointCorrectedNaturalFiltration F ω start
  let q := correctedGridTime s δ
  let O := fixedTimePhysicalBracketOccupation i F ω start
  let C := physicalCurrentResidueCorrection i F ω start
  have hst : q n ≤ q (n + 1) := monotone_correctedGridTime s δ (Nat.le_succ n)
  have hfit := condExp_normSq_realizedCorrectedIncrement_eq_occupationVersion_add_defect
    i F ω start O (stronglyAdapted_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull)
    (fun _u => Filter.EventuallyEq.rfl) hst
  have hnorm := condExp_mul_conj_self_eq_ofReal_grid
    (m := N (q n)) (memLp_realizedCorrectedIncrement_two i F ω start (q n) (q (n + 1)))
  have hgrid := continuousWindowGridCovariation_add_one i i F ω start s δ n
  filter_upwards [hgrid, hnorm, hfit] with z hgridz hnormz hfitz
  change (a ^ 2)⁻¹ • continuousWindowGridCovariation i i F ω start s δ (n + 1) z =
    (a ^ 2)⁻¹ • continuousWindowGridCovariation i i F ω start s δ n z +
      (a ^ 2)⁻¹ • (((P[O (q (n + 1)) | N (q n)] z - O (q n) z +
        P[C (q (n + 1)) | N (q n)] z - P[C (q n) | N (q n)] z) : ℝ) : ℂ)
  calc
    _ = (a ^ 2)⁻¹ • (continuousWindowGridCovariation i i F ω start s δ n z +
        P[fun w => realizedCorrectedVectorIncrement F ω start (q n) (q (n + 1)) w i *
          conj (realizedCorrectedVectorIncrement F ω start (q n) (q (n + 1)) w i) |
          N (q n)] z) := congrArg (fun x : ℂ => (a ^ 2)⁻¹ • x) hgridz
    _ = _ := by rw [hnormz, hfitz, smul_add]

/-- **Normalized random finite-grid occupation identification, whole grid.**
Every block contains its same-coordinate conditional physical occupation and
both current/unfinished correction endpoints.  The sum starts at zero by the
underlying Doob construction; no telescoping cancellation of `C` is asserted. -/
theorem normalizedContinuousWindowGridCovariation_eq_sum_physicalOccupation_currentResidue
    (a : ℝ) {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A)
    (s δ : ℝ≥0) (n : ℕ) :
    normalizedContinuousWindowGridCovariation a i i F ω start s δ n =ᵐ[
      independentQuenchedLaw ω start] fun z => ∑ k ∈ Finset.range n,
        (a ^ 2)⁻¹ • (((
          (independentQuenchedLaw ω start)[
            fixedTimePhysicalBracketOccupation i F ω start
              (correctedGridTime s δ (k + 1)) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z -
          fixedTimePhysicalBracketOccupation i F ω start (correctedGridTime s δ k) z +
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start
              (correctedGridTime s δ (k + 1)) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z -
          (independentQuenchedLaw ω start)[
            physicalCurrentResidueCorrection i F ω start (correctedGridTime s δ k) |
            jointCorrectedNaturalFiltration F ω start (correctedGridTime s δ k)] z) : ℝ) : ℂ) := by
  induction n with
  | zero =>
      filter_upwards with z
      simp only [normalizedContinuousWindowGridCovariation_zero, Finset.sum_range_zero]
  | succ n ih =>
      filter_upwards [ih,
        normalizedContinuousWindowGridCovariation_add_one_eq_physicalOccupation_currentResidue
          a R hnull s δ n] with z hzn hstep
      rw [hstep, hzn, Finset.sum_range_succ]

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

namespace SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.DeterministicTimePhysicalOccupation
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning
open SquareIce.FullPlaneWalk.CorrectedNaturalOccupationAdaptation
open SquareIce.FullPlaneWalk.CorrectedNaturalFittedCompensatedSquare

/-- **Exact remaining occupation-only bracket obstruction.**  The established
fitted square differs from the occupation-only square exactly by the projected
full current/unfinished correction.  Consequently one is a martingale iff the
other projected correction is a martingale; no residue-negligibility assertion
is hidden in this equivalence. -/
theorem martingale_normSq_sub_occupation_iff_martingale_projectedCurrentResidue
    {i : Axis} {F : BoundedObservable} {ω : Environment} {start : Lattice}
    (R : ∀ s : ℝ≥0, CorrectedNaturalPrefixReconstruction i F ω start s)
    (hnull : ∀ (s : ℝ≥0) (A : Set QuenchedSpace),
      independentQuenchedLaw ω start A = 0 →
        MeasurableSet[correctedNaturalFiltration i F ω start s] A) :
    Martingale (fun (t : ℝ≥0) z =>
        Complex.normSq (realizedCorrectedVectorProcess F ω start t z i) -
          fixedTimePhysicalBracketOccupation i F ω start t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) ↔
    Martingale (jointNaturalCurrentResidueProjection i F ω start)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start) := by
  let V := realizedCorrectedVectorProcess F ω start
  let O := fixedTimePhysicalBracketOccupation i F ω start
  let J := jointNaturalCurrentResidueProjection i F ω start
  let K := fittedCompensatedSquareProcess i F ω start O
  have hpred := isStronglyPredictable_fixedTimePhysicalBracketOccupation_of_reconstruction R hnull
  have hfit := martingale_fittedCompensatedSquareProcess i F ω start O hpred
    (fun _u => Filter.EventuallyEq.rfl)
  have hK : Martingale K (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start) := hfit.2.2
  constructor
  · intro hO
    have hsub := hO.sub hK
    have hfun : (fun t z =>
        (Complex.normSq (V t z i) - O t z) - K t z) = J := by
      funext t z
      dsimp only [K, J, V, O, fittedCompensatedSquareProcess]
      ring
    change Martingale J (jointCorrectedNaturalFiltration F ω start)
      (independentQuenchedLaw ω start)
    rw [← hfun]
    exact hsub
  · intro hJ
    have hadd := hK.add hJ
    have hfun : (fun t z => K t z + J t z) = fun t z =>
        Complex.normSq (V t z i) - O t z := by
      funext t z
      dsimp only [K, J, V, O, fittedCompensatedSquareProcess]
      ring
    change Martingale (fun t z => Complex.normSq (V t z i) - O t z)
      (jointCorrectedNaturalFiltration F ω start) (independentQuenchedLaw ω start)
    rw [← hfun]
    exact hadd

end

end SquareIce.FullPlaneWalk.CorrectedNaturalNormalizedGridOccupation
