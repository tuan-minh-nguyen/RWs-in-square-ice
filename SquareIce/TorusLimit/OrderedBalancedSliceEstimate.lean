import SquareIce.TorusLimit.RectangularTorus
import SquareIce.TorusLimit.BalancedConditioning

/-!
# Conditional slice estimates for high-probability events

This file isolates the analytic step in the ordered-cylinder argument of
DKKLM, arXiv:2603.06268v1, Lemma 18.7.  If each slice event is contained in
`B` and has conditional probability at least `ε` after all earlier slices
have failed, then the probability that the first `n` slices all fail is at
most `(1 - ε)^n`.  The proof also covers null conditioning events through
`ProbabilityTheory.cond_mul_eq_inter`; no artificial positivity hypothesis is
needed.

The geometric slice events and their square-ice lower bound are not supplied
here.  In particular, the ordered limit proved below is not a statement about
the square diagonal or about arbitrary rectangular torus convergence.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

namespace SquareIce.TorusLimit.OrderedBalancedSliceEstimate

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The union of the slice events with indices strictly below `n`. -/
def sliceUnion (S : ℕ → Set Ω) (n : ℕ) : Set Ω :=
  ⋃ k, ⋃ (_ : k < n), S k

@[simp] theorem sliceUnion_zero {Ω : Type*} [MeasurableSpace Ω]
    (S : ℕ → Set Ω) : sliceUnion S 0 = ∅ := by
  ext x
  simp [sliceUnion]

theorem sliceUnion_succ {Ω : Type*} [MeasurableSpace Ω] (S : ℕ → Set Ω) (n : ℕ) :
    sliceUnion S (n + 1) = sliceUnion S n ∪ S n := by
  ext x
  constructor
  · intro hx
    simp only [sliceUnion, Set.mem_iUnion] at hx
    obtain ⟨k, hk, hx⟩ := hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
    · exact Set.mem_union_left _ (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hkn, hx⟩⟩)
    · exact Set.mem_union_right _ hx
  · intro hx
    rcases hx with hx | hx
    · simp only [sliceUnion, Set.mem_iUnion] at hx ⊢
      obtain ⟨k, hk, hx⟩ := hx
      exact ⟨k, Nat.lt_succ_of_lt hk, hx⟩
    · simp only [sliceUnion, Set.mem_iUnion]
      exact ⟨n, Nat.lt_succ_self n, hx⟩

theorem mem_sliceUnion_of_lt {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Set Ω} {n k : ℕ} {x : Ω}
    (hk : k < n) (hx : x ∈ S k) : x ∈ sliceUnion S n :=
  Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk, hx⟩⟩

theorem sliceUnion_subset {Ω : Type*} [MeasurableSpace Ω] {S : ℕ → Set Ω} {B : Set Ω}
    (hsub : ∀ n, S n ⊆ B) (n : ℕ) : sliceUnion S n ⊆ B := by
  intro x hx
  simp only [sliceUnion, Set.mem_iUnion] at hx
  obtain ⟨k, _, hx⟩ := hx
  exact hsub k hx

theorem measurableSet_sliceUnion {S : ℕ → Set Ω}
    (hS : ∀ n, MeasurableSet (S n)) (n : ℕ) :
    MeasurableSet (sliceUnion S n) := by
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iUnion
  intro _
  exact hS k

/-- A conditional lower bound becomes an intersection lower bound, including
when the conditioning event has measure zero. -/
theorem mul_measureReal_le_inter_of_le_cond
    (μ : Measure Ω) [IsProbabilityMeasure μ] {s t : Set Ω}
    (hs : MeasurableSet s) {ε : ℝ}
    (hcond : ε ≤ (μ[|s]).real t) :
    ε * μ.real s ≤ μ.real (s ∩ t) := by
  have hproduct := congrArg ENNReal.toReal
    (ProbabilityTheory.cond_mul_eq_inter hs t μ)
  simp only [ENNReal.toReal_mul] at hproduct
  change (μ[|s]).real t * μ.real s = μ.real (s ∩ t) at hproduct
  calc
    ε * μ.real s ≤ (μ[|s]).real t * μ.real s :=
      mul_le_mul_of_nonneg_right hcond measureReal_nonneg
    _ = μ.real (s ∩ t) := hproduct

/-- **Conditional slice-product estimate.**  All earlier failures form the
conditioning event on the left.  No independence or positive-past assumption
is used. -/
theorem measureReal_compl_sliceUnion_le
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet (S n)) {ε : ℝ}
    (hε : ε ≤ 1) (n : ℕ)
    (hcond : ∀ k < n, ε ≤ (μ[|(sliceUnion S k)ᶜ]).real (S k)) :
    μ.real (sliceUnion S n)ᶜ ≤ (1 - ε) ^ n := by
  induction n with
  | zero => simp [probReal_univ]
  | succ n ih =>
      have hU : MeasurableSet (sliceUnion S n) := measurableSet_sliceUnion hS n
      have hinter := mul_measureReal_le_inter_of_le_cond μ hU.compl
        (hcond n (Nat.lt_succ_self n))
      have ih' : μ.real (sliceUnion S n)ᶜ ≤ (1 - ε) ^ n :=
        ih (fun k hk => hcond k (Nat.lt_succ_of_lt hk))
      have hdecomp := measureReal_inter_add_sdiff
        (μ := μ) (s := (sliceUnion S n)ᶜ) (t := S n) (hS n)
      have hstep : μ.real ((sliceUnion S n)ᶜ \ S n) ≤
          (1 - ε) * μ.real (sliceUnion S n)ᶜ := by
        nlinarith
      have hpow : (1 - ε) * μ.real (sliceUnion S n)ᶜ ≤
          (1 - ε) * (1 - ε) ^ n :=
        mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hε)
      have hcompl : (sliceUnion S (n + 1))ᶜ = (sliceUnion S n)ᶜ \ S n := by
        rw [sliceUnion_succ, Set.compl_union]
        rfl
      rw [hcompl, pow_succ]
      calc
        μ.real ((sliceUnion S n)ᶜ \ S n) ≤
            (1 - ε) * μ.real (sliceUnion S n)ᶜ := hstep
        _ ≤ (1 - ε) * (1 - ε) ^ n := hpow
        _ = (1 - ε) ^ n * (1 - ε) := by ring

/-- The same estimate as a lower bound for any event containing every slice. -/
theorem one_sub_pow_le_measureReal_of_slice_subset
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet (S n)) {ε : ℝ} (hε : ε ≤ 1)
    {B : Set Ω} (hB : MeasurableSet B) (hsub : ∀ n, S n ⊆ B) (n : ℕ)
    (hcond : ∀ k < n, ε ≤ (μ[|(sliceUnion S k)ᶜ]).real (S k)) :
    1 - (1 - ε) ^ n ≤ μ.real B := by
  have htail := measureReal_compl_sliceUnion_le μ S hS hε n hcond
  have hcompl : μ.real Bᶜ ≤ μ.real (sliceUnion S n)ᶜ :=
    measureReal_mono (Set.compl_subset_compl.mpr (sliceUnion_subset hsub n))
  rw [measureReal_compl hB, probReal_univ] at hcompl
  linarith

/-- Under the same conditional floor, the partial slice-union probabilities
converge to one. -/
theorem tendsto_measureReal_sliceUnion
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : ℕ → Set Ω)
    (hS : ∀ n, MeasurableSet (S n)) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : ∀ n, ε ≤ (μ[|(sliceUnion S n)ᶜ]).real (S n)) :
    Tendsto (fun n => μ.real (sliceUnion S n)) atTop (𝓝 1) := by
  have hgeom : Tendsto (fun n : ℕ => (1 - ε) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1) (by linarith)
  have htail : Tendsto (fun n => μ.real (sliceUnion S n)ᶜ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => measureReal_nonneg)
      (fun n => measureReal_compl_sliceUnion_le μ S hS hε1 n
        (fun k _ => hcond k)) hgeom
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := hone.sub htail
  simp only [sub_zero] at hlim
  exact Filter.Tendsto.congr (fun n => by
    rw [measureReal_compl (measurableSet_sliceUnion hS n), probReal_univ,
      sub_sub_cancel]) hlim

end

end SquareIce.TorusLimit.OrderedBalancedSliceEstimate


namespace SquareIce.TorusLimit

open SquareIce Environment Environment.Torus
open OrderedBalancedSliceEstimate

noncomputable section

/-- DKKLM balancedness on the native rectangular torus: every vertical column
has equally many forward and backward horizontal arrows. -/
def RectBalanced {M L : ℕ} [NeZero M] [NeZero L]
    (ω : RectIceEnvironment M L) : Prop :=
  ∀ a : ZMod M, ∑ b : ZMod L, arrowIntValue (ω.1.arrow (a, b) 0) = 0

/-- The actual rectangular balanced sector. -/
def RectBalancedEnvironment (M L : ℕ) [NeZero M] [NeZero L] :=
  {ω : RectIceEnvironment M L // RectBalanced ω}

noncomputable instance rectBalancedEnvironmentFintype (M L : ℕ)
    [NeZero M] [NeZero L] : Fintype (RectBalancedEnvironment M L) := by
  classical
  exact Subtype.fintype _

instance rectBalancedEnvironmentMeasurableSpace (M L : ℕ)
    [NeZero M] [NeZero L] : MeasurableSpace (RectBalancedEnvironment M L) := ⊤

instance rectBalancedEnvironmentMeasurableSingletonClass (M L : ℕ)
    [NeZero M] [NeZero L] :
    MeasurableSingletonClass (RectBalancedEnvironment M L) := ⟨fun _ => trivial⟩

/-- Probability of balancedness under the actual unconditioned rectangular
uniform law. -/
noncomputable def rectBalancedProbability (M L : ℕ) [NeZero M] [NeZero L] : ℝ :=
  (rectUniformMeasure M L).real {ω | RectBalanced ω}

/-- Exact finite-cardinality formula for rectangular balancedness. -/
theorem rectBalancedProbability_eq_card (M L : ℕ) [NeZero M] [NeZero L] :
    rectBalancedProbability M L =
      (Fintype.card (RectBalancedEnvironment M L) : ℝ) /
        Fintype.card (RectIceEnvironment M L) := by
  classical
  rw [rectBalancedProbability, Measure.real_def, rectUniformMeasure_apply]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  rfl

/-- The square specialization is definitionally the pre-existing balanced
predicate and rectangle probability is the corresponding uniform-sector
probability. -/
theorem rectBalanced_square_iff {n : ℕ} [NeZero n]
    (ω : RectIceEnvironment n n) :
    Balanced (squareIceEnvironmentEquiv n ω) ↔ RectBalanced ω := Iff.rfl

/-- Native rectangular form of the finite conditional slice estimate. -/
theorem one_sub_pow_le_rectBalancedProbability
    (M L : ℕ) [NeZero M] [NeZero L] (S : ℕ → Set (RectIceEnvironment M L))
    {ε : ℝ} (hε : ε ≤ 1)
    (hsub : ∀ n, S n ⊆ {ω | RectBalanced ω}) (n : ℕ)
    (hcond : ∀ k < n, ε ≤
      ((rectUniformMeasure M L)[|(sliceUnion S k)ᶜ]).real (S k)) :
    1 - (1 - ε) ^ n ≤ rectBalancedProbability M L := by
  apply one_sub_pow_le_measureReal_of_slice_subset
    (rectUniformMeasure M L) S (fun _ => trivial) hε trivial hsub n hcond

/-- **Ordered high-probability gate on actual rectangular tori.**  At fixed
vertical side length `L`, suppose each horizontal size `m+1` has a family of
slice events contained in balancedness and a uniform conditional success
floor `ε > 0`, even after every earlier slice has failed.  Then the actual
balanced probabilities tend to one as `m → ∞`.

This is the exact analytic content isolated from DKKLM Lemma 18.7.  It is not
the square-diagonal assertion: `ε` may depend on fixed `L`, and no estimate
uniform in `L` is supplied. -/
theorem tendsto_rectBalancedProbability_of_slice_floor
    (L : ℕ) [NeZero L]
    (S : (m : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) L))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : ∀ m k, k < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) L)[|(sliceUnion (S m) k)ᶜ]).real (S m k))
    (hsub : ∀ m n, S m n ⊆ {ω | RectBalanced ω}) :
    Tendsto (fun m => rectBalancedProbability (m + 1) L) atTop (𝓝 1) := by
  have hgeom : Tendsto (fun n : ℕ => (1 - ε) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε1) (by linarith)
  have hshift : Tendsto (fun m : ℕ => (1 - ε) ^ (m + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def] using hgeom.comp (tendsto_add_atTop_nat 1)
  have hbound (m : ℕ) :
      (rectUniformMeasure (m + 1) L).real {ω | RectBalanced ω}ᶜ ≤
        (1 - ε) ^ (m + 1) := by
    have h := one_sub_pow_le_rectBalancedProbability (m + 1) L (S m) hε1
      (hsub m) (m + 1) (hcond m)
    rw [rectBalancedProbability] at h
    rw [measureReal_compl (show MeasurableSet
      {ω : RectIceEnvironment (m + 1) L | RectBalanced ω} from trivial),
      probReal_univ]
    linarith
  have htail : Tendsto (fun m =>
      (rectUniformMeasure (m + 1) L).real {ω | RectBalanced ω}ᶜ)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg) hbound hshift
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := hone.sub htail
  simp only [sub_zero] at hlim
  apply Filter.Tendsto.congr (fun m => ?_) hlim
  rw [rectBalancedProbability, measureReal_compl (show MeasurableSet
    {ω : RectIceEnvironment (m + 1) L | RectBalanced ω} from trivial),
    probReal_univ, sub_sub_cancel]

end

end SquareIce.TorusLimit


namespace SquareIce.TorusLimit

open SquareIce Environment Environment.Torus InfiniteVolume EnvironmentCompact
open OrderedBalancedSliceEstimate

noncomputable section

/-- The actual rectangular balanced law, obtained by conditioning the raw
rectangular uniform law and then taking its native periodic lift.  When the
balanced event is null, Lean's conditional measure is zero; positivity is
proved separately from the slice premise. -/
noncomputable def rectBalancedFiniteVolumeMeasure
    (M L : ℕ) [NeZero M] [NeZero L] : Measure Environment :=
  Measure.map rectPeriodicLift
    ((rectUniformMeasure M L)[|{ω | RectBalanced ω}])

/-- Charged fixed-cylinder numerator before dividing by the balanced-sector
probability. -/
noncomputable def rectBalancedChargedProbability
    (M L : ℕ) [NeZero M] [NeZero L] (C : Set Environment) : ℝ :=
  (rectUniformMeasure M L).real
    ({ω | RectBalanced ω} ∩ rectPeriodicLift ⁻¹' C)

/-- Non-balanced error on a lifted full-plane event. -/
noncomputable def rectNonbalancedError
    (M L : ℕ) [NeZero M] [NeZero L] (C : Set Environment) : ℝ :=
  (rectUniformMeasure M L).real
    (rectPeriodicLift ⁻¹' C \ {ω | RectBalanced ω})

/-- Exact conditional-probability formula on a measurable full-plane event. -/
theorem rectBalancedFiniteVolumeMeasure_real_apply
    (M L : ℕ) [NeZero M] [NeZero L]
    {C : Set Environment} (hC : MeasurableSet C) :
    (rectBalancedFiniteVolumeMeasure M L).real C =
      rectBalancedChargedProbability M L C / rectBalancedProbability M L := by
  rw [rectBalancedFiniteVolumeMeasure, Measure.real_def,
    Measure.map_apply (measurable_rectPeriodicLift M L) hC,
    ProbabilityTheory.cond_apply (show MeasurableSet
      {ω : RectIceEnvironment M L | RectBalanced ω} from trivial)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv]
  unfold rectBalancedChargedProbability rectBalancedProbability
  simp only [Measure.real_def, div_eq_mul_inv, mul_comm]

/-- Positivity of the balanced sector follows already from the first slice;
no additional nonemptiness premise is needed. -/
theorem rectBalancedProbability_pos_of_slice_floor
    (M L : ℕ) [NeZero M] [NeZero L] (S : ℕ → Set (RectIceEnvironment M L))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : ∀ n, S n ⊆ {ω | RectBalanced ω})
    (hcond : ∀ k < 1, ε ≤
      ((rectUniformMeasure M L)[|(sliceUnion S k)ᶜ]).real (S k)) :
    0 < rectBalancedProbability M L := by
  have h := one_sub_pow_le_rectBalancedProbability M L S hε1 hsub 1 hcond
  have he : (1 : ℝ) - (1 - ε) ^ 1 = ε := by ring
  rw [he] at h
  exact lt_of_lt_of_le hε0 h

/-- The conditional rectangular law is a probability measure whenever its
balanced event has nonzero raw mass. -/
theorem rectBalancedFiniteVolumeMeasure_isProbability
    (M L : ℕ) [NeZero M] [NeZero L]
    (hq : (rectUniformMeasure M L) {ω | RectBalanced ω} ≠ 0) :
    IsProbabilityMeasure (rectBalancedFiniteVolumeMeasure M L) := by
  let := ProbabilityTheory.cond_isProbabilityMeasure hq
  unfold rectBalancedFiniteVolumeMeasure
  exact Measure.isProbabilityMeasure_map (measurable_rectPeriodicLift M L).aemeasurable

/-- Raw lifted probability as a finite-state preimage probability. -/
theorem rectFiniteVolumeMeasure_real_preimage
    (M L : ℕ) [NeZero M] [NeZero L]
    {C : Set Environment} (hC : MeasurableSet C) :
    (rectFiniteVolumeMeasure M L).real C =
      (rectUniformMeasure M L).real (rectPeriodicLift ⁻¹' C) := by
  unfold rectFiniteVolumeMeasure
  exact map_measureReal_apply (measurable_rectPeriodicLift M L) hC

/-- Exact raw/charged/error decomposition. -/
theorem rectCharged_eq_raw_sub_error
    (M L : ℕ) [NeZero M] [NeZero L]
    {C : Set Environment} (hC : MeasurableSet C) :
    rectBalancedChargedProbability M L C =
      (rectFiniteVolumeMeasure M L).real C - rectNonbalancedError M L C := by
  have hdecomp := measureReal_inter_add_sdiff
    (μ := rectUniformMeasure M L) (s := rectPeriodicLift ⁻¹' C)
    (t := {ω | RectBalanced ω}) (show MeasurableSet
      {ω : RectIceEnvironment M L | RectBalanced ω} from trivial)
  rw [rectFiniteVolumeMeasure_real_preimage M L hC]
  unfold rectBalancedChargedProbability rectNonbalancedError
  rw [Set.inter_comm]
  linarith

/-- The non-balanced error is controlled by the whole exceptional sector. -/
theorem rectNonbalancedError_le_one_sub_probability
    (M L : ℕ) [NeZero M] [NeZero L] (C : Set Environment) :
    rectNonbalancedError M L C ≤ 1 - rectBalancedProbability M L := by
  have hmono : rectNonbalancedError M L C ≤
      (rectUniformMeasure M L).real {ω | RectBalanced ω}ᶜ := by
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    exact hω.2
  rw [measureReal_compl (show MeasurableSet
    {ω : RectIceEnvironment M L | RectBalanced ω} from trivial),
    probReal_univ] at hmono
  exact hmono

end

end SquareIce.TorusLimit


namespace SquareIce.TorusLimit

open SquareIce Environment Environment.Torus InfiniteVolume EnvironmentCompact
open OrderedBalancedSliceEstimate

noncomputable section

/-- At a fixed vertical side length, raw fixed-cylinder convergence and the
finite conditional slice floor imply the same limit for the actual balanced
rectangular laws. -/
theorem tendsto_rectBalancedFiniteVolumeMeasure_real_of_slice_floor
    (L : ℕ) [NeZero L] (π : ProbabilityMeasure Environment)
    (hraw : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun m => (rectFiniteVolumeMeasure (m + 1) L).real C) atTop
        (𝓝 ((π : Measure Environment).real C)))
    (S : (m : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) L))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : ∀ m k, k < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) L)[|(sliceUnion (S m) k)ᶜ]).real (S m k))
    (hsub : ∀ m n, S m n ⊆ {ω | RectBalanced ω})
    {C : Set Environment} (hC : C ∈ finiteArrowCylinders) :
    Tendsto (fun m => (rectBalancedFiniteVolumeMeasure (m + 1) L).real C)
      atTop (𝓝 ((π : Measure Environment).real C)) := by
  have hCmeas : MeasurableSet C := (isClopen_of_mem_finiteArrowCylinders hC).1.measurableSet
  have hq : Tendsto (fun m => rectBalancedProbability (m + 1) L) atTop (𝓝 1) :=
    tendsto_rectBalancedProbability_of_slice_floor L S hε0 hε1 hcond hsub
  let e : ℕ → ℝ := fun m => rectNonbalancedError (m + 1) L C
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hcomp : Tendsto (fun m => 1 - rectBalancedProbability (m + 1) L)
      atTop (𝓝 0) := by
    simpa using hone.sub hq
  have he : Tendsto e atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => measureReal_nonneg)
      (fun m => rectNonbalancedError_le_one_sub_probability (m + 1) L C) hcomp
  have hdecomp (m : ℕ) :
      rectBalancedChargedProbability (m + 1) L C =
        (rectFiniteVolumeMeasure (m + 1) L).real C - e m :=
    rectCharged_eq_raw_sub_error (m + 1) L hCmeas
  have hcharged : Tendsto
      (fun m => rectBalancedChargedProbability (m + 1) L C) atTop
      (𝓝 ((π : Measure Environment).real C)) := by
    have hsub' := (hraw C hC).sub he
    simp only [sub_zero] at hsub'
    exact Filter.Tendsto.congr (fun m => (hdecomp m).symm) hsub'
  have hquot := hcharged.div hq one_ne_zero
  simp only [div_one] at hquot
  exact Filter.Tendsto.congr (fun m =>
    (rectBalancedFiniteVolumeMeasure_real_apply (m + 1) L hCmeas).symm) hquot

/-- A nonzero-denominator rectangular balanced law packaged as a probability
measure on full-plane cylinder space. -/
noncomputable def rectBalancedProbabilityMeasure
    (M L : ℕ) [NeZero M] [NeZero L]
    (hq : (rectUniformMeasure M L) {ω | RectBalanced ω} ≠ 0) :
    ProbabilityMeasure Environment :=
  ⟨rectBalancedFiniteVolumeMeasure M L,
    rectBalancedFiniteVolumeMeasure_isProbability M L hq⟩

@[simp] theorem rectBalancedProbabilityMeasure_toMeasure
    (M L : ℕ) [NeZero M] [NeZero L]
    (hq : (rectUniformMeasure M L) {ω | RectBalanced ω} ≠ 0) :
    (rectBalancedProbabilityMeasure M L hq : Measure Environment) =
      rectBalancedFiniteVolumeMeasure M L := rfl

/-- **Ordered rectangular balanced weak limit.**  Given the genuinely missing
raw fixed-cylinder limit and the genuinely missing geometric slice bound, the
actual balanced rectangular laws converge weakly to the same full-plane law.
The square diagonal is not a specialization of this theorem unless an
additional estimate uniform in `L` is proved. -/
theorem tendsto_rectBalancedProbabilityMeasure_of_slice_floor
    (L : ℕ) [NeZero L] (π : ProbabilityMeasure Environment)
    (hraw : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun m => (rectFiniteVolumeMeasure (m + 1) L).real C) atTop
        (𝓝 ((π : Measure Environment).real C)))
    (S : (m : ℕ) → ℕ → Set (RectIceEnvironment (m + 1) L))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hcond : ∀ m k, k < m + 1 → ε ≤
      ((rectUniformMeasure (m + 1) L)[|(sliceUnion (S m) k)ᶜ]).real (S m k))
    (hsub : ∀ m n, S m n ⊆ {ω | RectBalanced ω}) :
    ∃ hq : ∀ m, (rectUniformMeasure (m + 1) L) {ω | RectBalanced ω} ≠ 0,
      Tendsto (fun m => rectBalancedProbabilityMeasure (m + 1) L (hq m))
        atTop (𝓝 π) := by
  have hp (m : ℕ) : 0 < rectBalancedProbability (m + 1) L :=
    rectBalancedProbability_pos_of_slice_floor (m + 1) L (S m) hε0 hε1
      (hsub m) (fun k hk => by
        have hk0 : k = 0 := by omega
        subst k
        exact hcond m 0 (by omega))
  let hq : ∀ m, (rectUniformMeasure (m + 1) L) {ω | RectBalanced ω} ≠ 0 :=
    fun m => (measureReal_ne_zero_iff).mp (hp m).ne'
  refine ⟨hq, ?_⟩
  apply tendsto_of_finiteArrowCylinder_tendsto
    (fun m => rectBalancedProbabilityMeasure (m + 1) L (hq m)) π
  intro C hC
  simpa only [rectBalancedProbabilityMeasure_toMeasure] using
    (tendsto_rectBalancedFiniteVolumeMeasure_real_of_slice_floor
      L π hraw S hε0 hε1 hcond hsub hC)

end

end SquareIce.TorusLimit
