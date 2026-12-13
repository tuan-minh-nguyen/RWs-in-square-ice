import SquareIce.Probability.Martingale.CompletedJumpFiniteBracket
import SquareIce.Probability.Martingale.CompletedArrivalTwoTime
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Explicit `L²` optional sampling of completed-arrival brackets

The completed-arrival process retains its original clock/choice prefixes.  We
include an exact initial-energy term in the bracket, prove that its compensated
square is a martingale, and derive stopped `L²` control and the stopped
second-moment identity from an explicit uniform energy cap and stopping tail.
Terminal square and bracket integrability are consequences, not premises.
The proof uses conditional Jensen in the literal stopped histories and Vitali
convergence.  It does not identify a completed-arrival bracket with a
real-time occupation integral or with the natural continuous-path history.
The final real-time formula retains the unfinished self/cross residue.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2

noncomputable section

variable {Ω E ι : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
lemma eLpNorm_one_tail_le_of_integral_norm_sq_le [IsProbabilityMeasure μ]
    (f : Ω → E) (_hf : AEStronglyMeasurable f μ)
    (hsq : Integrable (fun x => ‖f x‖ ^ 2) μ) {S : ℝ} (_hS : 0 ≤ S)
    (hbound : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ S) (C : ℝ≥0) (hC : 0 < C) :
    eLpNorm ({x | C ≤ ‖f x‖₊}.indicator f) 1 μ ≤ ENNReal.ofReal (S / C) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have htail_int : Integrable (fun x => (C : ℝ)⁻¹ * ‖f x‖ ^ 2) μ :=
    hsq.const_mul (C : ℝ)⁻¹
  have hpoint (x : Ω) :
      ‖{x | C ≤ ‖f x‖₊}.indicator f x‖ₑ ≤
        ENNReal.ofReal ((C : ℝ)⁻¹ * ‖f x‖ ^ 2) := by
    by_cases hx : x ∈ {x | C ≤ ‖f x‖₊}
    · have hnorm : (C : ℝ) ≤ ‖f x‖ := by exact_mod_cast hx
      rw [Set.indicator_of_mem hx]
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_eq_div, le_div_iff₀ hCpos]
      simpa only [pow_two, mul_comm] using
        (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (f x)))
    · simp [Set.indicator_of_notMem hx, norm_nonneg]
  rw [eLpNorm_one_eq_lintegral_enorm]
  calc
    (∫⁻ x, ‖{x | C ≤ ‖f x‖₊}.indicator f x‖ₑ ∂μ) ≤
        ∫⁻ x, ENNReal.ofReal ((C : ℝ)⁻¹ * ‖f x‖ ^ 2) ∂μ :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (∫ x, (C : ℝ)⁻¹ * ‖f x‖ ^ 2 ∂μ) := by
      symm
      apply ofReal_integral_eq_lintegral_ofReal htail_int
      filter_upwards with x
      positivity
    _ ≤ ENNReal.ofReal (S / C) := by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      rw [div_eq_inv_mul, inv_mul_eq_div]
      simpa only [div_eq_inv_mul, mul_comm] using
        (div_le_div_of_nonneg_right hbound hCpos.le)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A family with a uniform second-moment bound is uniformly integrable in
`L¹`.  The proof records the quantitative tail estimate `S / C`. -/
theorem uniformIntegrable_one_of_integral_norm_sq_le [IsProbabilityMeasure μ]
    (f : ι → Ω → E) (hf : ∀ i, StronglyMeasurable (f i))
    (hsq : ∀ i, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    {S : ℝ} (hS : 0 ≤ S) (hbound : ∀ i, (∫ x, ‖f i x‖ ^ 2 ∂μ) ≤ S) :
    UniformIntegrable f 1 μ := by
  have htail (C : ℝ≥0) (hC : 0 < C) (i : ι) :
      eLpNorm ({x | C ≤ ‖f i x‖₊}.indicator (f i)) 1 μ ≤
        ENNReal.ofReal (S / C) :=
    eLpNorm_one_tail_le_of_integral_norm_sq_le (f i) (hf i).aestronglyMeasurable (hsq i) hS
      (hbound i) C hC
  have hunif : UnifIntegrable f 1 μ := by
    apply unifIntegrable_of le_rfl ENNReal.one_ne_top (fun i => (hf i).aestronglyMeasurable)
    intro ε hε
    let C : ℝ≥0 := Real.toNNReal ((S + 1) / ε)
    have hCval : (C : ℝ) = (S + 1) / ε := Real.coe_toNNReal _ (by positivity)
    have hC : 0 < C := by
      rw [← NNReal.coe_pos, hCval]
      positivity
    refine ⟨C, fun i => (htail C hC i).trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    rw [hCval]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (S + 1) / ε)]
    field_simp
    nlinarith [hS, hε.le]
  refine ⟨fun i => (hf i).aestronglyMeasurable, hunif, ?_⟩
  let C : ℝ≥0 := Real.toNNReal (S + 1)
  let R : ℝ≥0 := Real.toNNReal (S + 2)
  have hCval : (C : ℝ) = S + 1 := Real.coe_toNNReal _ (by linarith)
  have hC : 0 < C := by rw [← NNReal.coe_pos, hCval]; linarith
  have hRval : (R : ℝ) = S + 2 := Real.coe_toNNReal _ (by linarith)
  refine ⟨R, fun i => ?_⟩
  rw [← ENNReal.ofReal_coe_nnreal, hRval]
  let small := {x | C ≤ ‖f i x‖₊}ᶜ.indicator (f i)
  let large := {x | C ≤ ‖f i x‖₊}.indicator (f i)
  have hdecomp : f i = small + large := by
    funext x
    by_cases hx : x ∈ {x | C ≤ ‖f i x‖₊} <;>
      simp [small, large, Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  have hsmall : eLpNorm small 1 μ ≤ ENNReal.ofReal (C : ℝ) := by
    have h := eLpNorm_le_of_ae_bound (μ := μ) (p := (1 : ℝ≥0∞)) (f := small)
      (C := (C : ℝ)) (by
        apply ae_of_all
        intro x
        by_cases hx : x ∈ {x | C ≤ ‖f i x‖₊}
        · simp [small, hx]
        · have hx' : x ∈ {x | C ≤ ‖f i x‖₊}ᶜ := hx
          simp only [small, Set.indicator_of_mem hx']
          change ¬ C ≤ ‖f i x‖₊ at hx
          have hle : ‖f i x‖₊ < C := not_le.mp hx
          exact_mod_cast hle.le)
    simpa using h
  have hlarge : eLpNorm large 1 μ ≤ ENNReal.ofReal (S / C) := htail C hC i
  calc
    eLpNorm (f i) 1 μ = eLpNorm (small + large) 1 μ := by rw [← hdecomp]
    _ ≤ eLpNorm small 1 μ + eLpNorm large 1 μ := by
      apply eLpNorm_add_le
      · exact ((hf i).indicator (stronglyMeasurable_const.measurableSet_le
          (hf i).nnnorm).compl).aestronglyMeasurable
      · exact ((hf i).indicator (stronglyMeasurable_const.measurableSet_le
          (hf i).nnnorm)).aestronglyMeasurable
      · exact le_rfl
    _ ≤ ENNReal.ofReal (C : ℝ) + ENNReal.ofReal (S / C) := add_le_add hsmall hlarge
    _ ≤ ENNReal.ofReal (S + 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), hCval]
      apply ENNReal.ofReal_le_ofReal
      have hdiv : S / (S + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith

/-- Uniform integrability is inherited by a.e. norm-dominated families. -/
theorem uniformIntegrable_one_of_dominated [IsProbabilityMeasure μ]
    {f g : ι → Ω → ℝ} (hg : UniformIntegrable g 1 μ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ)
    (hfg : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ ‖g i x‖) : UniformIntegrable f 1 μ := by
  refine ⟨hf, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hg.2.1 hε
    refine ⟨δ, hδ, fun i s hs hμs => (eLpNorm_mono_ae ?_).trans (hbound i s hs hμs)⟩
    filter_upwards [hfg i] with x hx
    by_cases hxs : x ∈ s
    · simpa only [Set.indicator_of_mem hxs, Real.norm_eq_abs] using hx
    · simp [Set.indicator_of_notMem hxs]
  · obtain ⟨C, hC⟩ := hg.2.2
    exact ⟨C, fun i => (eLpNorm_mono_ae (hfg i)).trans (hC i)⟩


/-- A real martingale stopped at an arbitrary extended stopping time remains
a martingale.  Mathlib exposes the submartingale half; applying it to `W`
and `-W` gives the two conditional-expectation inequalities. -/
theorem martingale_stoppedProcess_real {ℱ : Filtration ℕ m0}
    {W : ℕ → Ω → ℝ} (hW : Martingale W ℱ μ)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) [IsProbabilityMeasure μ] :
    Martingale (stoppedProcess W τ) ℱ μ := by
  rw [martingale_iff]
  refine ⟨?_, hW.submartingale.stoppedProcess hτ⟩
  have hneg := hW.neg.submartingale.stoppedProcess hτ
  rw [stoppedProcess_neg] at hneg
  simpa only [neg_neg] using hneg.neg

/-- Complex- and Banach-valued version of the terminal conditional-expectation
identity for a martingale converging in `L¹`. -/
theorem martingale_eq_condExp_of_tendsto_eLpNorm_one
    {ℱ : Filtration ℕ m0} {f : ℕ → Ω → E} {g : Ω → E}
    (hf : Martingale f ℱ μ) (hg : Integrable g μ)
    (hgtends : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) (n : ℕ) :
    f n =ᵐ[μ] μ[g | ℱ n] := by
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff
    (((hf.stronglyMeasurable n).mono (ℱ.le _)).sub
      (stronglyMeasurable_condExp.mono (ℱ.le _))).aestronglyMeasurable one_ne_zero]
  have ht : Tendsto (fun m => eLpNorm (μ[f m - g | ℱ n]) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgtends
      (fun m => zero_le) (fun m => eLpNorm_condExp_le_eLpNorm _ le_rfl)
  have hev : ∀ m ≥ n, eLpNorm (μ[f m - g | ℱ n]) 1 μ =
      eLpNorm (f n - μ[g | ℱ n]) 1 μ := by
    refine fun m hm => eLpNorm_congr_ae ((condExp_sub (hf.integrable m) hg _).trans ?_)
    filter_upwards [hf.2 n m hm] with x hx
    simp only [hx, Pi.sub_apply]
  exact tendsto_nhds_unique (tendsto_atTop_of_eventually_const hev) ht

omit [CompleteSpace E] in
theorem tendsto_integral_of_tendsto_eLpNorm_one
    {f : ℕ → Ω → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hlim : Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  have hreal : Tendsto (fun n => (eLpNorm (f n) 1 μ).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
  · intro n
    exact norm_nonneg _
  · intro n
    calc
      ‖∫ x, f n x ∂μ‖ ≤ ∫ x, ‖f n x‖ ∂μ := norm_integral_le_integral_norm _
      _ = (eLpNorm (f n) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_enorm]
        exact integral_norm_eq_lintegral_enorm (hf n)

omit [CompleteSpace E] in
theorem tendsto_integral_of_tendsto_eLpNorm_sub_one
    {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, Integrable (f n) μ)
    (hg : Integrable g μ)
    (hlim : Tendsto (fun n => eLpNorm (f n - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n - g) μ :=
    ((hf n).sub hg).aestronglyMeasurable
  have hdiff : Tendsto (fun n => ∫ x, (f n - g) x ∂μ) atTop (𝓝 0) :=
    tendsto_integral_of_tendsto_eLpNorm_one hmeas hlim
  have hdiff' : Tendsto (fun n => (∫ x, f n x ∂μ) - ∫ x, g x ∂μ) atTop (𝓝 0) := by
    apply hdiff.congr'
    filter_upwards with n
    simpa only [Pi.sub_apply] using (integral_sub (hf n) hg)
  have hsum := (tendsto_const_nhds (x := ∫ x, g x ∂μ)).add hdiff'
  simpa using hsum


open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.CompletedArrival
open SquareIce.FullPlaneWalk.CompletedArrival.SecondMoment

/-- Exact unconditional energy of the initial completed-jump innovation. -/
noncomputable def completedJumpInitialSecondMoment (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℝ :=
  ∫ z, Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 0)
    ∂dynkinQuenchedClockSkeletonLaw ω start

/-- Predictable energy density for the increment `M k → M (k+1)`.  At the
successor of `a` this is exactly the original history-dependent next-choice
second moment; the zeroth density is the exact initial expectation. -/
noncomputable def completedJumpBracketDensity (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℕ →
      ((ℕ → ℝ) × (ℕ → Choice)) → ℝ
  | 0, _ => completedJumpInitialSecondMoment i F ω start
  | a + 1, z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z)

/-- Cumulative completed-arrival bracket, including the initial jump. -/
noncomputable def completedJumpCumulativeBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
      ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  ∑ k ∈ Finset.range n, completedJumpBracketDensity i F ω start k

/-- The literal compensated square of the completed-arrival martingale. -/
noncomputable def completedJumpCompensatedSquare (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
      ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  fun z => Complex.normSq (completedJumpRawProcess i F ω start n z) -
    completedJumpCumulativeBracket i F ω start n z

@[simp] lemma completedJumpCumulativeBracket_zero (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCumulativeBracket i F ω start 0 z = 0 := by
  simp [completedJumpCumulativeBracket]

lemma completedJumpCumulativeBracket_succ (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCumulativeBracket i F ω start (n + 1) z =
      completedJumpCumulativeBracket i F ω start n z +
        completedJumpBracketDensity i F ω start n z := by
  simp [completedJumpCumulativeBracket, Finset.sum_range_succ]

@[simp] lemma completedJumpCompensatedSquare_zero (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpCompensatedSquare i F ω start 0 z = 0 := by
  simp [completedJumpCompensatedSquare, completedJumpRawProcess]

lemma completedJumpBracketDensity_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ completedJumpBracketDensity i F ω start k z := by
  cases k with
  | zero =>
      exact integral_nonneg fun _ => Complex.normSq_nonneg _
  | succ a =>
      exact completedJumpNextSecondMoment_nonneg i F ω start _

lemma completedJumpBracketDensity_measurable_aux (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a : ℕ) :
    Measurable (fun p : ((j : ↥(Finset.Iic a)) → ℝ) ×
      ((j : ↥(Finset.Iic a)) → Choice) =>
        completedJumpNextSecondMoment i F ω start p) := by
  let g : ((j : ↥(Finset.Iic a)) → Choice) → ℝ := fun h =>
    completedJumpNextSecondMoment i F ω start ((fun _ => 0), h)
  have hg : Measurable g := measurable_of_countable _
  have hcomp := hg.comp (measurable_snd : Measurable
    (fun p : ((j : ↥(Finset.Iic a)) → ℝ) ×
      ((j : ↥(Finset.Iic a)) → Choice) => p.2))
  convert hcomp using 1
  funext p
  rfl

lemma stronglyMeasurable_completedJumpBracketDensity (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[completedJumpFiltration k]
      (completedJumpBracketDensity i F ω start k) := by
  cases k with
  | zero => exact stronglyMeasurable_const
  | succ a =>
      have hm : StronglyMeasurable[completedJumpFiltration (a + 1)]
          (fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z)) := by
        change StronglyMeasurable[(Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))]
          (fun z => completedJumpNextSecondMoment i F ω start (completedJumpPrefix a z))
        rw [completedJumpPast_eq_comap_prefix]
        exact ((completedJumpBracketDensity_measurable_aux i F ω start a).comp
          (Measurable.of_comap_le le_rfl)).stronglyMeasurable
      exact hm

lemma integrable_completedJumpBracketDensity (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) :
    Integrable (completedJumpBracketDensity i F ω start k)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  cases k with
  | zero => exact integrable_const _
  | succ a => exact integrable_completedJumpNextSecondMoment_prefix i F ω start a

lemma stronglyMeasurable_completedJumpCumulativeBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    StronglyMeasurable[completedJumpFiltration n]
      (completedJumpCumulativeBracket i F ω start n) := by
  unfold completedJumpCumulativeBracket
  apply Finset.stronglyMeasurable_sum
  intro k hk
  apply (stronglyMeasurable_completedJumpBracketDensity i F ω start k).mono
  exact completedJumpFiltration.mono (by
    have hk' := Finset.mem_range.mp hk
    exact Nat.le_of_lt hk')

lemma integrable_completedJumpCumulativeBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (completedJumpCumulativeBracket i F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpCumulativeBracket
  exact integrable_finsetSum' _ fun k _ => integrable_completedJumpBracketDensity i F ω start k

lemma completedJumpCumulativeBracket_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ completedJumpCumulativeBracket i F ω start n z := by
  unfold completedJumpCumulativeBracket
  rw [Finset.sum_apply]
  exact Finset.sum_nonneg fun k _ => completedJumpBracketDensity_nonneg i F ω start k z

lemma monotone_completedJumpCumulativeBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    Monotone (fun n => completedJumpCumulativeBracket i F ω start n z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [completedJumpCumulativeBracket_succ]
  exact le_add_of_nonneg_right (completedJumpBracketDensity_nonneg i F ω start n z)


lemma adapted_completedJumpCompensatedSquare (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (completedJumpCompensatedSquare i F ω start) := by
  intro n
  exact (Complex.continuous_normSq.comp_stronglyMeasurable
    (adapted_completedJumpRawProcess i F ω start n)).sub
      (stronglyMeasurable_completedJumpCumulativeBracket i F ω start n)

lemma integrable_completedJumpCompensatedSquare (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (completedJumpCompensatedSquare i F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact (integrable_normSq_completedJumpRawProcess i F ω start n).sub
    (integrable_completedJumpCumulativeBracket i F ω start n)

/-- One-step martingale identity of the completed-arrival compensated square. -/
theorem condExp_completedJumpCompensatedSquare_succ (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      completedJumpCompensatedSquare i F ω start (n + 1) |
        completedJumpFiltration n] =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
      completedJumpCompensatedSquare i F ω start n := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  cases n with
  | zero =>
      have hI : Integrable (fun z =>
          Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 0)) P :=
        integrable_normSq_rawContinuousDynkinInnovation i F ω start 0
      have hnext : completedJumpCompensatedSquare i F ω start 1 =
          (fun z => Complex.normSq (rawContinuousDynkinInnovation z.1 i F ω start z.2 0) -
            completedJumpInitialSecondMoment i F ω start) := by
        funext z
        simp [completedJumpCompensatedSquare, completedJumpCumulativeBracket,
          completedJumpBracketDensity, completedJumpRawProcess]
      change P[completedJumpCompensatedSquare i F ω start 1 | ⊥] =ᵐ[P]
        completedJumpCompensatedSquare i F ω start 0
      rw [hnext, condExp_bot, integral_sub hI (integrable_const _),
        integral_const, probReal_univ, one_smul]
      filter_upwards with z
      simp [P, completedJumpCompensatedSquare, completedJumpInitialSecondMoment,
        completedJumpRawProcess]
  | succ a =>
      let Q : ((ℕ → ℝ) × (ℕ → Choice)) → ℝ := fun z =>
        Complex.normSq (completedJumpRawProcess i F ω start (a + 2) z)
      let A := completedJumpCumulativeBracket i F ω start (a + 1)
      let B := completedJumpBracketDensity i F ω start (a + 1)
      let m : MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice)) :=
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))
      have hnext : completedJumpCompensatedSquare i F ω start (a + 2) = Q - (A + B) := by
        funext z
        dsimp only [Q, A, B, completedJumpCompensatedSquare]
        rw [completedJumpCumulativeBracket_succ]
        rfl
      have hQint : Integrable Q P := integrable_normSq_completedJumpRawProcess i F ω start (a + 2)
      have hAint : Integrable A P := integrable_completedJumpCumulativeBracket i F ω start (a + 1)
      have hBint : Integrable B P := integrable_completedJumpBracketDensity i F ω start (a + 1)
      have hsub := condExp_sub (μ := P) hQint (hAint.add hBint) m
      have hadd := condExp_add (μ := P) hAint hBint m
      have hstep : P[Q | m] =ᵐ[P] fun z =>
          Complex.normSq (completedJumpRawProcess i F ω start (a + 1) z) + B z := by
        exact condExp_normSq_completedJumpRawProcess_succ i F ω start a
      have hAself : P[A | m] = A :=
        condExp_of_stronglyMeasurable (completedJumpFiltration.le (a + 1))
          (stronglyMeasurable_completedJumpCumulativeBracket i F ω start (a + 1)) hAint
      have hBself : P[B | m] = B :=
        condExp_of_stronglyMeasurable (completedJumpFiltration.le (a + 1))
          (stronglyMeasurable_completedJumpBracketDensity i F ω start (a + 1)) hBint
      change P[completedJumpCompensatedSquare i F ω start (a + 2) | m] =ᵐ[P]
        completedJumpCompensatedSquare i F ω start (a + 1)
      rw [hnext]
      filter_upwards [hsub, hadd, hstep] with z hz_sub hz_add hz_step
      rw [hz_sub]
      change P[Q | m] z - P[A + B | m] z = _
      rw [hz_step, hz_add, hAself, hBself]
      dsimp only [completedJumpCompensatedSquare, A, B]
      simp only [Pi.add_apply]
      ring

/-- **The completed-arrival compensated square is a genuine martingale for the
original clock/choice prefix filtration.** -/
theorem martingale_completedJumpCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice) :
    Martingale (completedJumpCompensatedSquare i F ω start)
      completedJumpFiltration (dynkinQuenchedClockSkeletonLaw ω start) := by
  apply martingale_nat (adapted_completedJumpCompensatedSquare i F ω start)
    (integrable_completedJumpCompensatedSquare i F ω start)
  intro n
  exact (condExp_completedJumpCompensatedSquare_succ i F ω start n).symm


/-- An explicit non-sharp uniform envelope for every predictable energy
increment.  The additive initial term avoids pretending that the zeroth
innovation has the same kernel formula as a positive-prefix innovation. -/
noncomputable def completedJumpEnergyCap (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : ℝ :=
  completedJumpInitialSecondMoment i F ω start +
    (completedJumpScalarBound F) ^ 2 + (1 / 4 : ℝ) * (1 + 8 * F.bound) ^ 2

lemma completedJumpEnergyCap_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) : 0 ≤ completedJumpEnergyCap i F ω start := by
  unfold completedJumpEnergyCap completedJumpInitialSecondMoment
  have hF : 0 ≤ F.bound := (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hI : 0 ≤ ∫ z, Complex.normSq
      (rawContinuousDynkinInnovation z.1 i F ω start z.2 0)
      ∂dynkinQuenchedClockSkeletonLaw ω start :=
    integral_nonneg fun _ => Complex.normSq_nonneg _
  positivity

lemma completedJumpNextSecondMoment_le_energyCap_aux
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a : ℕ} (p : ((j : ↥(Finset.Iic a)) → ℝ) ×
      ((j : ↥(Finset.Iic a)) → Choice)) :
    completedJumpNextSecondMoment i F ω start p ≤
      (completedJumpScalarBound F) ^ 2 + (1 / 4 : ℝ) * (1 + 8 * F.bound) ^ 2 := by
  let S : ℝ := completedJumpScalarBound F
  let D : ℝ := 1 + 8 * F.bound
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  have hF : 0 ≤ F.bound := (norm_nonneg (F.toFun (translate start ω))).trans (F.norm_le _)
  have hS : 0 ≤ S := by dsimp [S, completedJumpScalarBound]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hJint : Integrable (fun c => Complex.normSq (J c))
      (nextChoiceKernel ω start a p.2) := Integrable.of_finite
  have hconst : Integrable (fun _ : Choice => S ^ 2)
      (nextChoiceKernel ω start a p.2) := integrable_const _
  have hJbound : (∫ c, Complex.normSq (J c) ∂nextChoiceKernel ω start a p.2) ≤ S ^ 2 := by
    calc
      _ ≤ ∫ _c : Choice, S ^ 2 ∂nextChoiceKernel ω start a p.2 := by
        apply integral_mono hJint hconst
        intro c
        have hc : ‖J c‖ ≤ S := norm_nextCorrectedIncrement_le' i F ω start p.2 c
        change Complex.normSq (J c) ≤ S ^ 2
        rw [Complex.normSq_eq_norm_sq]
        exact (sq_le_sq₀ (norm_nonneg _) hS).mpr hc
      _ = S ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hdrift : Complex.normSq d ≤ D ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    apply (sq_le_sq₀ (norm_nonneg _) hD).mpr
    exact norm_continuousCorrectedDrift_le i F ω start (prefixChoices p.2) (a + 1)
  change (∫ c, Complex.normSq (J c) ∂nextChoiceKernel ω start a p.2) +
      (1 / 4 : ℝ) * Complex.normSq d ≤ S ^ 2 + (1 / 4 : ℝ) * D ^ 2
  exact add_le_add hJbound (mul_le_mul_of_nonneg_left hdrift (by norm_num))

lemma completedJumpBracketDensity_le_energyCap (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (k : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpBracketDensity i F ω start k z ≤ completedJumpEnergyCap i F ω start := by
  have hI : 0 ≤ completedJumpInitialSecondMoment i F ω start := by
    unfold completedJumpInitialSecondMoment
    exact integral_nonneg fun _ => Complex.normSq_nonneg _
  cases k with
  | zero =>
      have hother : 0 ≤ (completedJumpScalarBound F) ^ 2 +
          (1 / 4 : ℝ) * (1 + 8 * F.bound) ^ 2 := by positivity
      dsimp [completedJumpBracketDensity, completedJumpEnergyCap]
      linarith
  | succ a =>
      have h := completedJumpNextSecondMoment_le_energyCap_aux i F ω start
        (completedJumpPrefix a z)
      dsimp [completedJumpBracketDensity, completedJumpEnergyCap]
      linarith


/-- The stopped bracket is the stopped process of the cumulative literal
prefix bracket, not a fresh real-time occupation integral. -/
noncomputable def completedJumpStoppedBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (n : ℕ) : ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  stoppedProcess (completedJumpCumulativeBracket i F ω start) τ n

/-- Exact finite stopped-increment expansion of the truncated completed-arrival
bracket. -/
lemma completedJumpStoppedBracket_eq_sum_indicator (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpStoppedBracket i F ω start τ n z =
      ∑ k ∈ Finset.range n, {x | (k : WithTop ℕ) < τ x}.indicator
        (completedJumpBracketDensity i F ω start k) z := by
  let A := completedJumpCumulativeBracket i F ω start
  let B := completedJumpBracketDensity i F ω start
  let ρ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ :=
    fun x => min (τ x) (n : WithTop ℕ)
  have hρfin : ρ z ≠ ⊤ := by
    apply ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
    exact min_le_right _ _
  lift ρ z to ℕ using hρfin with m hm
  have hmn : m ≤ n := by
    have hle : ρ z ≤ (n : WithTop ℕ) := min_le_right _ _
    rw [← hm] at hle
    exact WithTop.coe_le_coe.mp hle
  have hstopped : completedJumpStoppedBracket i F ω start τ n z =
      stoppedValue A ρ z := by
    change stoppedValue A (fun x => min (n : WithTop ℕ) (τ x)) z = stoppedValue A ρ z
    congr 1
    funext x
    exact min_comm _ _
  rw [hstopped, stoppedValue_eq_initial_add_tsum_stoppedIncrement_of_eq hm.symm]
  have hzero : ∀ k ∉ Finset.range n, stoppedIncrement A ρ k z = 0 := by
    intro k hk
    have hnk : n ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
    rw [stoppedIncrement_of_eq hm.symm, if_neg (by omega)]
  rw [tsum_eq_sum hzero]
  have hAzero : A 0 z = 0 := completedJumpCumulativeBracket_zero i F ω start z
  rw [hAzero, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hiff : k < m ↔ (k : WithTop ℕ) < τ z := by
    constructor
    · intro hkm
      have hkρ : (k : WithTop ℕ) < ρ z := by
        rw [← hm]
        exact WithTop.coe_lt_coe.mpr hkm
      change (k : WithTop ℕ) < min (τ z) (n : WithTop ℕ) at hkρ
      exact (lt_min_iff.mp hkρ).1
    · intro hkτ
      have hkρ : (k : WithTop ℕ) < ρ z := by
        change (k : WithTop ℕ) < min (τ z) (n : WithTop ℕ)
        exact lt_min hkτ (by exact_mod_cast hkn)
      rw [← hm] at hkρ
      exact WithTop.coe_lt_coe.mp hkρ
  rw [stoppedIncrement_of_eq hm.symm]
  by_cases hkτ : (k : WithTop ℕ) < τ z
  · rw [if_pos (hiff.mpr hkτ), Set.indicator_of_mem (show z ∈ {x | (k : WithTop ℕ) < τ x} from hkτ)]
    dsimp only [A, B]
    simp only [Pi.sub_apply]
    rw [completedJumpCumulativeBracket_succ]
    ring
  · rw [if_neg (fun h => hkτ (hiff.mp h)), Set.indicator_of_notMem (show z ∉ {x | (k : WithTop ℕ) < τ x} from hkτ)]

lemma integrable_completedJumpStoppedBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (n : ℕ) :
    Integrable (completedJumpStoppedBracket i F ω start τ n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_stoppedProcess hτ (integrable_completedJumpCumulativeBracket i F ω start) n

lemma completedJumpStoppedBracket_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (n : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ completedJumpStoppedBracket i F ω start τ n z := by
  rw [completedJumpStoppedBracket_eq_sum_indicator]
  apply Finset.sum_nonneg
  intro k hk
  by_cases h : (k : WithTop ℕ) < τ z
  · rw [Set.indicator_of_mem (show z ∈ {x | (k : WithTop ℕ) < τ x} from h)]
    exact completedJumpBracketDensity_nonneg i F ω start k z
  · simp [Set.indicator_of_notMem (show z ∉ {x | (k : WithTop ℕ) < τ x} from h)]

lemma monotone_completedJumpStoppedBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    Monotone (fun n => completedJumpStoppedBracket i F ω start τ n z) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [completedJumpStoppedBracket_eq_sum_indicator,
    completedJumpStoppedBracket_eq_sum_indicator, Finset.sum_range_succ]
  apply le_add_of_nonneg_right
  by_cases h : (n : WithTop ℕ) < τ z
  · rw [Set.indicator_of_mem (show z ∈ {x | (n : WithTop ℕ) < τ x} from h)]
    exact completedJumpBracketDensity_nonneg i F ω start n z
  · simp [Set.indicator_of_notMem (show z ∉ {x | (n : WithTop ℕ) < τ x} from h)]


/-- Uniform tail bound for every naturally truncated stopped bracket. -/
theorem integral_completedJumpStoppedBracket_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    (∫ z, completedJumpStoppedBracket i F ω start τ n z
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤
      completedJumpEnergyCap i F ω start *
        ∑' k : ℕ, (dynkinQuenchedClockSkeletonLaw ω start).real
          {z | (k : WithTop ℕ) < τ z} := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let C := completedJumpEnergyCap i F ω start
  have hterm (k : ℕ) :
      (∫ z, {x | (k : WithTop ℕ) < τ x}.indicator
        (completedJumpBracketDensity i F ω start k) z ∂P) ≤
          C * P.real {z | (k : WithTop ℕ) < τ z} := by
    have hm : MeasurableSet {x | (k : WithTop ℕ) < τ x} :=
      completedJumpFiltration.le k _ (measurableSet_stopped_gt hτ k)
    rw [integral_indicator hm]
    calc
      (∫ z in {x | (k : WithTop ℕ) < τ x},
          completedJumpBracketDensity i F ω start k z ∂P) ≤
          ∫ _z in {x | (k : WithTop ℕ) < τ x}, C ∂P := by
        exact integral_mono (integrable_completedJumpBracketDensity i F ω start k).integrableOn
          (integrable_const _).integrableOn
          (completedJumpBracketDensity_le_energyCap i F ω start k)
      _ = C * P.real {z | (k : WithTop ℕ) < τ z} := by
        rw [setIntegral_const]
        simp [mul_comm]
  calc
    (∫ z, completedJumpStoppedBracket i F ω start τ n z ∂P) =
        ∑ k ∈ Finset.range n, ∫ z, {x | (k : WithTop ℕ) < τ x}.indicator
          (completedJumpBracketDensity i F ω start k) z ∂P := by
      rw [integral_congr_ae (ae_of_all P fun z =>
        completedJumpStoppedBracket_eq_sum_indicator i F ω start τ n z)]
      apply integral_finsetSum
      intro k hk
      exact (integrable_completedJumpBracketDensity i F ω start k).indicator
        (completedJumpFiltration.le k _ (measurableSet_stopped_gt hτ k))
    _ ≤ ∑ k ∈ Finset.range n, C * P.real {z | (k : WithTop ℕ) < τ z} :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = C * ∑ k ∈ Finset.range n, P.real {z | (k : WithTop ℕ) < τ z} := by
      rw [Finset.mul_sum]
    _ ≤ C * ∑' k : ℕ, P.real {z | (k : WithTop ℕ) < τ z} := by
      apply mul_le_mul_of_nonneg_left _ (completedJumpEnergyCap_nonneg i F ω start)
      exact htail.sum_le_tsum (Finset.range n) (fun k _ => by positivity)

/-- The raw completed-arrival process at a natural truncation of an extended
stopping time. -/
noncomputable def completedJumpStoppedRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (n : ℕ) : ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  stoppedProcess (completedJumpRawProcess i F ω start) τ n

lemma completedJumpStoppedProcess_decomposition (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) (n : ℕ) :
    stoppedProcess (completedJumpCompensatedSquare i F ω start) τ n =
      fun z => Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z) -
        completedJumpStoppedBracket i F ω start τ n z := by
  rfl

/-- Every naturally truncated stopped compensated square has zero expectation. -/
theorem integral_stopped_completedJumpCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (n : ℕ) :
    (∫ z, stoppedProcess (completedJumpCompensatedSquare i F ω start) τ n z
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hmart := martingale_stoppedProcess_real
    (martingale_completedJumpCompensatedSquare i F ω start) hτ
  have heq := hmart.setIntegral_eq (μ := P) (show 0 ≤ n by omega)
    (show MeasurableSet[completedJumpFiltration 0] (Set.univ :
      Set ((ℕ → ℝ) × (ℕ → Choice))) from MeasurableSet.univ)
  simp only [Measure.restrict_univ] at heq
  calc
    _ = ∫ z, stoppedProcess (completedJumpCompensatedSquare i F ω start) τ 0 z ∂P :=
      heq.symm
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with z
      simp [stoppedProcess]

/-- Exact second-moment/bracket identity at every naturally truncated stopping
time.  In particular the initial raw value is zero. -/
theorem integral_normSq_completedJumpStoppedRawProcess (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (n : ℕ) :
    (∫ z, Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ∫ z, completedJumpStoppedBracket i F ω start τ n z
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hmem : MemLp (completedJumpStoppedRawProcess i F ω start τ n) 2 P :=
    memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n
  have hsq : Integrable (fun z => Complex.normSq
      (completedJumpStoppedRawProcess i F ω start τ n z)) P := by
    simpa only [Complex.normSq_eq_norm_sq] using
      hmem.integrable_norm_pow (by norm_num)
  have hbr := integrable_completedJumpStoppedBracket i F ω start hτ n
  have hzero := integral_stopped_completedJumpCompensatedSquare i F ω start hτ n
  rw [completedJumpStoppedProcess_decomposition] at hzero
  rw [integral_sub hsq hbr] at hzero
  exact sub_eq_zero.mp hzero


/-- The actual stopped terminal raw completed-arrival value. -/
noncomputable def completedJumpTerminalRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) :
    ((ℕ → ℝ) × (ℕ → Choice)) → ℂ :=
  stoppedValue (completedJumpRawProcess i F ω start) τ

/-- The actual stopped terminal cumulative bracket. -/
noncomputable def completedJumpTerminalBracket (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) :
    ((ℕ → ℝ) × (ℕ → Choice)) → ℝ :=
  stoppedValue (completedJumpCumulativeBracket i F ω start) τ

/-- Explicit deterministic envelope for all stopped second moments. -/
noncomputable def completedJumpTailEnergy (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) : ℝ :=
  completedJumpEnergyCap i F ω start *
    ∑' k : ℕ, (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}

lemma completedJumpTailEnergy_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) :
    0 ≤ completedJumpTailEnergy i F ω start τ := by
  unfold completedJumpTailEnergy
  exact mul_nonneg (completedJumpEnergyCap_nonneg i F ω start)
    (tsum_nonneg fun _ => by positivity)

lemma ae_tendsto_completedJumpStoppedRawProcess (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      Tendsto (fun n => completedJumpStoppedRawProcess i F ω start τ n z) atTop
        (𝓝 (completedJumpTerminalRawProcess i F ω start τ z)) := by
  filter_upwards [hfin] with z hz
  have h := tendsto_stoppedValue_min_const
    (f := completedJumpRawProcess i F ω start) (τ := τ) (ω := z) hz
  apply h.congr'
  filter_upwards with n
  simp [completedJumpStoppedRawProcess, stoppedProcess, min_comm]
  rfl

lemma ae_tendsto_completedJumpStoppedBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      Tendsto (fun n => completedJumpStoppedBracket i F ω start τ n z) atTop
        (𝓝 (completedJumpTerminalBracket i F ω start τ z)) := by
  filter_upwards [hfin] with z hz
  have h := tendsto_stoppedValue_min_const
    (f := completedJumpCumulativeBracket i F ω start) (τ := τ) (ω := z) hz
  apply h.congr'
  filter_upwards with n
  simp [completedJumpStoppedBracket, stoppedProcess, min_comm]
  rfl

lemma stronglyMeasurable_completedJumpTerminalRawProcess (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) :
    StronglyMeasurable (completedJumpTerminalRawProcess i F ω start τ) := by
  exact (measurable_stoppedValue
    (martingale_completedJumpRawProcess i F ω start).stronglyAdapted.isStronglyProgressive_of_discrete
    hτ).stronglyMeasurable.mono hτ.measurableSpace_le

lemma stronglyMeasurable_completedJumpTerminalBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) :
    StronglyMeasurable (completedJumpTerminalBracket i F ω start τ) := by
  apply ((measurable_stoppedValue _ hτ).stronglyMeasurable).mono hτ.measurableSpace_le
  have hadapted : StronglyAdapted completedJumpFiltration
      (completedJumpCumulativeBracket i F ω start) :=
    stronglyMeasurable_completedJumpCumulativeBracket i F ω start
  exact hadapted.isStronglyProgressive_of_discrete

lemma integral_normSq_completedJumpStoppedRawProcess_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    (∫ z, Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) ≤ completedJumpTailEnergy i F ω start τ := by
  rw [integral_normSq_completedJumpStoppedRawProcess i F ω start hτ]
  exact integral_completedJumpStoppedBracket_le i F ω start hτ htail n


lemma eLpNorm_completedJumpStoppedRawProcess_two_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    eLpNorm (completedJumpStoppedRawProcess i F ω start τ n) 2
      (dynkinQuenchedClockSkeletonLaw ω start) ≤
        ENNReal.ofReal ((completedJumpTailEnergy i F ω start τ) ^ (2 : ℝ)⁻¹) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let S := completedJumpTailEnergy i F ω start τ
  have hmem : MemLp (completedJumpStoppedRawProcess i F ω start τ n) 2 P :=
    memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n
  have hbound : (∫ z, Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)
      ∂P) ≤ S := integral_normSq_completedJumpStoppedRawProcess_le i F ω start hτ htail n
  rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hnonneg : 0 ≤ ∫ z, ‖completedJumpStoppedRawProcess i F ω start τ n z‖ ^ 2 ∂P :=
    integral_nonneg fun _ => sq_nonneg _
  have hbound' : (∫ z, ‖completedJumpStoppedRawProcess i F ω start τ n z‖ ^ 2 ∂P) ≤ S := by
    simpa only [Complex.normSq_eq_norm_sq] using hbound
  norm_num
  exact Real.rpow_le_rpow hnonneg hbound' (by norm_num)

/-- **Explicit stopped `L²` control at an arbitrary completed-arrival stopping
time.**  The bound is derived from the finite stopped identities; it is not a
hypothesis on the terminal stopped future. -/
theorem memLp_completedJumpTerminalRawProcess (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    MemLp (completedJumpTerminalRawProcess i F ω start τ) 2
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  refine ⟨(stronglyMeasurable_completedJumpTerminalRawProcess i F ω start hτ).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall fun n => eLpNorm_completedJumpStoppedRawProcess_two_le
      i F ω start hτ htail n)
    (fun n => (memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n).1)
    (ae_tendsto_completedJumpStoppedRawProcess i F ω start hfin))
  exact ENNReal.ofReal_lt_top


lemma completedJumpTerminalBracket_nonneg (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    0 ≤ completedJumpTerminalBracket i F ω start τ z := by
  exact completedJumpCumulativeBracket_nonneg i F ω start (τ z).untopA z

lemma ae_completedJumpStoppedBracket_le_terminal (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, ∀ n,
      completedJumpStoppedBracket i F ω start τ n z ≤
        completedJumpTerminalBracket i F ω start τ z := by
  filter_upwards [ae_tendsto_completedJumpStoppedBracket i F ω start hfin] with z hz
  intro n
  apply ge_of_tendsto hz
  filter_upwards [eventually_ge_atTop n] with N hN
  exact monotone_completedJumpStoppedBracket i F ω start τ z hN

/-- The terminal stopped bracket is integrable, with the same explicit tail
bound; no separate terminal-bracket integrability premise is introduced. -/
theorem integrable_completedJumpTerminalBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (completedJumpTerminalBracket i F ω start τ)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let S := completedJumpTailEnergy i F ω start τ
  have hbound (n : ℕ) : eLpNorm (completedJumpStoppedBracket i F ω start τ n) 1 P ≤
      ENNReal.ofReal S := by
    rw [eLpNorm_one_eq_lintegral_enorm]
    calc
      (∫⁻ z, ‖completedJumpStoppedBracket i F ω start τ n z‖ₑ ∂P) =
          ∫⁻ z, ENNReal.ofReal (completedJumpStoppedBracket i F ω start τ n z) ∂P := by
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ofReal_norm, Real.norm_of_nonneg
          (completedJumpStoppedBracket_nonneg i F ω start τ n z)]
      _ = ENNReal.ofReal (∫ z, completedJumpStoppedBracket i F ω start τ n z ∂P) := by
        symm
        exact ofReal_integral_eq_lintegral_ofReal
          (integrable_completedJumpStoppedBracket i F ω start hτ n)
          (ae_of_all P fun z => completedJumpStoppedBracket_nonneg i F ω start τ n z)
      _ ≤ ENNReal.ofReal S := ENNReal.ofReal_le_ofReal
        (integral_completedJumpStoppedBracket_le i F ω start hτ htail n)
  apply memLp_one_iff_integrable.mp
  refine ⟨(stronglyMeasurable_completedJumpTerminalBracket i F ω start hτ).aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (Lp.eLpNorm_le_of_ae_tendsto
    (Eventually.of_forall hbound)
    (fun n => (integrable_completedJumpStoppedBracket i F ω start hτ n).aestronglyMeasurable)
    (ae_tendsto_completedJumpStoppedBracket i F ω start hfin))
  exact ENNReal.ofReal_lt_top

theorem tendsto_integral_completedJumpStoppedBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Tendsto (fun n => ∫ z, completedJumpStoppedBracket i F ω start τ n z
      ∂dynkinQuenchedClockSkeletonLaw ω start) atTop
      (𝓝 (∫ z, completedJumpTerminalBracket i F ω start τ z
        ∂dynkinQuenchedClockSkeletonLaw ω start)) := by
  exact integral_tendsto_of_tendsto_of_monotone
    (integrable_completedJumpStoppedBracket i F ω start hτ)
    (integrable_completedJumpTerminalBracket i F ω start hτ hfin htail)
    (ae_of_all _ fun z => monotone_completedJumpStoppedBracket i F ω start τ z)
    (ae_tendsto_completedJumpStoppedBracket i F ω start hfin)

lemma summable_tail_min_const {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < min (τ z) (n : WithTop ℕ)} := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) htail
  apply measureReal_mono
  intro z hz
  change (k : WithTop ℕ) < min (τ z) (n : WithTop ℕ) at hz
  exact (lt_min_iff.mp hz).1
  all_goals finiteness

/-- Exact conditional representation through the actual stopped prefix past of
`min τ n`. -/
theorem completedJumpStoppedRawProcess_eq_condExp_terminal (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    completedJumpStoppedRawProcess i F ω start τ n =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (dynkinQuenchedClockSkeletonLaw ω start)[
        completedJumpTerminalRawProcess i F ω start τ |
          (hτ.min_const n).measurableSpace] := by
  have hmain := stoppedValue_ae_eq_condExp_of_le_unbounded
    (μ := dynkinQuenchedClockSkeletonLaw ω start)
    (f := completedJumpRawProcess i F ω start)
    (martingale_completedJumpRawProcess i F ω start) hτ (hτ.min_const n)
    (fun _ => min_le_left _ _) hfin (completedJumpConditionalBound_nonneg F ω)
    (setIntegral_norm_completedJumpIncrement_le i F ω start)
    htail (summable_tail_min_const htail n)
  have heq : completedJumpStoppedRawProcess i F ω start τ n =
      stoppedValue (completedJumpRawProcess i F ω start)
        (fun x => min (τ x) (n : WithTop ℕ)) := by
    funext z
    change completedJumpRawProcess i F ω start
      (min (n : WithTop ℕ) (τ z)).untopA z =
        completedJumpRawProcess i F ω start (min (τ z) (n : WithTop ℕ)).untopA z
    rw [min_comm]
  rw [heq]
  exact hmain

/-- Conditional-Jensen control of every truncated square by the terminal
square, using precisely the corresponding stopped history. -/
theorem ae_normSq_completedJumpStoppedRawProcess_le (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) (n : ℕ) :
    (fun z => Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)) ≤ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (dynkinQuenchedClockSkeletonLaw ω start)[
        fun z => ‖completedJumpTerminalRawProcess i F ω start τ z‖ ^ 2 |
          (hτ.min_const n).measurableSpace] := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hsq : Integrable (fun z => ‖completedJumpTerminalRawProcess i F ω start τ z‖ ^ 2) P :=
    (memLp_completedJumpTerminalRawProcess i F ω start hτ hfin htail).integrable_norm_pow
      (by norm_num)
  have hsq' : Integrable (fun z =>
      ‖completedJumpTerminalRawProcess i F ω start τ z‖ ^ (2 : ℝ)) P := by
    simpa only [Real.rpow_two] using hsq
  have hj := Integrable.norm_condExp_rpow_le
    (f := completedJumpTerminalRawProcess i F ω start τ)
    (m := (hτ.min_const n).measurableSpace) (p := (2 : ℝ)) (by norm_num) hsq'
  have hrep := completedJumpStoppedRawProcess_eq_condExp_terminal
    i F ω start hτ hfin htail n
  filter_upwards [hrep, hj] with z hz hjz
  rw [hz]
  simpa only [Complex.normSq_eq_norm_sq, Real.rpow_two] using hjz


/-- Algebraic stopped compensated square used in the `L¹` limit. -/
noncomputable def completedJumpStoppedCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) (n : ℕ) :
    ((ℕ → ℝ) × (ℕ → Choice)) → ℝ := fun z =>
  Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z) -
    completedJumpStoppedBracket i F ω start τ n z

/-- Algebraic terminal compensated square. -/
noncomputable def completedJumpTerminalCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ) :
    ((ℕ → ℝ) × (ℕ → Choice)) → ℝ := fun z =>
  Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z) -
    completedJumpTerminalBracket i F ω start τ z

theorem uniformIntegrable_completedJumpStoppedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (fun n z =>
      Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let g : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ := fun n =>
    P[fun z => ‖completedJumpTerminalRawProcess i F ω start τ z‖ ^ 2 |
      (hτ.min_const n).measurableSpace]
  have hsq : Integrable (fun z => ‖completedJumpTerminalRawProcess i F ω start τ z‖ ^ 2) P :=
    (memLp_completedJumpTerminalRawProcess i F ω start hτ hfin htail).integrable_norm_pow
      (by norm_num)
  have hg : UniformIntegrable g 1 P :=
    hsq.uniformIntegrable_condExp (fun n => (hτ.min_const n).measurableSpace_le)
  have hf : ∀ n, AEStronglyMeasurable (fun z =>
      Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)) P := by
    intro n
    have hm := memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n
    simpa only [completedJumpStoppedRawProcess, P, Complex.normSq_eq_norm_sq] using
      (hm.integrable_norm_pow (by norm_num)).aestronglyMeasurable
  apply uniformIntegrable_one_of_dominated hg hf
  intro n
  have hle := ae_normSq_completedJumpStoppedRawProcess_le i F ω start hτ hfin htail n
  have hnonneg : 0 ≤ᵐ[P] g n := condExp_nonneg (ae_of_all P fun z => sq_nonneg _)
  filter_upwards [hle, hnonneg] with z hz hn
  rw [Real.norm_of_nonneg (Complex.normSq_nonneg _), Real.norm_of_nonneg hn]
  exact hz

theorem uniformIntegrable_completedJumpStoppedBracket (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (completedJumpStoppedBracket i F ω start τ) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hi := integrable_completedJumpTerminalBracket i F ω start hτ hfin htail
  have hg : UniformIntegrable (fun _ : ℕ => completedJumpTerminalBracket i F ω start τ) 1 P :=
    uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_one_iff_integrable.mpr hi)
  apply uniformIntegrable_one_of_dominated hg
    (fun n => (integrable_completedJumpStoppedBracket i F ω start hτ n).aestronglyMeasurable)
  intro n
  filter_upwards [ae_completedJumpStoppedBracket_le_terminal i F ω start hfin] with z hz
  rw [Real.norm_of_nonneg (completedJumpStoppedBracket_nonneg i F ω start τ n z),
    Real.norm_of_nonneg (completedJumpTerminalBracket_nonneg i F ω start τ z)]
  exact hz n

theorem uniformIntegrable_completedJumpStoppedCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    UniformIntegrable (completedJumpStoppedCompensatedSquare i F ω start τ) 1
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let Sq : ℕ → ((ℕ → ℝ) × (ℕ → Choice)) → ℝ := fun n z =>
    Complex.normSq (completedJumpStoppedRawProcess i F ω start τ n z)
  let A := completedJumpStoppedBracket i F ω start τ
  have hs := uniformIntegrable_completedJumpStoppedSquare i F ω start hτ hfin htail
  have ha := uniformIntegrable_completedJumpStoppedBracket i F ω start hτ hfin htail
  change UniformIntegrable (Sq - A) 1 P
  refine ⟨fun n => (hs.1 n).sub (ha.1 n), hs.2.1.sub ha.2.1 le_rfl hs.1 ha.1, ?_⟩
  obtain ⟨Cs, hCs⟩ := hs.2.2
  obtain ⟨Ca, hCa⟩ := ha.2.2
  refine ⟨Cs + Ca, fun n => (eLpNorm_sub_le (hs.1 n) (ha.1 n) le_rfl).trans ?_⟩
  exact (add_le_add (hCs n) (hCa n)).trans_eq (ENNReal.coe_add _ _).symm

lemma integrable_completedJumpStoppedCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ) (n : ℕ) :
    Integrable (completedJumpStoppedCompensatedSquare i F ω start τ n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hs : Integrable (fun z => Complex.normSq
      (completedJumpStoppedRawProcess i F ω start τ n z))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    have hm := memLp_stoppedProcess hτ (memLp_completedJumpRawProcess i F ω start) n
    simpa only [completedJumpStoppedRawProcess, Complex.normSq_eq_norm_sq] using
      hm.integrable_norm_pow (by norm_num)
  exact hs.sub (integrable_completedJumpStoppedBracket i F ω start hτ n)

lemma integrable_completedJumpTerminalCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    Integrable (completedJumpTerminalCompensatedSquare i F ω start τ)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  have hs : Integrable (fun z => Complex.normSq
      (completedJumpTerminalRawProcess i F ω start τ z))
      (dynkinQuenchedClockSkeletonLaw ω start) := by
    simpa only [Complex.normSq_eq_norm_sq] using
      (memLp_completedJumpTerminalRawProcess i F ω start hτ hfin htail).integrable_norm_pow
        (by norm_num)
  exact hs.sub (integrable_completedJumpTerminalBracket i F ω start hτ hfin htail)


lemma ae_tendsto_completedJumpStoppedCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤) :
    ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      Tendsto (fun n => completedJumpStoppedCompensatedSquare i F ω start τ n z) atTop
        (𝓝 (completedJumpTerminalCompensatedSquare i F ω start τ z)) := by
  filter_upwards [ae_tendsto_completedJumpStoppedRawProcess i F ω start hfin,
    ae_tendsto_completedJumpStoppedBracket i F ω start hfin] with z hM hA
  exact ((Complex.continuous_normSq.tendsto _).comp hM).sub hA

/-- **Unbounded optional sampling of the completed-arrival compensated square.**
Only almost-sure finiteness and a summable stopping tail are required;
terminal square/bracket integrability is proved, not assumed. -/
theorem integral_completedJumpTerminalCompensatedSquare (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, completedJumpTerminalCompensatedSquare i F ω start τ z
      ∂dynkinQuenchedClockSkeletonLaw ω start) = 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hlim : ∀ᵐ z ∂P, Tendsto
      (fun n => completedJumpStoppedCompensatedSquare i F ω start τ n z) atTop
      (𝓝 (completedJumpTerminalCompensatedSquare i F ω start τ z)) :=
    ae_tendsto_completedJumpStoppedCompensatedSquare i F ω start hfin
  have hui := uniformIntegrable_completedJumpStoppedCompensatedSquare
    i F ω start hτ hfin htail
  have hterm := integrable_completedJumpTerminalCompensatedSquare
    i F ω start hτ hfin htail
  have hLp : Tendsto (fun n => eLpNorm
      (completedJumpStoppedCompensatedSquare i F ω start τ n -
        completedJumpTerminalCompensatedSquare i F ω start τ) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hui.1
      (memLp_one_iff_integrable.mpr hterm) hui.2.1 hlim
  have hInt := tendsto_integral_of_tendsto_eLpNorm_sub_one
    (f := completedJumpStoppedCompensatedSquare i F ω start τ)
    (g := completedJumpTerminalCompensatedSquare i F ω start τ)
    (μ := P) (integrable_completedJumpStoppedCompensatedSquare i F ω start hτ) hterm hLp
  have hzero (n : ℕ) : (∫ z, completedJumpStoppedCompensatedSquare i F ω start τ n z
      ∂P) = 0 := by
    change (∫ z, stoppedProcess (completedJumpCompensatedSquare i F ω start) τ n z ∂P) = 0
    exact integral_stopped_completedJumpCompensatedSquare i F ω start hτ n
  have hIntZero : Tendsto (fun n => ∫ z,
      completedJumpStoppedCompensatedSquare i F ω start τ n z ∂P) atTop (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hInt hIntZero

/-- **Exact unbounded stopped second-moment/bracket identity** for the completed
arrival process, retaining its history-dependent terminal bracket. -/
theorem integral_normSq_completedJumpTerminalRawProcess (i : Axis)
    (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {τ : ((ℕ → ℝ) × (ℕ → Choice)) → WithTop ℕ}
    (hτ : IsStoppingTime completedJumpFiltration τ)
    (hfin : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start, τ z ≠ ⊤)
    (htail : Summable fun k : ℕ => (dynkinQuenchedClockSkeletonLaw ω start).real
      {z | (k : WithTop ℕ) < τ z}) :
    (∫ z, Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z)
      ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ∫ z, completedJumpTerminalBracket i F ω start τ z
        ∂dynkinQuenchedClockSkeletonLaw ω start := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  have hzero := integral_completedJumpTerminalCompensatedSquare i F ω start hτ hfin htail
  have hs : Integrable (fun z => Complex.normSq
      (completedJumpTerminalRawProcess i F ω start τ z)) P := by
    simpa only [P, completedJumpTerminalRawProcess, Complex.normSq_eq_norm_sq] using
      (memLp_completedJumpTerminalRawProcess i F ω start hτ hfin htail).integrable_norm_pow
        (by norm_num)
  have hbr := integrable_completedJumpTerminalBracket i F ω start hτ hfin htail
  change (∫ z, (Complex.normSq (completedJumpTerminalRawProcess i F ω start τ z) -
    completedJumpTerminalBracket i F ω start τ z) ∂P) = 0 at hzero
  rw [integral_sub hs hbr] at hzero
  exact sub_eq_zero.mp hzero

/-- Native first-arrival stopped raw process is square integrable, with no
additional terminal-integrability premise. -/
theorem memLp_completedJumpRawProcess_firstArrivalAfter_two
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    MemLp (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ))) 2 (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact memLp_completedJumpTerminalRawProcess i F ω start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (summable_tail_firstArrivalAfter ω start s)

/-- Native first-arrival terminal bracket is integrable, derived from the
same summable count tail and energy cap. -/
theorem integrable_completedJumpBracket_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    Integrable (stoppedValue (completedJumpCumulativeBracket i F ω start)
      (firstArrivalAfter (s : ℝ))) (dynkinQuenchedClockSkeletonLaw ω start) := by
  exact integrable_completedJumpTerminalBracket i F ω start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (summable_tail_firstArrivalAfter ω start s)

/-- **First-arrival optional second-moment identity on the original quenched
clock/choice law.** -/
theorem integral_normSq_completedJumpRawProcess_firstArrivalAfter
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (∫ z, Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
      (firstArrivalAfter (s : ℝ)) z) ∂dynkinQuenchedClockSkeletonLaw ω start) =
      ∫ z, stoppedValue (completedJumpCumulativeBracket i F ω start)
        (firstArrivalAfter (s : ℝ)) z ∂dynkinQuenchedClockSkeletonLaw ω start := by
  exact integral_normSq_completedJumpTerminalRawProcess i F ω start
    (isStoppingTime_firstArrivalAfter s.coe_nonneg)
    (firstArrivalAfter_ne_top_ae ω start s)
    (summable_tail_firstArrivalAfter ω start s)


/-- The unfinished-jump self/cross term remaining after subtracting the exact
completed-arrival bracket decomposition. -/
noncomputable def unfinishedSecondMomentResidue (M R : ℂ) : ℝ :=
  Complex.normSq R + 2 * (M * conj R).re

open SquareIce.FullPlaneWalk.DeterministicTime

/-- Exact real-time second-moment residue decomposition.  The completed
bracket is at `N_s + 1`; the displayed unfinished term is not asserted to
vanish or to define a real-time predictable bracket. -/
theorem normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    (fun z => Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ))) =ᵐ[independentQuenchedLaw ω start]
      fun z => stoppedValue (completedJumpCumulativeBracket i F ω start)
          (firstArrivalAfter (s : ℝ)) z +
        completedJumpTerminalCompensatedSquare i F ω start (firstArrivalAfter (s : ℝ)) z +
        unfinishedSecondMomentResidue
          (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z)
          (realizedUnfinishedCorrection i F ω start s z) := by
  have hdecomp := stopped_continuous_process_ae_eq_completed_add_unfinished
    i F ω start s
  filter_upwards [hdecomp] with z hz
  dsimp only [unfinishedSecondMomentResidue]
  change Complex.normSq (continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ)) =
    stoppedValue (completedJumpCumulativeBracket i F ω start)
        (firstArrivalAfter (s : ℝ)) z +
      (Complex.normSq (stoppedValue (completedJumpRawProcess i F ω start)
          (firstArrivalAfter (s : ℝ)) z) -
        stoppedValue (completedJumpCumulativeBracket i F ω start)
          (firstArrivalAfter (s : ℝ)) z) +
      (Complex.normSq (realizedUnfinishedCorrection i F ω start s z) +
        2 * (stoppedValue (completedJumpRawProcess i F ω start)
            (firstArrivalAfter (s : ℝ)) z *
          conj (realizedUnfinishedCorrection i F ω start s z)).re)
  rw [← hz, Complex.normSq_add]
  ring

/-- Arbitrary complex scaling of the exact real-time residue decomposition.
This records the normalization without identifying the completed bracket with
a physical real-time occupation integral. -/
theorem normSq_scaled_realizedContinuousCorrectedProcess_firstArrivalAfter_residue
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    (s : ℝ≥0) (c : ℂ) :
    (fun z => Complex.normSq (c * continuousCorrectedProcess (realizedJumpClock z.1)
      i F ω start z.2 (s : ℝ))) =ᵐ[independentQuenchedLaw ω start]
      fun z => Complex.normSq c *
        (stoppedValue (completedJumpCumulativeBracket i F ω start)
            (firstArrivalAfter (s : ℝ)) z +
          completedJumpTerminalCompensatedSquare i F ω start
            (firstArrivalAfter (s : ℝ)) z +
          unfinishedSecondMomentResidue
            (stoppedValue (completedJumpRawProcess i F ω start)
              (firstArrivalAfter (s : ℝ)) z)
            (realizedUnfinishedCorrection i F ω start s z)) := by
  have h := normSq_realizedContinuousCorrectedProcess_firstArrivalAfter_residue
    i F ω start s
  filter_upwards [h] with z hz
  rw [Complex.normSq_mul, hz]

end

end SquareIce.FullPlaneWalk.CompletedArrival.OptionalL2
