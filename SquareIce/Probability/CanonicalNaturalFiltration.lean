/-
Natural filtration and the deterministic-time Markov property of the canonical
rate-two arrival count.

The two principal inputs are the genuine whole-prefix/whole-residual renewal
factorisation in `SuccessiveRenewalDecomposition` and its common residual
infinite-product law. On each good straddle, an exact pathwise dictionary
identifies the *entire* past count path with a finite-prefix functional and the
*entire* shifted future increment path with the count path of the residual
gaps. Countable-stratum deconditioning therefore acts on path-valued random
variables directly; no finite family or coordinatewise limiting hypothesis is
added.

This is a deterministic-time statement for the canonical clock. It is not a
spatial Markov property, an optional-stopping theorem, an arbitrary-Borel PPP
result, or a QIP/FCLT claim.
-/
import SquareIce.Probability.SuccessiveRenewalDecomposition
import SquareIce.Probability.AEIncrementClockBridge
import Mathlib.Probability.Process.Filtration

open MeasureTheory Set Filter ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.NaturalFiltration

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open InfiniteVolume
open SquareIce.FullPlaneWalk.ClockBridge
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The canonical count as one path-valued measurable function on the original
infinite-product gap space. -/
noncomputable def canonicalCountPath (g : RateTwoClockSpace) : ℝ≥0 → ℕ :=
  fun u ↦ count canonicalGap u g

/-- The complete past through `s`, with a subtype time index so no count after
`s` can occur in its generated σ-algebra. -/
noncomputable def canonicalPastPath (s : ℝ≥0) (g : RateTwoClockSpace) :
    Set.Iic s → ℕ := fun u ↦ count canonicalGap u.1 g

/-- The shifted future increment path. Nat subtraction is the literal arrival
increment and at `u = 0` this is zero by definition. -/
noncomputable def canonicalFuturePath (s : ℝ≥0) (g : RateTwoClockSpace) :
    ℝ≥0 → ℕ := fun u ↦ count canonicalGap (s + u) g - count canonicalGap s g

/-- The past path computed from only the strict gap prefix. -/
noncomputable def prefixPastPath (s : ℝ≥0) (k : ℕ)
    (v : ↥(Finset.range k) → ℝ) : Set.Iic s → ℕ :=
  fun u ↦ prefixCount k v u.1

/-- The whole residual gap sequence after the selected straddle. -/
noncomputable def residualGapPath (s : ℝ≥0) (k : ℕ) (g : RateTwoClockSpace) :
    ℕ → ℝ := fun i ↦ futureGap canonicalGap (s : ℝ) k i g

/-- The count path of the whole residual sequence. -/
noncomputable def residualCountPath (s : ℝ≥0) (k : ℕ) (g : RateTwoClockSpace) :
    ℝ≥0 → ℕ := canonicalCountPath (residualGapPath s k g)

/-- The law of the original canonical path, used as the common law of every
positive-time shifted future. -/
noncomputable def canonicalCountPathLaw : Measure (ℝ≥0 → ℕ) :=
  canonicalGapMeasure.map canonicalCountPath

lemma measurable_canonicalCountPath : Measurable canonicalCountPath := by
  exact measurable_pi_lambda _ (fun u ↦ measurable_canonicalCount u)

lemma measurable_canonicalPastPath (s : ℝ≥0) : Measurable (canonicalPastPath s) := by
  exact measurable_pi_lambda _ (fun u ↦ measurable_canonicalCount u.1)

lemma measurable_canonicalFuturePath (s : ℝ≥0) :
    Measurable (canonicalFuturePath s) := by
  exact measurable_pi_lambda _ (fun u ↦
    (measurable_canonicalCount (s + u)).sub (measurable_canonicalCount s))

lemma measurable_prefixPastPath (s : ℝ≥0) (k : ℕ) :
    Measurable (prefixPastPath s k) := by
  exact measurable_pi_lambda _ (fun u ↦ measurable_prefixCount k u.1)

lemma measurable_residualGapPath (s : ℝ≥0) (k : ℕ) :
    Measurable (residualGapPath s k) := by
  exact measurable_pi_lambda _ (fun i ↦ measurable_futureGap
    measurable_canonicalGap (s : ℝ) k i)

lemma measurable_residualCountPath (s : ℝ≥0) (k : ℕ) :
    Measurable (residualCountPath s k) := by
  exact measurable_canonicalCountPath.comp (measurable_residualGapPath s k)

/-- The original path has its eponymous pushforward law both on
`canonicalGapMeasure` and on the definitionally equal `rateTwoGapLaw`. -/
theorem hasLaw_canonicalCountPath :
    HasLaw canonicalCountPath canonicalCountPathLaw canonicalGapMeasure :=
  ⟨measurable_canonicalCountPath.aemeasurable, rfl⟩

theorem hasLaw_canonicalCountPath_rateTwo :
    HasLaw canonicalCountPath canonicalCountPathLaw rateTwoGapLaw :=
  hasLaw_canonicalCountPath

/-- Equal gap coordinates give equal arrival partial sums, even when the two
clocks live on different sample spaces. -/
lemma arrivalTime_eq_of_gap_eq {Ω Λ : Type*} {T : ℕ → Ω → ℝ} {U : ℕ → Λ → ℝ}
    (ω : Ω) (v : Λ) (h : ∀ i, T i ω = U i v) (n : ℕ) :
    SquareIce.FixedTimePoisson.arrivalTime T n ω =
      SquareIce.FixedTimePoisson.arrivalTime U n v := by
  unfold SquareIce.FixedTimePoisson.arrivalTime
  exact Finset.sum_congr rfl (fun i _ ↦ h i)

/-- The `Set.ncard` count transports exactly across equal gap coordinates. -/
lemma count_eq_count_of_gap_eq {Ω Λ : Type*} {T : ℕ → Ω → ℝ} {U : ℕ → Λ → ℝ}
    (ω : Ω) (v : Λ) (h : ∀ i, T i ω = U i v) (u : ℝ≥0) :
    count T u ω = count U u v := by
  unfold count
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [arrivalTime_eq_of_gap_eq ω v h (n + 1)]

/-- Exact past dictionary on one good straddle, simultaneously at every time
up to the left endpoint (including equality). -/
theorem canonicalPastPath_eq_prefixPastPath_of_mem_straddle
    (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) (s : ℝ≥0) (k : ℕ)
    (hstr : g ∈ straddleEvent canonicalGap (s : ℝ) k) :
    canonicalPastPath s g = prefixPastPath s k (gapPrefix canonicalGap k g) := by
  funext u
  exact count_eq_prefixCount_of_mem_straddle canonicalGap g
    (goodPathOfGoodRateTwoGaps g hg) u.2 k hstr

/-- Exact future dictionary on one good straddle, simultaneously along the
whole unbounded shifted path. -/
theorem canonicalFuturePath_eq_residualCountPath_of_mem_straddle
    (g : RateTwoClockSpace) (hg : GoodRateTwoGaps g) (s : ℝ≥0) (k : ℕ)
    (hstr : g ∈ straddleEvent canonicalGap (s : ℝ) k) :
    canonicalFuturePath s g = residualCountPath s k g := by
  funext u
  change count canonicalGap (s + u) g - count canonicalGap s g =
    count canonicalGap u (residualGapPath s k g)
  have hgap : ∀ i, postStraddleGap canonicalGap (s : ℝ) k i g =
      canonicalGap i (residualGapPath s k g) := by
    intro i
    change postStraddleGap canonicalGap (s : ℝ) k i g =
      futureGap canonicalGap (s : ℝ) k i g
    exact postStraddleGap_eq_futureGap canonicalGap (s : ℝ) k ▸ rfl
  calc
    _ = count (postStraddleGap canonicalGap (s : ℝ) k) (s + u - s) g :=
      canonical_count_sub_eq_postStraddleGap g hg s (s + u)
        (le_add_of_nonneg_right (zero_le : 0 ≤ u)) k hstr
    _ = count (postStraddleGap canonicalGap (s : ℝ) k) u g := by
      rw [add_tsub_cancel_left]
    _ = count canonicalGap u (residualGapPath s k g) :=
      count_eq_count_of_gap_eq g (residualGapPath s k g) hgap u

lemma measurableSet_canonicalStraddle (s : ℝ≥0) (k : ℕ) :
    MeasurableSet (straddleEvent canonicalGap (s : ℝ) k) :=
  measurableSet_straddleEvent measurable_canonicalGap (s : ℝ) k

/-- The canonical clock straddles are AE pairwise disjoint. -/
theorem pairwise_aeDisjoint_canonicalStraddle (s : ℝ≥0) :
    Pairwise (Function.onFun (AEDisjoint rateTwoGapLaw)
      (fun k ↦ straddleEvent canonicalGap (s : ℝ) k)) := by
  intro i j hij
  change AEDisjoint rateTwoGapLaw
    (straddleEvent canonicalGap (s : ℝ) i) (straddleEvent canonicalGap (s : ℝ) j)
  rw [AEDisjoint]
  apply measure_mono_null_ae (t := ∅) ?_ measure_empty
  filter_upwards [ae_goodRateTwoGaps] with g hg
  rintro ⟨hi, hj⟩
  have hp := goodPathOfGoodRateTwoGaps g hg
  have hci := count_eq_of_mem_straddleEvent hp hi
  have hcj := count_eq_of_mem_straddleEvent hp hj
  exact hij (hci.symm.trans hcj)

/-- Good canonical paths are covered by the full countable straddle family. -/
theorem ae_mem_iUnion_canonicalStraddle (s : ℝ≥0) :
    ∀ᵐ g ∂rateTwoGapLaw, g ∈ ⋃ k, straddleEvent canonicalGap (s : ℝ) k := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  exact mem_iUnion_straddleEvent (goodPathOfGoodRateTwoGaps g hg) s

lemma ae_goodPath_cond_canonicalStraddle (s : ℝ≥0) (k : ℕ) :
    ∀ᵐ g ∂rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k],
      GoodRateTwoGaps g := by
  exact ProbabilityTheory.cond_absolutelyContinuous.ae_le ae_goodRateTwoGaps

lemma ae_mem_canonicalStraddle (s : ℝ≥0) (k : ℕ) :
    ∀ᵐ g ∂rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k],
      g ∈ straddleEvent canonicalGap (s : ℝ) k :=
  ae_cond_mem (measurableSet_canonicalStraddle s k)

/-- Conditional on any positive-time straddle, the complete future path has the
original canonical path law. -/
theorem hasLaw_canonicalFuturePath_cond_straddle {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    HasLaw (canonicalFuturePath s) canonicalCountPathLaw
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  have hbase : HasLaw (residualCountPath s k) canonicalCountPathLaw
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
    have hU := hasLaw_actual_rateTwo_futureGap_cond_straddle (NNReal.coe_pos.mpr hs) k
    change HasLaw (residualGapPath s k) canonicalGapMeasure
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] at hU
    exact hasLaw_canonicalCountPath.fun_comp hU
  apply hbase.congr
  filter_upwards [ae_goodPath_cond_canonicalStraddle s k,
    ae_mem_canonicalStraddle s k] with g hg hstr
  exact canonicalFuturePath_eq_residualCountPath_of_mem_straddle g hg s k hstr

/-- The common conditional path law deconditions to path-valued stationarity of
the shifted increments. -/
theorem hasLaw_canonicalFuturePath_of_pos {s : ℝ≥0} (hs : 0 < s) :
    HasLaw (canonicalFuturePath s) canonicalCountPathLaw rateTwoGapLaw := by
  exact hasLaw_of_conditional_aePartition
    (measurable_canonicalFuturePath s).aemeasurable
    (measurableSet_canonicalStraddle s) (pairwise_aeDisjoint_canonicalStraddle s)
    (ae_mem_iUnion_canonicalStraddle s)
    (fun k _ ↦ hasLaw_canonicalFuturePath_cond_straddle hs k)

/-- Conditional whole-path independence: no finite-dimensional sub-family is
left in either side. -/
theorem indepFun_canonicalPastPath_canonicalFuturePath_cond_straddle
    {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    IndepFun (canonicalPastPath s) (canonicalFuturePath s)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  have hraw := indepFun_actual_rateTwo_gapPrefix_futureGap_cond_straddle
    (NNReal.coe_pos.mpr hs) k
  change IndepFun (gapPrefix canonicalGap k) (residualGapPath s k)
    rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] at hraw
  have hcomp := hraw.comp (measurable_prefixPastPath s k)
    measurable_canonicalCountPath
  have hc : IndepFun
      (fun g ↦ prefixPastPath s k (gapPrefix canonicalGap k g))
      (residualCountPath s k)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := hcomp
  apply hc.congr
  · filter_upwards [ae_goodPath_cond_canonicalStraddle s k,
      ae_mem_canonicalStraddle s k] with g hg hstr
    exact (canonicalPastPath_eq_prefixPastPath_of_mem_straddle g hg s k hstr).symm
  · filter_upwards [ae_goodPath_cond_canonicalStraddle s k,
      ae_mem_canonicalStraddle s k] with g hg hstr
    exact (canonicalFuturePath_eq_residualCountPath_of_mem_straddle g hg s k hstr).symm

/-- Positive-time whole-past/whole-future independence, deconditioned directly
in path space. -/
theorem indepFun_canonicalPastPath_canonicalFuturePath_of_pos {s : ℝ≥0}
    (hs : 0 < s) :
    IndepFun (canonicalPastPath s) (canonicalFuturePath s) rateTwoGapLaw := by
  exact indepFun_of_conditional_aePartition
    (measurable_canonicalPastPath s) (measurable_canonicalFuturePath s)
    (measurableSet_canonicalStraddle s) (pairwise_aeDisjoint_canonicalStraddle s)
    (ae_mem_iUnion_canonicalStraddle s)
    (fun k _ ↦ hasLaw_canonicalFuturePath_cond_straddle hs k)
    (fun k _ ↦ indepFun_canonicalPastPath_canonicalFuturePath_cond_straddle hs k)

/-- At time zero the past is almost surely the literal zero path. -/
theorem ae_canonicalPastPath_zero :
    canonicalPastPath 0 =ᵐ[rateTwoGapLaw]
      (fun (_ : RateTwoClockSpace) (_ : Set.Iic (0 : ℝ≥0)) ↦ 0) := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  funext u
  have hu : (u.1 : ℝ≥0) = 0 := le_antisymm u.2 zero_le
  change count canonicalGap u.1 g = 0
  rw [hu]
  exact ArrivalCount.arrivalNCardNN_zero canonicalGap g
    (goodPathOfGoodRateTwoGaps g hg)

/-- At time zero the shifted future is almost surely the original path. -/
theorem ae_canonicalFuturePath_zero :
    canonicalFuturePath 0 =ᵐ[rateTwoGapLaw] canonicalCountPath := by
  filter_upwards [ae_goodRateTwoGaps] with g hg
  funext u
  simp only [canonicalFuturePath, zero_add, canonicalCountPath]
  have hzero : count canonicalGap 0 g = 0 :=
    ArrivalCount.arrivalNCardNN_zero canonicalGap g (goodPathOfGoodRateTwoGaps g hg)
  rw [hzero, Nat.sub_zero]

/-- Every shifted future increment path, including at time zero, has the
original canonical path law. -/
theorem hasLaw_canonicalFuturePath (s : ℝ≥0) :
    HasLaw (canonicalFuturePath s) canonicalCountPathLaw rateTwoGapLaw := by
  by_cases hs : s = 0
  · subst s
    exact hasLaw_canonicalCountPath_rateTwo.congr ae_canonicalFuturePath_zero
  · exact hasLaw_canonicalFuturePath_of_pos (pos_iff_ne_zero.mpr hs)

/-- **Deterministic-time Markov property for the canonical clock.** The entire
past count path is independent of the entire shifted future increment path.
This includes every measurable path cylinder, not merely finite endpoint tuples. -/
theorem indepFun_canonicalPastPath_canonicalFuturePath (s : ℝ≥0) :
    IndepFun (canonicalPastPath s) (canonicalFuturePath s) rateTwoGapLaw := by
  by_cases hs : s = 0
  · subst s
    apply (indepFun_const_left
      (fun (_ : Set.Iic (0 : ℝ≥0)) ↦ (0 : ℕ)) (canonicalFuturePath 0)).congr
    · exact ae_canonicalPastPath_zero.symm
    · exact Filter.EventuallyEq.rfl
  · exact indepFun_canonicalPastPath_canonicalFuturePath_of_pos (pos_iff_ne_zero.mpr hs)

/-- The pushforward law of the complete past path. It is intentionally not
replaced by a product law: its coordinates remain genuinely coupled. -/
noncomputable def canonicalPastPathLaw (s : ℝ≥0) : Measure (Set.Iic s → ℕ) :=
  rateTwoGapLaw.map (canonicalPastPath s)

theorem hasLaw_canonicalPastPath (s : ℝ≥0) :
    HasLaw (canonicalPastPath s) (canonicalPastPathLaw s) rateTwoGapLaw :=
  ⟨(measurable_canonicalPastPath s).aemeasurable, rfl⟩

/-- Exact joint path law: the future factor is the original canonical path law,
while the arbitrary coupled past law is retained explicitly. -/
theorem hasLaw_canonicalPastPath_prod_canonicalFuturePath (s : ℝ≥0) :
    HasLaw (fun g ↦ (canonicalPastPath s g, canonicalFuturePath s g))
      ((canonicalPastPathLaw s).prod canonicalCountPathLaw) rateTwoGapLaw :=
  (indepFun_canonicalPastPath_canonicalFuturePath s).hasLaw_prod
    (hasLaw_canonicalPastPath s) (hasLaw_canonicalFuturePath s)

/-- The σ-algebra generated by all counts through `s`, represented as the comap
of the complete past path rather than by an arbitrary finite sub-family. -/
noncomputable def canonicalPastSigma (s : ℝ≥0) : MeasurableSpace RateTwoClockSpace :=
  MeasurableSpace.comap (canonicalPastPath s) inferInstance

lemma measurable_canonicalPastPath_own (s : ℝ≥0) :
    Measurable[canonicalPastSigma s] (canonicalPastPath s) :=
  measurable_iff_comap_le.mpr le_rfl

lemma canonicalPastSigma_le (s : ℝ≥0) :
    canonicalPastSigma s ≤ (inferInstance : MeasurableSpace RateTwoClockSpace) :=
  (measurable_canonicalPastPath s).comap_le

/-- Restriction of past paths supplies the filtration monotonicity proof. -/
lemma canonicalPastSigma_mono : Monotone canonicalPastSigma := by
  intro s t hst
  let R : (Set.Iic t → ℕ) → (Set.Iic s → ℕ) :=
    fun x u ↦ x ⟨u.1, u.2.trans hst⟩
  have hR : Measurable R := by
    exact measurable_pi_lambda _ (fun u ↦
      measurable_pi_apply (⟨u.1, u.2.trans hst⟩ : Set.Iic t))
  have heq : canonicalPastPath s = R ∘ canonicalPastPath t := by rfl
  have hm : Measurable[canonicalPastSigma t] (canonicalPastPath s) := by
    rw [heq]
    exact hR.comp (measurable_canonicalPastPath_own t)
  exact hm.comap_le

/-- The explicit natural filtration of the canonical arrival count. -/
noncomputable def canonicalNaturalFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace RateTwoClockSpace) where
  seq := canonicalPastSigma
  mono' := canonicalPastSigma_mono
  le' := canonicalPastSigma_le

@[simp] theorem canonicalNaturalFiltration_apply (s : ℝ≥0) :
    canonicalNaturalFiltration s = canonicalPastSigma s := rfl

/-- σ-algebra form of the deterministic-time Markov property for the explicit
natural filtration. -/
theorem indep_canonicalNaturalFiltration_canonicalFuturePath (s : ℝ≥0) :
    Indep (canonicalNaturalFiltration s)
      (MeasurableSpace.comap (canonicalFuturePath s) inferInstance) rateTwoGapLaw :=
  (IndepFun_iff_Indep (canonicalPastPath s) (canonicalFuturePath s)
    rateTwoGapLaw).mp (indepFun_canonicalPastPath_canonicalFuturePath s)

/-- Independence pulls back through a measure-preserving change of sample
space. The two path-valued maps are required measurable on the target space. -/
lemma indepFun_comp_measurePreserving_clock
    {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} {ν : Measure Ω'}
    {φ : Ω' → Ω} {X : Ω → α} {Y : Ω → β}
    (h : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y)
    (hφ : MeasurePreserving φ ν μ) :
    IndepFun (X ∘ φ) (Y ∘ φ) ν := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro A B hA hB
  have hAm : NullMeasurableSet (X ⁻¹' A) μ := (hX hA).nullMeasurableSet
  have hBm : NullMeasurableSet (Y ⁻¹' B) μ := (hY hB).nullMeasurableSet
  change ν (φ ⁻¹' (X ⁻¹' A ∩ Y ⁻¹' B)) = ν (φ ⁻¹' (X ⁻¹' A)) * ν (φ ⁻¹' (Y ⁻¹' B))
  rw [hφ.measure_preimage (hAm.inter hBm), h A B hA hB,
    hφ.measure_preimage hAm, hφ.measure_preimage hBm]

/-- The complete past of the AE cadlag count realization. -/
noncomputable def realizedPastPath (s : ℝ≥0) (g : RateTwoClockSpace) :
    Set.Iic s → ℕ := fun u ↦ realizedCount g u.1

/-- The complete shifted future increments of the AE cadlag realization. -/
noncomputable def realizedFuturePath (s : ℝ≥0) (g : RateTwoClockSpace) :
    ℝ≥0 → ℕ := fun u ↦ realizedCount g (s + u) - realizedCount g s

theorem ae_canonicalPastPath_eq_realizedPastPath (s : ℝ≥0) :
    canonicalPastPath s =ᵐ[rateTwoGapLaw] realizedPastPath s := by
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  funext u
  exact hg u.1

theorem ae_canonicalFuturePath_eq_realizedFuturePath (s : ℝ≥0) :
    canonicalFuturePath s =ᵐ[rateTwoGapLaw] realizedFuturePath s := by
  filter_upwards [ae_canonicalCount_eq_realizedCount] with g hg
  funext u
  exact congrArg₂ (· - ·) (hg (s + u)) (hg s)

/-- Path-law transport to the actual AE cadlag realization. -/
theorem hasLaw_realizedFuturePath (s : ℝ≥0) :
    HasLaw (realizedFuturePath s) canonicalCountPathLaw rateTwoGapLaw :=
  (hasLaw_canonicalFuturePath s).congr (ae_canonicalFuturePath_eq_realizedFuturePath s).symm

/-- Whole-past/whole-future independence for the actual AE cadlag realization. -/
theorem indepFun_realizedPastPath_realizedFuturePath (s : ℝ≥0) :
    IndepFun (realizedPastPath s) (realizedFuturePath s) rateTwoGapLaw :=
  (indepFun_canonicalPastPath_canonicalFuturePath s).congr
    (ae_canonicalPastPath_eq_realizedPastPath s)
    (ae_canonicalFuturePath_eq_realizedFuturePath s)

/-- The realized past lifted to the independent quenched clock/skeleton product. -/
noncomputable def quenchedRealizedPastPath (s : ℝ≥0)
    (z : RateTwoClockSpace × (ℕ → Choice)) : Set.Iic s → ℕ :=
  realizedPastPath s z.1

/-- The realized future lifted to the independent quenched product. -/
noncomputable def quenchedRealizedFuturePath (s : ℝ≥0)
    (z : RateTwoClockSpace × (ℕ → Choice)) : ℝ≥0 → ℕ :=
  realizedFuturePath s z.1

lemma ae_quenchedRealizedPastPath (s : ℝ≥0) (ω : Environment) (start : Lattice) :
    (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ canonicalPastPath s z.1) =ᵐ[
      independentQuenchedLaw ω start] quenchedRealizedPastPath s := by
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  funext u
  exact canonicalCount_eq_realizedCount_of_good z.1 hz u.1

lemma ae_quenchedRealizedFuturePath (s : ℝ≥0) (ω : Environment) (start : Lattice) :
    (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ canonicalFuturePath s z.1) =ᵐ[
      independentQuenchedLaw ω start] quenchedRealizedFuturePath s := by
  have hgood : ∀ᵐ z ∂independentQuenchedLaw ω start, GoodRateTwoGaps z.1 :=
    Measure.quasiMeasurePreserving_fst.ae ae_goodRateTwoGaps
  filter_upwards [hgood] with z hz
  funext u
  exact congrArg₂ (· - ·)
    (canonicalCount_eq_realizedCount_of_good z.1 hz (s + u))
    (canonicalCount_eq_realizedCount_of_good z.1 hz s)

/-- Quenched path-valued stationarity, with the environment and starting point
held fixed exactly as in `independentQuenchedLaw`. -/
theorem hasLaw_quenchedRealizedFuturePath (ω : Environment) (start : Lattice)
    (s : ℝ≥0) :
    HasLaw (quenchedRealizedFuturePath s) canonicalCountPathLaw
      (independentQuenchedLaw ω start) := by
  have hbase : HasLaw
      (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ canonicalFuturePath s z.1)
      canonicalCountPathLaw (independentQuenchedLaw ω start) :=
    (hasLaw_canonicalFuturePath s).fun_comp (hasLaw_independentQuenched_clock ω start)
  exact hbase.congr (ae_quenchedRealizedFuturePath s ω start).symm

/-- The actual quenched realized clock has the same deterministic-time
whole-past/whole-future independence. This says nothing yet about independence
of, or a Markov property for, the skeleton or spatial continuous path. -/
theorem indepFun_quenchedRealizedPastPath_quenchedRealizedFuturePath
    (ω : Environment) (start : Lattice) (s : ℝ≥0) :
    IndepFun (quenchedRealizedPastPath s) (quenchedRealizedFuturePath s)
      (independentQuenchedLaw ω start) := by
  have hc : IndepFun
      (fun z : RateTwoClockSpace × (ℕ → Choice) ↦ canonicalPastPath s z.1)
      (fun z ↦ canonicalFuturePath s z.1) (independentQuenchedLaw ω start) := by
    have h := indepFun_comp_measurePreserving_clock
      (indepFun_canonicalPastPath_canonicalFuturePath s)
      (measurable_canonicalPastPath s) (measurable_canonicalFuturePath s)
      (measurePreserving_fst : MeasurePreserving Prod.fst
        (independentQuenchedLaw ω start) rateTwoGapLaw)
    simpa only [Function.comp_def, independentQuenchedLaw] using h
  exact hc.congr (ae_quenchedRealizedPastPath s ω start)
    (ae_quenchedRealizedFuturePath s ω start)

end SquareIce.FixedTimePoisson.NaturalFiltration
