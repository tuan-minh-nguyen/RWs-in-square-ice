/-
Successive renewal decomposition: the whole post-straddle future is independent of
an arbitrary measurable statistic of the strict gap prefix.

The conditional-on-a-preimage and product-reassociation lemmas are proved from
Mathlib's measure-level characterisation of independence.  The renewal part then
specialises them to the root's `initialGapVector`/`futureTail` independence and
its prefix/overshoot theorem.  No independent-increment conclusion is assumed.
-/
import SquareIce.Probability.CanonicalIndependentIncrement
import SquareIce.Probability.AEIncrementClockBridge
import SquareIce.Probability.FiniteIncrementComposition
import SquareIce.Probability.ResidualFuture
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.PoissonRestart

/-- Conditioning independence on a nonnull event which is measurable from the
left coordinate preserves independence.  Null and nonnull right cylinders are
both handled by the same product identity. -/
theorem indepFun_cond_preimage_left
    {Ω 𝓧 𝓨 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → 𝓧} {Y : Ω → 𝓨}
    (hX : Measurable X) (hind : IndepFun X Y P) {A : Set 𝓧} (hA : MeasurableSet A)
    (hne : P (X ⁻¹' A) ≠ 0) :
    IndepFun X Y P[|X ⁻¹' A] := by
  have hEvent : MeasurableSet (X ⁻¹' A) := hX hA
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro B C hB hC
  have hjoint : P (X ⁻¹' A ∩ (X ⁻¹' B ∩ Y ⁻¹' C)) =
      P (X ⁻¹' A ∩ X ⁻¹' B) * P (Y ⁻¹' C) := by
    have h := hind.measure_inter_preimage_eq_mul (A ∩ B) C (hA.inter hB) hC
    have hleft : X ⁻¹' (A ∩ B) = X ⁻¹' A ∩ X ⁻¹' B := by ext; simp
    rw [hleft] at h
    have hset : X ⁻¹' A ∩ (X ⁻¹' B ∩ Y ⁻¹' C) =
        (X ⁻¹' A ∩ X ⁻¹' B) ∩ Y ⁻¹' C := by
      ext ω
      simp only [mem_inter_iff, mem_preimage]
      tauto
    rwa [hset]
  have hright : P[|X ⁻¹' A] (Y ⁻¹' C) = P (Y ⁻¹' C) := by
    calc
      P[|X ⁻¹' A] (Y ⁻¹' C) = (P (X ⁻¹' A))⁻¹ * P (X ⁻¹' A ∩ Y ⁻¹' C) :=
        ProbabilityTheory.cond_apply hEvent _ _
      _ = (P (X ⁻¹' A))⁻¹ * (P (X ⁻¹' A) * P (Y ⁻¹' C)) := by
        rw [hind.measure_inter_preimage_eq_mul A C hA hC]
      _ = P (Y ⁻¹' C) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hne (measure_ne_top _ _), one_mul]
  calc
    P[|X ⁻¹' A] (X ⁻¹' B ∩ Y ⁻¹' C) =
        (P (X ⁻¹' A))⁻¹ * P (X ⁻¹' A ∩ (X ⁻¹' B ∩ Y ⁻¹' C)) :=
      ProbabilityTheory.cond_apply hEvent _ _
    _ = (P (X ⁻¹' A))⁻¹ * (P (X ⁻¹' A ∩ X ⁻¹' B) * P (Y ⁻¹' C)) := by rw [hjoint]
    _ = ((P (X ⁻¹' A))⁻¹ * P (X ⁻¹' A ∩ X ⁻¹' B)) * P (Y ⁻¹' C) := by rw [mul_assoc]
    _ = P[|X ⁻¹' A] (X ⁻¹' B) * P[|X ⁻¹' A] (Y ⁻¹' C) := by
      rw [ProbabilityTheory.cond_apply hEvent, hright]

/-- Product reassociation for independence.  If `X` is independent of `Y`, and
the pair `(X,Y)` is independent of `Z`, then `X` is independent of `(Y,Z)`.
This is a joint-product statement, not pairwise independence alone. -/
theorem indepFun_prodMk_right_of_indepFun
    {Ω 𝓧 𝓨 𝓩 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
    {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hXY : IndepFun X Y P) (hjoint : IndepFun (fun ω ↦ (X ω, Y ω)) Z P) :
    IndepFun X (fun ω ↦ (Y ω, Z ω)) P := by
  have hYZ : IndepFun Y Z P := by
    simpa only [Function.comp_def, id_eq] using hjoint.comp measurable_snd measurable_id
  rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hY.prodMk hZ).aemeasurable]
  calc
    P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
        (P.map (fun ω ↦ ((X ω, Y ω), Z ω))).map MeasurableEquiv.prodAssoc := by
      rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((hX.prodMk hY).prodMk hZ)]
      rfl
    _ = (((P.map (fun ω ↦ (X ω, Y ω))).prod (P.map Z))).map
        MeasurableEquiv.prodAssoc := by
      rw [hjoint.map_prod_eq_prod_map_map
        (hX.prodMk hY).aemeasurable hZ.aemeasurable]
    _ = (((P.map X).prod (P.map Y)).prod (P.map Z)).map
        MeasurableEquiv.prodAssoc := by
      rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    _ = (P.map X).prod ((P.map Y).prod (P.map Z)) := Measure.prodAssoc_prod
    _ = (P.map X).prod (P.map (fun ω ↦ (Y ω, Z ω))) := by
      rw [hYZ.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable]

/-- The strict prefix and the residual overshoot, measurably extracted from
the initial vector through the straddling coordinate. -/
noncomputable def initialPastBlock {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ)
    (v : Fin (k + 1) → ℝ) : (↥(Finset.range k) → ℝ) × ℝ :=
  ((fun i : ↥(Finset.range k) ↦ v ⟨i.1, Nat.lt_succ_of_lt (Finset.mem_range.mp i.2)⟩),
    (∑ i : Fin (k + 1), v i) - s)

lemma measurable_initialPastBlock {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) :
    Measurable (initialPastBlock T s k) := by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ (fun i ↦ measurable_pi_apply _)
  · exact (Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)).sub measurable_const

lemma initialPastBlock_initialGapVector {Ω : Type*} (T : ℕ → Ω → ℝ)
    (s : ℝ) (k : ℕ) (ω : Ω) :
    initialPastBlock T s k (initialGapVector T k ω) =
      (gapPrefix T k ω, overshoot T s k ω) := by
  apply Prod.ext
  · funext i
    rfl
  · simp only [initialPastBlock, initialGapVector, overshoot, arrival]
    exact congrArg (fun x : ℝ ↦ x - s) (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) (k + 1))

/-- The whole residual sequence reconstructed from the overshoot and shifted tail. -/
def residualOfOvershootTail {β : Type*} (p : β × (ℕ → β)) (i : ℕ) : β :=
  match i with
  | 0 => p.1
  | j + 1 => p.2 j

lemma measurable_residualOfOvershootTail {β : Type*} [MeasurableSpace β] :
    Measurable (fun p : β × (ℕ → β) ↦ residualOfOvershootTail p) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

lemma residualOfOvershootTail_eq_futureGap {Ω : Type*} (T : ℕ → Ω → ℝ)
    (s : ℝ) (k : ℕ) (ω : Ω) :
    residualOfOvershootTail (overshoot T s k ω, fun j ↦ futureTail T k j ω) =
      (fun i ↦ futureGap T s k i ω) := by
  funext i
  cases i <;> rfl

/-- **Past/last-straddle versus whole-future decomposition.**  On a nonnull
fixed straddle, the strict prefix is independent of the pair consisting of the
residual overshoot and the entire shifted tail.  This is stronger than the two
separate prefix/overshoot and straddle/tail statements. -/
theorem indepFun_gapPrefix_overshootTail_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k)
      (fun ω ↦ (overshoot T s k ω, fun j ↦ futureTail T k j ω))
      P[|straddleEvent T s k] := by
  let E := straddleEvent T s k
  let I := initialGapVector T k
  have hpre : I ⁻¹' initialStraddleSet s k = E := by
    ext ω
    exact initialGapVector_mem_initialStraddleSet T s k ω
  have hE : P E ≠ 0 := straddleEvent_ne_zero hr hs hTlaw hind k
  have hne : P (I ⁻¹' initialStraddleSet s k) ≠ 0 := by rwa [hpre]
  have hcond := indepFun_cond_preimage_left
    (measurable_initialGapVector hTm k)
    (indepFun_initialGapVector_futureTail hTm hind k)
    (measurableSet_initialStraddleSet s k) hne
  rw [hpre] at hcond
  have hpair := hcond.comp (measurable_initialPastBlock T s k) measurable_id
  have hpair' : IndepFun (fun ω ↦ (gapPrefix T k ω, overshoot T s k ω))
      (fun ω j ↦ futureTail T k j ω) P[|E] := by
    simpa only [Function.comp_def, initialPastBlock_initialGapVector, id_eq] using hpair
  letI : IsProbabilityMeasure P[|E] := cond_isProbabilityMeasure hE
  exact indepFun_prodMk_right_of_indepFun
    (measurable_gapPrefix hTm k) (measurable_overshoot hTm s k)
    (measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j))
    (indepFun_gapPrefix_overshoot_cond_straddle hr hs hTm hTlaw hind k) hpair'

/-- Conditional independence of the strict prefix from the *whole* residual
future, indexed with zero as the overshoot. -/
theorem indepFun_gapPrefix_futureGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k) (fun ω i ↦ futureGap T s k i ω)
      P[|straddleEvent T s k] := by
  have h := (indepFun_gapPrefix_overshootTail_cond_straddle hr hs hTm hTlaw hind k).comp
    measurable_id measurable_residualOfOvershootTail
  simpa only [Function.comp_def, id_eq, residualOfOvershootTail_eq_futureGap] using h

/-- Any measurable past statistic, not just the raw prefix, is independent of
the whole residual future on the fixed straddle. -/
theorem indepFun_prefixStatistic_futureGap_cond_straddle
    {Ω 𝓧 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (F : (↥(Finset.range k) → ℝ) → 𝓧) (hF : Measurable F) :
    IndepFun (fun ω ↦ F (gapPrefix T k ω)) (fun ω i ↦ futureGap T s k i ω)
      P[|straddleEvent T s k] := by
  simpa only [Function.comp_def, id_eq] using
    (indepFun_gapPrefix_futureGap_cond_straddle hr hs hTm hTlaw hind k).comp
      hF measurable_id

/-- The exact joint conditional law: the past-prefix law visibly factors
against the same untruncated infinite exponential product on every fixed
straddle. -/
theorem hasLaw_gapPrefix_futureGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    let Q := P[|straddleEvent T s k]
    HasLaw (fun ω ↦ (gapPrefix T k ω, fun i ↦ futureGap T s k i ω))
      ((Q.map (gapPrefix T k)).prod (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r))) Q := by
  let Q := P[|straddleEvent T s k]
  have hX : HasLaw (gapPrefix T k) (Q.map (gapPrefix T k)) Q :=
    ⟨(measurable_gapPrefix hTm k).aemeasurable, rfl⟩
  exact (indepFun_gapPrefix_futureGap_cond_straddle hr hs hTm hTlaw hind k).hasLaw_prod
    hX (hasLaw_futureGap_pi_cond_straddle hr hs hTm hTlaw hind k)

end SquareIce.PoissonRestart

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- The new past/whole-future decomposition on the campaign's actual rate-two
clock. -/
theorem indepFun_actual_rateTwo_gapPrefix_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k) (fun g i ↦ futureGap canonicalGap s k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap s k] := by
  exact indepFun_gapPrefix_futureGap_cond_straddle (by norm_num) hs
    measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k

/-- The conditional independence input left abstract in the root's residual
increment module is now discharged for the actual post-straddle dictionary. -/
theorem indepFun_actual_gapPrefix_postStraddleGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k)
      (fun g i ↦ postStraddleGap canonicalGap s k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap s k] := by
  rw [postStraddleGap_eq_futureGap]
  exact indepFun_actual_rateTwo_gapPrefix_futureGap_cond_straddle hs k

/-- Exact joint law of an arbitrary past-prefix statistic and the entire
post-straddle residual on the actual rate-two clock. -/
theorem hasLaw_actual_rateTwo_prefixStatistic_futureGap_cond_straddle
    {𝓧 : Type*} [MeasurableSpace 𝓧] {s : ℝ} (hs : 0 < s) (k : ℕ)
    (F : (↥(Finset.range k) → ℝ) → 𝓧) (hF : Measurable F) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap s k]
    HasLaw (fun g ↦ (F (gapPrefix canonicalGap k g), fun i ↦ futureGap canonicalGap s k i g))
      ((Q.map (fun g ↦ F (gapPrefix canonicalGap k g))).prod rateTwoGapLaw) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap s k]
  have hX : HasLaw (fun g ↦ F (gapPrefix canonicalGap k g))
      (Q.map (fun g ↦ F (gapPrefix canonicalGap k g))) Q :=
    ⟨(hF.comp (measurable_gapPrefix measurable_canonicalGap k)).aemeasurable, rfl⟩
  have hindep : IndepFun (fun g ↦ F (gapPrefix canonicalGap k g))
      (fun g i ↦ futureGap canonicalGap s k i g) Q := by
    exact indepFun_prefixStatistic_futureGap_cond_straddle (by norm_num) hs
      measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k F hF
  exact hindep.hasLaw_prod hX (hasLaw_actual_rateTwo_futureGap_cond_straddle hs k)

/-- Conditional independence of the strict prefix from the literal final
interval increment, including the original Nat subtraction. -/
theorem indepFun_actual_gapPrefix_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    IndepFun (gapPrefix canonicalGap k)
      (fun g ↦ count canonicalGap t g - count canonicalGap s g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  apply indepFun_gapPrefix_increment_conditional_of_whole_residual hs hst k
  exact indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k

/-- Full conditional joint law of the strict prefix and the actual final
interval count.  The second factor is Poisson with the deterministic duration
parameter; no AE holding or independent-increment premise is used. -/
theorem hasLaw_actual_gapPrefix_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
    HasLaw (fun g ↦ (gapPrefix canonicalGap k g,
      count canonicalGap t g - count canonicalGap s g))
      ((Q.map (gapPrefix canonicalGap k)).prod (poissonMeasure ((2 : ℝ≥0) * (t - s)))) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
  have hUlaw : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure Q := by
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_actual_rateTwo_futureGap_cond_straddle hs k
  have hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g) Q :=
    indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k
  have hpack := conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    hs hst k hUlaw hUindep
  have hX : HasLaw (gapPrefix canonicalGap k) (Q.map (gapPrefix canonicalGap k)) Q :=
    ⟨(measurable_gapPrefix measurable_canonicalGap k).aemeasurable, rfl⟩
  exact hpack.2.hasLaw_prod hX hpack.1

end SquareIce.FixedTimePoisson.IncrementDeconditioning

namespace SquareIce.PoissonRestart

open SquareIce.FullPlaneWalk.ArrivalCount

/-- A prefix embedded into a total scalar sequence, padded by zero.  The
padding is not used as a renewal model; it only makes finite sums total. -/
def prefixExtend (k : ℕ) (v : ↥(Finset.range k) → ℝ) (i : ℕ) : ℝ :=
  if h : i < k then v ⟨i, Finset.mem_range.mpr h⟩ else 0

lemma measurable_prefixExtend (k i : ℕ) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixExtend k v i) := by
  by_cases hi : i < k <;> simp [prefixExtend, hi, measurable_pi_apply]

/-- Arrival partial sums available in the strict prefix.  Indices beyond the
prefix are capped and are not interpreted as actual arrivals. -/
noncomputable def prefixArrival (k : ℕ) (v : ↥(Finset.range k) → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (min n k), prefixExtend k v i

lemma measurable_prefixArrival (k n : ℕ) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixArrival k v n) := by
  exact Finset.measurable_sum _ (fun i _ ↦ measurable_prefixExtend k i)

lemma prefixArrival_gapPrefix {Ω : Type*} (T : ℕ → Ω → ℝ) (k n : ℕ)
    (hn : n ≤ k) (ω : Ω) :
    prefixArrival k (gapPrefix T k ω) n = SquareIce.FixedTimePoisson.arrivalTime T n ω := by
  classical
  unfold prefixArrival prefixExtend gapPrefix SquareIce.FixedTimePoisson.arrivalTime
  rw [min_eq_left hn]
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := (Finset.mem_range.mp hi).trans_le hn
  simp [hik]

/-- The count at a time before the fixed straddle, using only the strict
prefix.  Its finite indexing prevents artificial arrivals after the prefix. -/
noncomputable def prefixCount (k : ℕ) (v : ↥(Finset.range k) → ℝ) (u : ℝ≥0) : ℕ :=
  {i : Fin k | prefixArrival k v (i.1 + 1) ≤ (u : ℝ)}.ncard

lemma measurable_prefixCount (k : ℕ) (u : ℝ≥0) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixCount k v u) := by
  unfold prefixCount
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro i
  exact measurableSet_setOfPred.mp
    (measurableSet_le (measurable_prefixArrival k (i.1 + 1)) measurable_const)

/-- On a good path and its `k`-th straddle, every original count through the
left endpoint is exactly the finite-prefix count.  This includes `k = 0`. -/
theorem count_eq_prefixCount_of_mem_straddle
    {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω) (hT : GoodPath T ω)
    {u s : ℝ≥0} (hu : u ≤ s) (k : ℕ)
    (hstr : ω ∈ straddleEvent T (s : ℝ) k) :
    SquareIce.FixedTimePoisson.count T u ω = prefixCount k (gapPrefix T k ω) u := by
  classical
  let D : Set (Fin k) := {i | prefixArrival k (gapPrefix T k ω) (i.1 + 1) ≤ (u : ℝ)}
  let S : Set ℕ := {n | SquareIce.FixedTimePoisson.arrivalTime T (n + 1) ω ≤ (u : ℝ)}
  have hmono : Monotone (fun n ↦ SquareIce.FixedTimePoisson.arrivalTime T n ω) := by
    exact arrivalTime_mono T (fun i ↦ (hT.interarrival_pos i).le)
  have himage : (fun i : Fin k ↦ i.1) '' D = S := by
    ext n
    constructor
    · rintro ⟨i, hi, rfl⟩
      change prefixArrival k (gapPrefix T k ω) (i.1 + 1) ≤ (u : ℝ) at hi
      change SquareIce.FixedTimePoisson.arrivalTime T (i.1 + 1) ω ≤ (u : ℝ)
      rwa [prefixArrival_gapPrefix T k (i.1 + 1) i.2] at hi
    · intro hn
      change SquareIce.FixedTimePoisson.arrivalTime T (n + 1) ω ≤ (u : ℝ) at hn
      have hnk : n < k := by
        by_contra hnot
        have hkn : k ≤ n := Nat.le_of_not_gt hnot
        have hle : SquareIce.FixedTimePoisson.arrivalTime T (k + 1) ω ≤
            SquareIce.FixedTimePoisson.arrivalTime T (n + 1) ω := hmono (by omega)
        have hstr' : (s : ℝ) < SquareIce.FixedTimePoisson.arrivalTime T (k + 1) ω := hstr.2
        have hsu : (s : ℝ) < (u : ℝ) := hstr'.trans_le (hle.trans hn)
        exact (not_lt_of_ge (by exact_mod_cast hu)) hsu
      let i : Fin k := ⟨n, hnk⟩
      have hi : i ∈ D := by
        change prefixArrival k (gapPrefix T k ω) (i.1 + 1) ≤ (u : ℝ)
        rw [prefixArrival_gapPrefix T k (i.1 + 1) i.2]
        exact hn
      exact ⟨i, hi, rfl⟩
  change S.ncard = D.ncard
  rw [← himage, Set.ncard_image_of_injective _ Fin.val_injective]

end SquareIce.PoissonRestart

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart

/-- The whole vector of earlier consecutive increments, reconstructed from a
strict prefix. -/
noncomputable def prefixIncrementVector (k : ℕ) (v : ↥(Finset.range k) → ℝ)
    (t : ℕ → ℝ≥0) (n : ℕ) (j : Fin n) : ℕ :=
  prefixCount k v (t (j.1 + 1)) - prefixCount k v (t j.1)

lemma measurable_prefixIncrementVector (k n : ℕ) (t : ℕ → ℝ≥0) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixIncrementVector k v t n) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_prefixCount k (t (j.1 + 1))).sub (measurable_prefixCount k (t j.1))

/-- On each fixed straddle, the entire vector of all previous increments is
independent of the actual last interval increment.  The left vector is not
merely coordinated separately on `k`; the joint straddle is retained. -/
theorem indepFun_actual_incrementVector_countIncrement_cond_straddle
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ} (hs : 0 < t n) (k : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k] := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  have hstat : IndepFun
      (fun ω ↦ prefixIncrementVector k (gapPrefix canonicalGap k ω) t n)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω) Q := by
    simpa only [Function.comp_def, id_eq] using
      (indepFun_actual_gapPrefix_countIncrement_cond_straddle hs hst k).comp
        (measurable_prefixIncrementVector k n t) measurable_id
  have hgood0 : ∀ᵐ g ∂rateTwoGapLaw, GoodPath canonicalGap g :=
    SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
      (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap
  have hgood : ∀ᵐ g ∂Q, GoodPath canonicalGap g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le hgood0
  have hE : MeasurableSet (straddleEvent canonicalGap (t n : ℝ) k) :=
    measurableSet_straddleEvent measurable_canonicalGap (t n : ℝ) k
  refine hstat.congr ?_ Filter.EventuallyEq.rfl
  filter_upwards [hgood, ae_cond_mem hE] with g hg hgE
  funext j
  have hj : t j.1 ≤ t n := ht (Nat.le_of_lt j.2)
  have hjsucc : t (j.1 + 1) ≤ t n := ht j.2
  have h₁ := count_eq_prefixCount_of_mem_straddle canonicalGap g hg hj k hgE
  have h₂ := count_eq_prefixCount_of_mem_straddle canonicalGap g hg hjsucc k hgE
  change prefixCount k (gapPrefix canonicalGap k g) (t (j.1 + 1)) -
      prefixCount k (gapPrefix canonicalGap k g) (t j.1) = _
  rw [← h₁, ← h₂]

/-- Common conditional Poisson law for the literal last increment. -/
theorem hasLaw_actual_countIncrement_cond_straddle
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    HasLaw (fun g ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s)))
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k]
  have hUlaw : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure Q := by
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_actual_rateTwo_futureGap_cond_straddle hs k
  have hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g) Q :=
    indepFun_actual_gapPrefix_postStraddleGap_cond_straddle hs k
  exact (conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    hs hst k hUlaw hUindep).1

end SquareIce.FixedTimePoisson.IncrementDeconditioning

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.PoissonRestart

/-- Decondition the simultaneous straddle/past-vector decomposition.  The
common conditional law of the last increment is essential: it prevents the
conditional partition indices from remaining in the conclusion. -/
theorem indepFun_canonicalCount_incrementVector_final
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) (hs : 0 < t n) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw := by
  let E : ℕ → Set RateTwoClockSpace := fun k ↦ straddleEvent canonicalGap (t n : ℝ) k
  have hgood : ∀ᵐ g ∂rateTwoGapLaw, GoodPath canonicalGap g :=
    SquareIce.FullPlaneWalk.ClockBridge.ae_goodPath
      (P := rateTwoGapLaw) (T := canonicalGap) (r := (2 : ℝ≥0)) (by norm_num)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    measurableSet_straddleEvent measurable_canonicalGap (t n : ℝ) k
  have hdisjoint : Pairwise (Function.onFun (AEDisjoint rateTwoGapLaw) E) := by
    intro i j hij
    change AEDisjoint rateTwoGapLaw (E i) (E j)
    rw [AEDisjoint]
    apply measure_mono_null_ae (t := ∅) ?_ measure_empty
    filter_upwards [hgood] with g hg
    rintro ⟨hi, hj⟩
    have hci := count_eq_of_mem_straddleEvent hg hi
    have hcj := count_eq_of_mem_straddleEvent hg hj
    exact hij (hci.symm.trans hcj)
  have hcover : ∀ᵐ g ∂rateTwoGapLaw, g ∈ ⋃ k, E k := by
    filter_upwards [hgood] with g hg
    exact mem_iUnion_straddleEvent hg (t n)
  have hX : Measurable
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω) :=
    measurable_pi_lambda _ (fun j ↦ (measurable_canonicalCount _).sub (measurable_canonicalCount _))
  have hY : Measurable
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω) :=
    (measurable_canonicalCount _).sub (measurable_canonicalCount _)
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  exact indepFun_of_conditional_aePartition
    (ν := poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n))) (E := E)
    hX hY hE hdisjoint hcover
    (fun k _hk ↦ hasLaw_actual_countIncrement_cond_straddle hs hst k)
    (fun k _hk ↦ indepFun_actual_incrementVector_countIncrement_cond_straddle ht hs k)

/-- The exact prefix hypothesis of m1's finite-cylinder theorem, now proved.
At a zero left endpoint every preceding increment is zero; otherwise the
countable straddle decomposition applies. -/
theorem indepFun_canonicalCount_prefix_increments
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      canonicalGapMeasure := by
  change IndepFun
    (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
    (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
    rateTwoGapLaw
  by_cases hz : t n = 0
  · have hzero :
        (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω) =
          (fun _ _ ↦ 0) := by
      funext ω j
      have hj : t j.1 = 0 := by
        exact le_antisymm ((ht (Nat.le_of_lt j.2)).trans_eq hz) bot_le
      have hjs : t (j.1 + 1) = 0 := by
        exact le_antisymm ((ht j.2).trans_eq hz) bot_le
      change count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω = 0
      rw [hj, hjs, Nat.sub_self]
    rw [hzero]
    exact indepFun_const_left _ _
  · exact indepFun_canonicalCount_incrementVector_final ht n (pos_iff_ne_zero.mpr hz)

/-- **Independent increments of the literal canonical rate-two count.**  This
uses no hypothesis corresponding to the former `hseq`; it is obtained from the
whole-residual renewal factorisation and the exact finite-prefix dictionary. -/
theorem hasIndepIncrements_actual_rateTwo_canonicalCount :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) ↦ count canonicalGap t g)
      rateTwoGapLaw := by
  apply hasIndepIncrements_canonicalCount_of_indepFun_prefix
  intro t ht n
  exact indepFun_canonicalCount_prefix_increments t ht n

end SquareIce.FixedTimePoisson.IncrementDeconditioning

namespace SquareIce.FullPlaneWalk.ClockBridge

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The AE cadlag realization inherits the proved canonical independent
increments; no arrival-index-only statement is involved. -/
theorem hasIndepIncrements_actual_rateTwo_realizedCount :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) ↦ realizedCount g t)
      rateTwoGapLaw :=
  hasIndepIncrements_realizedCount_iff.mpr hasIndepIncrements_actual_rateTwo_canonicalCount

/-- Explicit quenched clock/skeleton product specialization.  This remains a
statement about the count clock, not yet a spatial-process FCLT. -/
theorem hasIndepIncrements_actual_quenchedRealizedCount
    (ω : Environment) (start : Lattice) :
    HasIndepIncrements (fun t (z : RateTwoClockSpace × (ℕ → Choice)) ↦
      realizedCount z.1 t) (independentQuenchedLaw ω start) :=
  hasIndepIncrements_quenchedRealizedCount_of_canonical ω start
    hasIndepIncrements_actual_rateTwo_canonicalCount

end SquareIce.FullPlaneWalk.ClockBridge

namespace SquareIce.FixedTimePoisson.IncrementDeconditioning

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.PoissonRestart

/-- Full conditional joint law of the entire past increment vector and the
actual last count.  The first marginal is retained as the joint vector law;
no assertion that its coordinates are conditionally independent is smuggled in. -/
theorem hasLaw_actual_incrementVector_countIncrement_cond_straddle
    {t : ℕ → ℝ≥0} (ht : Monotone t) {n : ℕ} (hs : 0 < t n) (k : ℕ) :
    let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
    HasLaw (fun ω ↦ ((fun (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω),
      count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω))
      ((Q.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)).prod
        (poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n)))) Q := by
  let Q := rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k]
  have hX : HasLaw
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (Q.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)) Q :=
    ⟨(measurable_pi_lambda _ (fun j ↦
      (measurable_canonicalCount _).sub (measurable_canonicalCount _))).aemeasurable, rfl⟩
  exact (indepFun_actual_incrementVector_countIncrement_cond_straddle ht hs k).hasLaw_prod
    hX (hasLaw_actual_countIncrement_cond_straddle hs (ht (Nat.le_succ n)) k)

/-- Unconditioned exact past-vector/final-count product law for a positive
left endpoint.  The previous coordinates remain coupled through their actual
joint pushforward law. -/
theorem hasLaw_canonicalCount_incrementVector_final
    {t : ℕ → ℝ≥0} (ht : Monotone t) (n : ℕ) (hs : 0 < t n) :
    HasLaw (fun ω ↦ ((fun (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω),
      count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω))
      ((rateTwoGapLaw.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)).prod
        (poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n)))) rateTwoGapLaw := by
  have hX : HasLaw
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (rateTwoGapLaw.map (fun ω (j : Fin n) ↦
        count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)) rateTwoGapLaw :=
    ⟨(measurable_pi_lambda _ (fun j ↦
      (measurable_canonicalCount _).sub (measurable_canonicalCount _))).aemeasurable, rfl⟩
  exact (indepFun_canonicalCount_incrementVector_final ht n hs).hasLaw_prod hX
    (hasLaw_canonical_count_sub_of_actual_residual_law hs (ht (Nat.le_succ n)))

end SquareIce.FixedTimePoisson.IncrementDeconditioning
