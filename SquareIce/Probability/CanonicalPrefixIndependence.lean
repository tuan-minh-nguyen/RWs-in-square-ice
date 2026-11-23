/-
Canonical prefix independence and ungated independent increments for the
actual exponential arrival count.

The new renewal step factors an arbitrary gap-prefix cylinder jointly with
an arbitrary whole-tail event and an overshoot event.  A two-sided π-system
argument then gives independence of the complete prefix and untruncated
residual future on each positive fixed straddle.  Explicit prefix counts
identify all earlier increments, including repeated endpoints; the countable
straddle deconditioning and a literal zero-vector argument at time zero
finish the former `hseq` premise of `FiniteIncrementComposition`.

Public provenance: mechanisms in ElboimSly/Foundations/PPP/Indep.lean,
scottnarmstrong/elboim-sly commit 3191c5f9c55c0662ee0bc92b8c79ff27f22f7d46
(Apache-2.0), were inspected.  This is an independent implementation using
`IndepSets.indep`; no declaration from that later-toolchain project is imported.
No arbitrary-Borel PPP, continuous-time martingale, `thm:main`, or `qip` is asserted.
-/
import SquareIce.Probability.CanonicalIndependentIncrement
import SquareIce.Probability.FiniteIncrementComposition

open MeasureTheory Set Filter ProbabilityTheory MeasurableSpace
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce
namespace PoissonRestart.CanonicalPrefix

/-- The first `k` coordinates of an initial vector of length `k+1`. -/
def initialPrefix {k : ℕ} (v : Fin (k + 1) → ℝ) : ↥(Finset.range k) → ℝ :=
  fun i ↦ v ⟨i.1, Nat.lt_trans (Finset.mem_range.mp i.2) (Nat.lt_succ_self k)⟩

lemma measurable_initialPrefix (k : ℕ) : Measurable (initialPrefix (k := k)) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_apply (⟨i.1,
    Nat.lt_trans (Finset.mem_range.mp i.2) (Nat.lt_succ_self k)⟩ : Fin (k + 1))

@[simp] lemma initialPrefix_initialGapVector {Ω : Type*} (T : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) : initialPrefix (initialGapVector T k ω) = gapPrefix T k ω := rfl

/-- Prefix, entire tail and current arrival are jointly independent of the straddling gap. -/
lemma indepFun_gapPrefix_futureTail_arrival_next
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P) (k : ℕ) :
    IndepFun
      (fun ω ↦ ((gapPrefix T k ω, fun j ↦ futureTail T k j ω), arrival T k ω))
      (T k) P := by
  unfold gapPrefix
  let u : ((↥(Finset.range k) ⊕ ℕ) ⊕ ↥(Finset.range k)) → ℕ
    | Sum.inl (Sum.inl i) => i.1
    | Sum.inl (Sum.inr j) => k + j + 1
    | Sum.inr i => i.1
  let F : (((↥(Finset.range k) ⊕ ℕ) ⊕ ↥(Finset.range k)) → ℝ) →
      ((↥(Finset.range k) → ℝ) × (ℕ → ℝ)) × ℝ := fun v ↦
    (((fun i ↦ v (Sum.inl (Sum.inl i))), (fun j ↦ v (Sum.inl (Sum.inr j)))),
      ∑ i : ↥(Finset.range k), v (Sum.inr i))
  have huv : Disjoint (range u) (range (fun _ : Unit ↦ k)) := by
    rw [Set.disjoint_left]
    rintro n ⟨i, rfl⟩ ⟨j, h⟩
    rcases j with ⟨⟩
    cases i with
    | inl i =>
        cases i with
        | inl i =>
            simp only [u] at h
            have hi : i.1 < k := Finset.mem_range.mp i.2
            omega
        | inr j => simp only [u] at h; omega
    | inr i =>
        simp only [u] at h
        have hi : i.1 < k := Finset.mem_range.mp i.2
        omega
  have hF : Measurable F := by
    apply Measurable.prodMk
    · apply Measurable.prodMk
      · exact measurable_pi_lambda _ (fun i ↦ measurable_pi_apply _)
      · exact measurable_pi_lambda _ (fun j ↦ measurable_pi_apply _)
    · exact Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply _)
  have h := indepFun_coordinate_combination_of_disjoint hTm hind huv F
    (fun v : Unit → ℝ ↦ v ()) hF (measurable_pi_apply ())
  have hsum (ω : Ω) : (∑ i : ↥(Finset.range k), T i ω) = arrival T k ω := by
    simpa only [arrival] using (Finset.sum_coe_sort (Finset.range k) (fun i ↦ T i ω))
  simpa only [u, F, futureTail, gapPrefix, hsum, Function.comp_def] using h

/-- An arbitrary prefix cylinder and an arbitrary event of the whole tail factor
against the fixed straddle. -/
lemma measure_straddle_prefix_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P)
    (s : ℝ) (k : ℕ) {B : Set (↥(Finset.range k) → ℝ)} (hB : MeasurableSet B)
    {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
    P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
        (fun ω j ↦ futureTail T k j ω) ⁻¹' C) =
      P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B) *
        P ((fun ω j ↦ futureTail T k j ω) ⁻¹' C) := by
  let D : Set (Fin (k + 1) → ℝ) := initialStraddleSet s k ∩ initialPrefix ⁻¹' B
  have hD : MeasurableSet D := (measurableSet_initialStraddleSet s k).inter
    ((measurable_initialPrefix k) hB)
  have hpre : initialGapVector T k ⁻¹' D =
      straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B := by
    ext ω
    simp only [D, mem_preimage, mem_inter_iff, initialPrefix_initialGapVector]
    rw [initialGapVector_mem_initialStraddleSet T s k ω]
  have h := (indepFun_initialGapVector_futureTail hTm hind k).measure_inter_preimage_eq_mul
    D C hD hC
  rw [hpre] at h
  exact h

/-- The complete unnormalized past/overshoot/tail renewal factorisation. -/
theorem measure_straddle_prefix_tail_overshoot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    {B : Set (↥(Finset.range k) → ℝ)} (hB : MeasurableSet B)
    {C : Set (ℕ → ℝ)} (hC : MeasurableSet C)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
        (fun ω j ↦ futureTail T k j ω) ⁻¹' C ∩ overshoot T s k ⁻¹' A) =
      (P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B) *
        P ((fun ω j ↦ futureTail T k j ω) ⁻¹' C)) * expMeasure r A := by
  let W : Ω → (↥(Finset.range k) → ℝ) × (ℕ → ℝ) :=
    fun ω ↦ (gapPrefix T k ω, fun j ↦ futureTail T k j ω)
  have hW : Measurable W := (measurable_gapPrefix hTm k).prodMk
    (measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j))
  have hraw := measure_straddle_pastCylinder (W := W) (S := arrival T k) (Y := T k)
    hr hs hW (measurable_arrival hTm k) (hTm k) (hTlaw k)
    (indepFun_gapPrefix_futureTail_arrival_next hTm hind k)
    (B ×ˢ C) (hB.prod hC) hA
  have hjoint : {ω | W ω ∈ B ×ˢ C ∧ arrival T k ω ≤ s ∧
      s < arrival T k ω + T k ω ∧ arrival T k ω + T k ω - s ∈ A} =
      straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
        (fun ω j ↦ futureTail T k j ω) ⁻¹' C ∩ overshoot T s k ⁻¹' A := by
    ext ω
    simp only [W, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_preimage,
      straddleEvent, overshoot, arrival_succ]
    tauto
  have hbase : {ω | W ω ∈ B ×ˢ C ∧ arrival T k ω ≤ s ∧
      s < arrival T k ω + T k ω} =
      straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
        (fun ω j ↦ futureTail T k j ω) ⁻¹' C := by
    ext ω
    simp only [W, mem_ofPred_eq, mem_prod, mem_inter_iff, mem_preimage,
      straddleEvent, arrival_succ]
    tauto
  change P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
      (fun ω j ↦ futureTail T k j ω) ⁻¹' C ∩ overshoot T s k ⁻¹' A) = _
  calc
    _ = P {ω | W ω ∈ B ×ˢ C ∧ arrival T k ω ≤ s ∧
        s < arrival T k ω + T k ω ∧ arrival T k ω + T k ω - s ∈ A} := by rw [hjoint]
    _ = P {ω | W ω ∈ B ×ˢ C ∧ arrival T k ω ≤ s ∧
        s < arrival T k ω + T k ω} * expMeasure r A := hraw
    _ = P (straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
        (fun ω j ↦ futureTail T k j ω) ⁻¹' C) * expMeasure r A := by rw [hbase]
    _ = _ := by rw [measure_straddle_prefix_tail hTm hind s k hB hC]

end PoissonRestart.CanonicalPrefix
end SquareIce

namespace SquareIce
namespace PoissonRestart.CanonicalPrefix

/-- Conditioned on a nonnull straddle, the complete gap prefix is independent
of the pair consisting of the residual overshoot and the entire later tail.
The proof uses the π-system of measurable rectangles; no finite tail truncation
or pairwise-to-joint independence inference is made. -/
theorem indepFun_gapPrefix_overshoot_futureTail_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k)
      (fun ω ↦ (overshoot T s k ω, fun j ↦ futureTail T k j ω))
      P[|straddleEvent T s k] := by
  let E := straddleEvent T s k
  let Q := gapPrefix T k
  let R := overshoot T s k
  let V : Ω → (ℕ → ℝ) := fun ω j ↦ futureTail T k j ω
  let RV : Ω → ℝ × (ℕ → ℝ) := fun ω ↦ (R ω, V ω)
  let μ := P[|E]
  have hEm : MeasurableSet E := measurableSet_straddleEvent hTm s k
  have hE : P E ≠ 0 := straddleEvent_ne_zero hr hs hTlaw hind k
  have hQm : Measurable Q := measurable_gapPrefix hTm k
  have hRm : Measurable R := measurable_overshoot hTm s k
  have hVm : Measurable V := measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j)
  have hRVm : Measurable RV := hRm.prodMk hVm
  have htail {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) : μ (V ⁻¹' C) = P (V ⁻¹' C) := by
    dsimp [μ, E, V]
    rw [ProbabilityTheory.cond_apply hEm,
      measure_straddle_inter_tail hTm hind s k hC, ← mul_assoc,
      ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]
  have hRVrect {A : Set ℝ} (hA : MeasurableSet A)
      {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
      μ (RV ⁻¹' (A ×ˢ C)) = expMeasure r A * P (V ⁻¹' C) := by
    have hi := (indepFun_overshoot_futureTail_cond_straddle
      hr hs hTm hTlaw hind k).measure_inter_preimage_eq_mul A C hA hC
    have hR : μ (R ⁻¹' A) = expMeasure r A :=
      (hasLaw_overshoot_cond_straddle hr hs hTm hTlaw hind k).measure_eq hA
    have hset : RV ⁻¹' (A ×ˢ C) = R ⁻¹' A ∩ V ⁻¹' C := by
      ext ω
      simp only [RV, R, V, mem_preimage, mem_prod, mem_inter_iff]
    rw [hset]
    change μ (R ⁻¹' A ∩ V ⁻¹' C) = _
    rw [show μ (R ⁻¹' A ∩ V ⁻¹' C) = μ (R ⁻¹' A) * μ (V ⁻¹' C) from hi,
      hR, htail hC]
  have hrect {B : Set (↥(Finset.range k) → ℝ)} (hB : MeasurableSet B)
      {A : Set ℝ} (hA : MeasurableSet A) {C : Set (ℕ → ℝ)} (hC : MeasurableSet C) :
      μ (Q ⁻¹' B ∩ RV ⁻¹' (A ×ˢ C)) =
        μ (Q ⁻¹' B) * μ (RV ⁻¹' (A ×ˢ C)) := by
    have hraw := measure_straddle_prefix_tail_overshoot
      hr hs.le hTm hTlaw hind k hB hC hA
    have hset : E ∩ (Q ⁻¹' B ∩ RV ⁻¹' (A ×ˢ C)) =
        straddleEvent T s k ∩ (gapPrefix T k) ⁻¹' B ∩
          (fun ω j ↦ futureTail T k j ω) ⁻¹' C ∩ overshoot T s k ⁻¹' A := by
      ext ω
      simp only [E, Q, R, V, RV, mem_inter_iff, mem_preimage, mem_prod]
      tauto
    calc
      μ (Q ⁻¹' B ∩ RV ⁻¹' (A ×ˢ C)) =
          (P E)⁻¹ * P (E ∩ (Q ⁻¹' B ∩ RV ⁻¹' (A ×ˢ C))) :=
        ProbabilityTheory.cond_apply hEm _ _
      _ = (P E)⁻¹ * ((P (E ∩ Q ⁻¹' B) * P (V ⁻¹' C)) * expMeasure r A) := by
        rw [hset, hraw]
      _ = ((P E)⁻¹ * P (E ∩ Q ⁻¹' B)) * (expMeasure r A * P (V ⁻¹' C)) := by
        ac_rfl
      _ = μ (Q ⁻¹' B) * μ (RV ⁻¹' (A ×ˢ C)) := by
        rw [ProbabilityTheory.cond_apply hEm, hRVrect hA hC]
  let p₁ : Set (Set Ω) := {u | ∃ B : Set (↥(Finset.range k) → ℝ),
    MeasurableSet B ∧ Q ⁻¹' B = u}
  let boxes : Set (Set (ℝ × (ℕ → ℝ))) := Set.image2 (· ×ˢ ·)
    {A : Set ℝ | MeasurableSet A} {C : Set (ℕ → ℝ) | MeasurableSet C}
  let p₂ : Set (Set Ω) := {u | ∃ D ∈ boxes, RV ⁻¹' D = u}
  have hp₁ : IsPiSystem p₁ := IsPiSystem.comap isPiSystem_measurableSet Q
  have hp₂ : IsPiSystem p₂ := IsPiSystem.comap isPiSystem_prod RV
  have hg₁ : MeasurableSpace.comap Q inferInstance = generateFrom p₁ := by
    rw [← (generateFrom_measurableSet (α := (↥(Finset.range k) → ℝ))),
      comap_generateFrom]
    rfl
  have hg₂ : MeasurableSpace.comap RV inferInstance = generateFrom p₂ := by
    rw [← generateFrom_prod, comap_generateFrom]
    rfl
  change Indep (MeasurableSpace.comap Q inferInstance)
    (MeasurableSpace.comap RV inferInstance) μ
  apply IndepSets.indep hQm.comap_le hRVm.comap_le hp₁ hp₂ hg₁ hg₂
  rintro _ _ ⟨B, hB, rfl⟩ ⟨_, ⟨A, hA, C, hC, rfl⟩, rfl⟩
  filter_upwards [] with a
  exact hrect hB hA hC

/-- Prepending a scalar to a sequence is measurable. -/
def consPair (x : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => x.1
  | j + 1 => x.2 j

lemma measurable_consPair : Measurable consPair := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

/-- **Whole residual future independence.** On every positive-time nonnull
straddle, the complete prefix before that straddle is independent of the
untruncated residual gap sequence. This is exactly the independence premise
left abstract by `ConditionalResidualIncrement`. -/
theorem indepFun_gapPrefix_futureGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (gapPrefix T k) (fun ω i ↦ futureGap T s k i ω)
      P[|straddleEvent T s k] := by
  have h := (indepFun_gapPrefix_overshoot_futureTail_cond_straddle
    hr hs hTm hTlaw hind k).comp measurable_id measurable_consPair
  have heq : consPair ∘ (fun ω ↦ (overshoot T s k ω, fun j ↦ futureTail T k j ω)) =
      (fun ω i ↦ futureGap T s k i ω) := by
    funext ω i
    cases i <;> rfl
  rw [heq] at h
  change IndepFun (gapPrefix T k) (fun ω i ↦ futureGap T s k i ω)
    P[|straddleEvent T s k] at h
  exact h

end PoissonRestart.CanonicalPrefix
end SquareIce

namespace SquareIce.FixedTimePoisson.CanonicalPrefix

open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.PoissonRestart.CanonicalPrefix
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- Extend a `k`-gap prefix by zeros, solely as a measurable framing device. -/
noncomputable def truncatedGap {k : ℕ} (v : ↥(Finset.range k) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < k then v ⟨i, Finset.mem_range.mpr hi⟩ else 0

/-- Arrival times computed solely from a `k`-gap prefix. -/
noncomputable def prefixArrivalTime {k : ℕ} (v : ↥(Finset.range k) → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, truncatedGap v i

/-- Counts before the straddling index, computed solely from the gap prefix.
The explicit `n < k` conjunct is what makes the formula valid at equal time
endpoints without inserting a fictitious arrival at the straddling gap. -/
noncomputable def prefixCount (k : ℕ) (t : ℝ≥0) (v : ↥(Finset.range k) → ℝ) : ℕ :=
  {n : ℕ | n < k ∧ prefixArrivalTime v (n + 1) ≤ (t : ℝ)}.ncard

lemma measurable_truncatedGap (k i : ℕ) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ truncatedGap v i) := by
  unfold truncatedGap
  split_ifs with hi
  · exact measurable_pi_apply (⟨i, Finset.mem_range.mpr hi⟩ : ↥(Finset.range k))
  · exact measurable_const

lemma measurable_prefixArrivalTime (k n : ℕ) :
    Measurable (fun v : ↥(Finset.range k) → ℝ ↦ prefixArrivalTime v n) := by
  unfold prefixArrivalTime
  exact Finset.measurable_sum _ (fun i _ ↦ measurable_truncatedGap k i)

lemma measurable_prefixCount (k : ℕ) (t : ℝ≥0) :
    Measurable (prefixCount k t) := by
  unfold prefixCount
  apply measurable_ncard.comp
  apply MeasurableEquiv.setOfPred.measurable.comp
  apply measurable_pi_lambda
  intro n
  apply measurableSet_setOfPred.mp
  by_cases hn : n < k
  · simpa only [hn, true_and] using
      (measurableSet_le (measurable_prefixArrivalTime k (n + 1)) measurable_const)
  · simp only [hn, false_and]
    measurability

/-- A prefix arrival with index at most `k` agrees with the original arrival. -/
lemma prefixArrivalTime_gapPrefix {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω)
    {k n : ℕ} (hn : n ≤ k) :
    prefixArrivalTime (gapPrefix T k ω) n = arrivalTime T n ω := by
  classical
  unfold prefixArrivalTime arrivalTime
  apply Finset.sum_congr rfl
  intro i hi
  have hik : i < k := (Finset.mem_range.mp hi).trans_le hn
  simp [truncatedGap, hik, gapPrefix]

/-- On a good fibre in the `k`-straddle, every count at `t ≤ s` is exactly the
explicit prefix count. The proof includes `t = s` and arrival endpoints. -/
lemma count_eq_prefixCount_of_mem_straddle {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hgood : GoodPath T ω) {s t : ℝ≥0} (hts : t ≤ s) {k : ℕ}
    (hstr : ω ∈ straddleEvent T (s : ℝ) k) :
    count T t ω = prefixCount k t (gapPrefix T k ω) := by
  classical
  have htsR : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
  have hstr' : arrivalTime T k ω ≤ (s : ℝ) ∧ (s : ℝ) < arrivalTime T (k + 1) ω := hstr
  unfold count prefixCount
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hn
    have hnk : n < k := by
      by_contra hnk
      have hkn : k + 1 ≤ n + 1 := by omega
      have hmono := arrivalTime_mono T (fun i ↦ (hgood.interarrival_pos i).le) hkn
      exact (not_lt_of_ge htsR) (hstr'.2.trans_le (hmono.trans hn))
    refine ⟨hnk, ?_⟩
    rw [prefixArrivalTime_gapPrefix T ω (Nat.succ_le_of_lt hnk)]
    exact hn
  · rintro ⟨hnk, hn⟩
    rwa [prefixArrivalTime_gapPrefix T ω (Nat.succ_le_of_lt hnk)] at hn

/-- The entire vector of earlier increments as one measurable prefix functional. -/
noncomputable def prefixIncrementVector (t : ℕ → ℝ≥0) (n k : ℕ)
    (v : ↥(Finset.range k) → ℝ) (j : Fin n) : ℕ :=
  prefixCount k (t (j.1 + 1)) v - prefixCount k (t j.1) v

lemma measurable_prefixIncrementVector (t : ℕ → ℝ≥0) (n k : ℕ) :
    Measurable (prefixIncrementVector t n k) := by
  apply measurable_pi_lambda
  intro j
  exact (measurable_prefixCount k (t (j.1 + 1))).sub (measurable_prefixCount k (t j.1))

/-- Pathwise identification of the complete earlier-increment vector on one
straddle. Monotonicity, rather than strictness, is sufficient. -/
lemma incrementVector_eq_prefixIncrementVector {Ω : Type*} (T : ℕ → Ω → ℝ)
    (ω : Ω) (hgood : GoodPath T ω) (t : ℕ → ℝ≥0) (ht : Monotone t) (n k : ℕ)
    (hstr : ω ∈ straddleEvent T (t n : ℝ) k) :
    (fun j : Fin n ↦ count T (t (j.1 + 1)) ω - count T (t j.1) ω) =
      prefixIncrementVector t n k (gapPrefix T k ω) := by
  funext j
  have hjs : j.1 + 1 ≤ n := by omega
  have hjs0 : j.1 ≤ n := by omega
  rw [count_eq_prefixCount_of_mem_straddle T ω hgood (ht hjs) hstr,
    count_eq_prefixCount_of_mem_straddle T ω hgood (ht hjs0) hstr]
  rfl

open SquareIce.FullPlaneWalk in
/-- The exact conditional independence needed for the canonical finite-prefix
criterion, now with no whole-residual independence premise. -/
theorem indepFun_canonicalIncrementVector_cond_straddle
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) (hs : 0 < t n) (k : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw[|straddleEvent canonicalGap (t n : ℝ) k] := by
  let E := straddleEvent canonicalGap (t n : ℝ) k
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  have hUindep : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (t n : ℝ) k i g)
      rateTwoGapLaw[|E] := by
    rw [postStraddleGap_eq_futureGap]
    exact indepFun_gapPrefix_futureGap_cond_straddle (by norm_num)
      (NNReal.coe_pos.mpr hs) (fun i ↦ measurable_pi_apply i)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap k
  have hbase := indepFun_gapPrefix_increment_conditional_of_whole_residual
    hs hst k hUindep
  have hcomp := hbase.comp (measurable_prefixIncrementVector t n k) measurable_id
  have hgood : ∀ᵐ g ∂rateTwoGapLaw[|E], GoodPath canonicalGap g :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le
      (ClockBridge.ae_goodPath (P := rateTwoGapLaw) (T := canonicalGap)
        (r := (2 : ℝ≥0)) (by norm_num) hasLaw_rateTwoGap iIndepFun_rateTwoGap)
  have hEm : MeasurableSet E := measurableSet_straddleEvent measurable_canonicalGap (t n : ℝ) k
  apply hcomp.congr _ Filter.EventuallyEq.rfl
  filter_upwards [hgood, ae_cond_mem hEm] with g hg hgE
  exact (incrementVector_eq_prefixIncrementVector canonicalGap g hg t ht n k hgE).symm

end SquareIce.FixedTimePoisson.CanonicalPrefix

namespace SquareIce.FixedTimePoisson.CanonicalPrefix

open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ArrivalCount
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.PoissonRestart.CanonicalPrefix
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- Deconditioning of a positive-time last increment over the countable
straddle partition. Both the common Poisson law and conditional independence
are proved from the genuine residual product law. -/
theorem indepFun_canonicalIncrementVector_of_pos
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) (hs : 0 < t n) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw := by
  let E : ℕ → Set RateTwoClockSpace := fun k ↦ straddleEvent canonicalGap (t n : ℝ) k
  have hst : t n ≤ t (n + 1) := ht (Nat.le_succ n)
  have hgood : ∀ᵐ g ∂rateTwoGapLaw, GoodPath canonicalGap g :=
    ClockBridge.ae_goodPath (P := rateTwoGapLaw) (T := canonicalGap)
      (r := (2 : ℝ≥0)) (by norm_num) hasLaw_rateTwoGap iIndepFun_rateTwoGap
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
  have hUlaw (k : ℕ) : HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (t n : ℝ) k i g)
      canonicalGapMeasure rateTwoGapLaw[|E k] := by
    rw [postStraddleGap_eq_futureGap]
    exact hasLaw_actual_rateTwo_futureGap_cond_straddle (NNReal.coe_pos.mpr hs) k
  have hUindep (k : ℕ) : IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (t n : ℝ) k i g)
      rateTwoGapLaw[|E k] := by
    rw [postStraddleGap_eq_futureGap]
    exact indepFun_gapPrefix_futureGap_cond_straddle (by norm_num)
      (NNReal.coe_pos.mpr hs) (fun i ↦ measurable_pi_apply i)
      hasLaw_rateTwoGap iIndepFun_rateTwoGap k
  refine indepFun_of_conditional_aePartition (P := rateTwoGapLaw)
    (X := fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
    (Y := fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
    (ν := poissonMeasure ((2 : ℝ≥0) * (t (n + 1) - t n))) (E := E)
    (measurable_pi_lambda _ (fun j ↦
      (measurable_canonicalCount (t (j.1 + 1))).sub (measurable_canonicalCount (t j.1))))
    ((measurable_canonicalCount (t (n + 1))).sub (measurable_canonicalCount (t n)))
    hE hdisjoint hcover ?_ ?_
  · intro k _hk
    exact (conditional_increment_law_and_gapPrefix_indep_of_whole_residual
      hs hst k (hUlaw k) (hUindep k)).1
  · intro k _hk
    exact indepFun_canonicalIncrementVector_cond_straddle t ht n hs k

/-- The full prefix/last-increment independence, including a zero left
endpoint. If `t n = 0`, every earlier endpoint is zero by monotonicity, so the
left vector is literally constant zero; no AE exception is introduced. -/
theorem indepFun_canonicalIncrementVector
    (t : ℕ → ℝ≥0) (ht : Monotone t) (n : ℕ) :
    IndepFun
      (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω)
      (fun ω ↦ count canonicalGap (t (n + 1)) ω - count canonicalGap (t n) ω)
      rateTwoGapLaw := by
  by_cases hz : t n = 0
  · have hconst :
        (fun ω (j : Fin n) ↦ count canonicalGap (t (j.1 + 1)) ω - count canonicalGap (t j.1) ω) =
          (fun (_ : RateTwoClockSpace) (_ : Fin n) ↦ 0) := by
      funext g j
      have hjs : j.1 + 1 ≤ n := by omega
      have hjs0 : j.1 ≤ n := by omega
      have ht1 : t (j.1 + 1) = 0 := le_antisymm (by simpa [hz] using ht hjs) zero_le
      have ht0 : t j.1 = 0 := le_antisymm (by simpa [hz] using ht hjs0) zero_le
      simp [ht1, ht0]
    rw [hconst]
    exact indepFun_const_left _ _
  · exact indepFun_canonicalIncrementVector_of_pos t ht n (pos_iff_ne_zero.mpr hz)

end SquareIce.FixedTimePoisson.CanonicalPrefix

namespace SquareIce.FixedTimePoisson

open SquareIce.FullPlaneWalk
open SquareIce.FixedTimePoisson.CanonicalPrefix

/-- **Ungated canonical independent increments.** The former `hseq` premise of
`hasIndepIncrements_canonicalCount_of_indepFun_prefix` is proved above from the
actual exponential product law and its whole-residual renewal factorisation. -/
theorem hasIndepIncrements_canonicalCount :
    HasIndepIncrements (fun t (g : RateTwoClockSpace) ↦ count canonicalGap t g)
      canonicalGapMeasure :=
  hasIndepIncrements_canonicalCount_of_indepFun_prefix
    (fun t ht n ↦ indepFun_canonicalIncrementVector t ht n)

end SquareIce.FixedTimePoisson
