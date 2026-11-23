/-
The whole residual exponential family after a fixed-time straddle.

The product-section renewal argument is adapted from the independently checked
`SquareIce.Probability.ExponentialRestart`; see BACKGROUND.md for public-source
provenance. The new step is an arbitrary-index-set coordinate split, which
makes the complete tail, rather than only a one-time event, independent of the
past. All results are re-elaborated with the project's Lean 4.33.1 toolchain.
-/
import SquareIce.Probability.ExponentialRestart
import SquareIce.Probability.IndependentClockSkeleton

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace SquareIce.PoissonRestart

/-- Measurably combining coordinates indexed by two disjoint sets preserves
independence. Unlike `iIndepFun.indepFun_finset`, the two sets may be infinite. -/
lemma indepFun_coordinate_combination_of_disjoint
    {Ω 𝓧 𝓨 ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓧]
    [MeasurableSpace 𝓨] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P)
    {u : ι → ℕ} {v : κ → ℕ} (huv : Disjoint (range u) (range v))
    (F : (ι → ℝ) → 𝓧) (G : (κ → ℝ) → 𝓨)
    (hF : Measurable F) (hG : Measurable G) :
    IndepFun (fun ω ↦ F (fun i ↦ T (u i) ω))
      (fun ω ↦ G (fun j ↦ T (v j) ω)) P := by
  let m : ℕ → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (T i) inferInstance
  have hm_le : ∀ i, m i ≤ (inferInstance : MeasurableSpace Ω) := by
    intro i
    exact (hTm i).comap_le
  have hmi (i : ℕ) : Measurable[m i] (T i) := by
    exact measurable_iff_comap_le.mpr le_rfl
  have hleft : Measurable[⨆ n ∈ range u, m n] (fun ω (i : ι) ↦ T (u i) ω) := by
    letI : MeasurableSpace Ω := ⨆ n ∈ range u, m n
    refine measurable_pi_lambda _ (fun i ↦ ?_)
    apply (hmi (u i)).mono _ le_rfl
    exact le_iSup_of_le (u i) (le_iSup_of_le ⟨i, rfl⟩ le_rfl)
  have hright : Measurable[⨆ n ∈ range v, m n] (fun ω (j : κ) ↦ T (v j) ω) := by
    letI : MeasurableSpace Ω := ⨆ n ∈ range v, m n
    refine measurable_pi_lambda _ (fun j ↦ ?_)
    apply (hmi (v j)).mono _ le_rfl
    exact le_iSup_of_le (v j) (le_iSup_of_le ⟨j, rfl⟩ le_rfl)
  have h := indep_iSup_of_disjoint hm_le hind.iIndep huv
  have h' := indep_of_indep_of_le h
    (hF.comp hleft).comap_le (hG.comp hright).comap_le
  apply (IndepFun_iff_Indep _ _ _).mpr
  simpa only [Function.comp_def] using h'

/-- The gaps strictly after the straddling gap. -/
def futureTail {Ω : Type*} (T : ℕ → Ω → ℝ) (k j : ℕ) (ω : Ω) : ℝ := T (k + j + 1) ω

lemma measurable_futureTail {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (k j : ℕ) : Measurable (futureTail T k j) := by
  exact hTm (k + j + 1)

/-- The complete post-straddle family: coordinate zero is the residual of the
straddling gap, and coordinate `j + 1` is original gap `k + j + 1`. -/
noncomputable def futureGap {Ω : Type*} (T : ℕ → Ω → ℝ) (s : ℝ) (k : ℕ) :
    ℕ → Ω → ℝ
  | 0, ω => overshoot T s k ω
  | j + 1, ω => futureTail T k j ω

lemma measurable_futureGap {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (s : ℝ) (k i : ℕ) :
    Measurable (futureGap T s k i) := by
  cases i with
  | zero => exact measurable_overshoot hTm s k
  | succ j => exact measurable_futureTail hTm k j

/-- The first `k + 1` gaps as one finite vector. -/
def initialGapVector {Ω : Type*} (T : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (i : Fin (k + 1)) : ℝ :=
  T i ω

/-- The genuine straddling cylinder in the first `k + 1` coordinates. -/
def initialStraddleSet (s : ℝ) (k : ℕ) : Set (Fin (k + 1) → ℝ) :=
  {v | (∑ i : Fin k, v i.castSucc) ≤ s ∧ s < ∑ i : Fin (k + 1), v i}

lemma measurable_initialGapVector {Ω : Type*} [MeasurableSpace Ω] {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (k : ℕ) : Measurable (initialGapVector T k) := by
  exact measurable_pi_lambda _ (fun i ↦ hTm i)

lemma measurableSet_initialStraddleSet (s : ℝ) (k : ℕ) :
    MeasurableSet (initialStraddleSet s k) := by
  have hp : Measurable (fun v : Fin (k + 1) → ℝ ↦ ∑ i : Fin k, v i.castSucc) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i.castSucc)
  have hf : Measurable (fun v : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), v i) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)
  exact (measurableSet_le hp measurable_const).inter
    (measurableSet_lt measurable_const hf)

lemma initialGapVector_mem_initialStraddleSet {Ω : Type*} (T : ℕ → Ω → ℝ)
    (s : ℝ) (k : ℕ) (ω : Ω) :
    initialGapVector T k ω ∈ initialStraddleSet s k ↔ ω ∈ straddleEvent T s k := by
  simp only [initialGapVector, initialStraddleSet, mem_ofPred_eq, straddleEvent]
  rw [show (∑ i : Fin k, T (Fin.castSucc i) ω) = arrival T k ω by
    simpa only [Fin.val_castSucc, arrival] using
      (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) k)]
  rw [show (∑ i : Fin (k + 1), T i ω) = arrival T (k + 1) ω by
    simpa only [arrival] using (Fin.sum_univ_eq_sum_range (fun i ↦ T i ω) (k + 1))]

/-- The combined tail and previous arrival are independent of the straddling gap. -/
lemma indepFun_futureTail_arrival_next
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (fun ω ↦ ((fun j ↦ futureTail T k j ω), arrival T k ω)) (T k) P := by
  let u : (ℕ ⊕ ↥(Finset.range k)) → ℕ :=
    Sum.elim (fun j ↦ k + j + 1) (fun i ↦ i.1)
  let F : ((ℕ ⊕ ↥(Finset.range k)) → ℝ) → (ℕ → ℝ) × ℝ := fun v ↦
    ((fun j ↦ v (Sum.inl j)), ∑ i : ↥(Finset.range k), v (Sum.inr i))
  have huv : Disjoint (range u) (range (fun _ : Unit ↦ k)) := by
    rw [Set.disjoint_left]
    rintro n ⟨i, rfl⟩ ⟨j, h⟩
    rcases j with ⟨⟩
    cases i with
    | inl j => simp only [u, Sum.elim_inl] at h; omega
    | inr i =>
      simp only [u, Sum.elim_inr] at h
      have hi : i.1 < k := Finset.mem_range.mp i.2
      omega
  have hF : Measurable F := by
    apply Measurable.prodMk
    · exact measurable_pi_lambda _ (fun j ↦ measurable_pi_apply _)
    · exact Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply _)
  have h := indepFun_coordinate_combination_of_disjoint hTm hind huv F
    (fun v : Unit → ℝ ↦ v ()) hF (measurable_pi_apply ())
  have hsum (ω : Ω) : (∑ i : ↥(Finset.range k), T i ω) = arrival T k ω := by
    simpa only [arrival] using (Finset.sum_coe_sort (Finset.range k) (fun i ↦ T i ω))
  simpa only [u, F, Sum.elim_inl, Sum.elim_inr, futureTail, hsum] using h

/-- The complete initial straddling vector is independent of the entire tail. -/
lemma indepFun_initialGapVector_futureTail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (initialGapVector T k) (fun ω j ↦ futureTail T k j ω) P := by
  have huv : Disjoint (range (fun i : Fin (k + 1) ↦ i.1))
      (range (fun j : ℕ ↦ k + j + 1)) := by
    rw [Set.disjoint_left]
    rintro n ⟨i, rfl⟩ ⟨j, h⟩
    simp only at h
    have hi := i.2
    omega
  have h := indepFun_coordinate_combination_of_disjoint hTm hind huv
    (fun v : Fin (k + 1) → ℝ ↦ v) (fun v : ℕ → ℝ ↦ v) measurable_id measurable_id
  change IndepFun (fun ω (i : Fin (k + 1)) ↦ T i ω)
    (fun ω j ↦ futureTail T k j ω) P
  simpa only [futureTail, id_eq] using h

/-- The straddling event and an arbitrary measurable event of the whole tail
factor under the original product law. -/
lemma measure_straddle_inter_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hind : iIndepFun T P)
    (s : ℝ) (k : ℕ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P (straddleEvent T s k ∩ (fun ω j ↦ futureTail T k j ω) ⁻¹' B) =
      P (straddleEvent T s k) * P ((fun ω j ↦ futureTail T k j ω) ⁻¹' B) := by
  have h := (indepFun_initialGapVector_futureTail hTm hind k).measure_inter_preimage_eq_mul
    (initialStraddleSet s k) B (measurableSet_initialStraddleSet s k) hB
  have hpre : initialGapVector T k ⁻¹' initialStraddleSet s k = straddleEvent T s k := by
    ext ω
    exact initialGapVector_mem_initialStraddleSet T s k ω
  simpa only [hpre] using h

/-- The unnormalized joint law of the entire tail and the residual overshoot
on a straddling event. This is not merely a one-dimensional marginal claim. -/
theorem measure_straddle_tail_overshoot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) {A : Set ℝ} (hA : MeasurableSet A) :
    P (straddleEvent T s k ∩ (fun ω j ↦ futureTail T k j ω) ⁻¹' B ∩
        overshoot T s k ⁻¹' A) =
      (P (straddleEvent T s k) * P ((fun ω j ↦ futureTail T k j ω) ⁻¹' B)) *
        expMeasure r A := by
  let V : Ω → (ℕ → ℝ) := fun ω j ↦ futureTail T k j ω
  have hraw := measure_straddle_pastCylinder (W := V) (S := arrival T k)
    (Y := T k) hr hs (measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j))
    (measurable_arrival hTm k) (hTm k) (hTlaw k)
    (indepFun_futureTail_arrival_next hTm hind k) B hB hA
  have hjoint : {ω | V ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T k ω + T k ω ∧
      arrival T k ω + T k ω - s ∈ A} =
      straddleEvent T s k ∩ V ⁻¹' B ∩ overshoot T s k ⁻¹' A := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, straddleEvent, overshoot,
      arrival_succ]
    tauto
  have hbase : {ω | V ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T k ω + T k ω} =
      straddleEvent T s k ∩ V ⁻¹' B := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, straddleEvent, arrival_succ]
    tauto
  change P (straddleEvent T s k ∩ V ⁻¹' B ∩ overshoot T s k ⁻¹' A) = _
  calc
    P (straddleEvent T s k ∩ V ⁻¹' B ∩ overshoot T s k ⁻¹' A) =
        P {ω | V ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T k ω + T k ω ∧
          arrival T k ω + T k ω - s ∈ A} := by rw [hjoint]
    _ = P {ω | V ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T k ω + T k ω} *
        expMeasure r A := hraw
    _ = P (straddleEvent T s k ∩ V ⁻¹' B) * expMeasure r A := by rw [hbase]
    _ = (P (straddleEvent T s k) * P (V ⁻¹' B)) * expMeasure r A := by
      rw [measure_straddle_inter_tail hTm hind s k hB]

/-- Under conditioning on a nonnull straddle, the entire shifted tail has the
same infinite-product exponential law as before conditioning. -/
theorem hasLaw_futureTail_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    HasLaw (fun ω j ↦ futureTail T k j ω)
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)) P[|straddleEvent T s k] := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let V : Ω → (ℕ → ℝ) := fun ω j ↦ futureTail T k j ω
  have hVm : Measurable V := measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j)
  have hshift : Function.Injective (fun j : ℕ ↦ k + j + 1) := by
    intro a b hab
    change k + a + 1 = k + b + 1 at hab
    omega
  have hti : iIndepFun (fun j ↦ futureTail T k j) P := by
    change iIndepFun (fun j ↦ T (k + j + 1)) P
    exact hind.precomp hshift
  have htl : ∀ j, HasLaw (futureTail T k j) (expMeasure r) P := by
    intro j
    exact hTlaw (k + j + 1)
  have hbefore : HasLaw V (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)) P :=
    hti.hasLaw_infinitePi htl hVm.aemeasurable
  have hE : P (straddleEvent T s k) ≠ 0 :=
    straddleEvent_ne_zero hr hs hTlaw hind k
  refine ⟨hVm.aemeasurable, ?_⟩
  apply Measure.ext
  intro B hB
  calc
    (P[|straddleEvent T s k]).map V B = P[|straddleEvent T s k] (V ⁻¹' B) :=
      Measure.map_apply hVm hB
    _ = (P (straddleEvent T s k))⁻¹ * P (straddleEvent T s k ∩ V ⁻¹' B) :=
      ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k) _ _
    _ = (P (straddleEvent T s k))⁻¹ *
        (P (straddleEvent T s k) * P (V ⁻¹' B)) := by
      rw [measure_straddle_inter_tail hTm hind s k hB]
    _ = P (V ⁻¹' B) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]
    _ = P.map V B := (Measure.map_apply hVm hB).symm
    _ = Measure.infinitePi (fun _ : ℕ ↦ expMeasure r) B := by rw [hbefore.map_eq]

/-- Conditioned on straddling, the residual overshoot is independent of the
entire post-straddling tail (not only of each finite subfamily separately). -/
theorem indepFun_overshoot_futureTail_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (overshoot T s k) (fun ω j ↦ futureTail T k j ω)
      P[|straddleEvent T s k] := by
  let V : Ω → (ℕ → ℝ) := fun ω j ↦ futureTail T k j ω
  have hEm : MeasurableSet (straddleEvent T s k) := measurableSet_straddleEvent hTm s k
  have hE : P (straddleEvent T s k) ≠ 0 :=
    straddleEvent_ne_zero hr hs hTlaw hind k
  have hRlaw := hasLaw_overshoot_cond_straddle hr hs hTm hTlaw hind k
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have htail : P[|straddleEvent T s k] (V ⁻¹' B) = P (V ⁻¹' B) := by
    rw [ProbabilityTheory.cond_apply hEm, measure_straddle_inter_tail hTm hind s k hB,
      ← mul_assoc, ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]
  have hR : P[|straddleEvent T s k] (overshoot T s k ⁻¹' A) = expMeasure r A :=
    hRlaw.measure_eq hA
  have hswap : straddleEvent T s k ∩
      (overshoot T s k ⁻¹' A ∩ V ⁻¹' B) =
      straddleEvent T s k ∩ V ⁻¹' B ∩ overshoot T s k ⁻¹' A := by
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    tauto
  calc
    P[|straddleEvent T s k] (overshoot T s k ⁻¹' A ∩ V ⁻¹' B) =
        (P (straddleEvent T s k))⁻¹ *
          P (straddleEvent T s k ∩ (overshoot T s k ⁻¹' A ∩ V ⁻¹' B)) :=
      ProbabilityTheory.cond_apply hEm _ _
    _ = (P (straddleEvent T s k))⁻¹ *
        P (straddleEvent T s k ∩ V ⁻¹' B ∩ overshoot T s k ⁻¹' A) := by rw [hswap]
    _ = (P (straddleEvent T s k))⁻¹ *
        ((P (straddleEvent T s k) * P (V ⁻¹' B)) * expMeasure r A) := by
      rw [measure_straddle_tail_overshoot hr hs.le hTm hTlaw hind k hB hA]
    _ = P (V ⁻¹' B) * expMeasure r A := by
      rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]
    _ = P[|straddleEvent T s k] (overshoot T s k ⁻¹' A) *
        P[|straddleEvent T s k] (V ⁻¹' B) := by rw [hR, htail, mul_comm]

/-- Prepend one random variable to a sequence. -/
def natCons {Ω β : Type*} (Y : Ω → β) (X : ℕ → Ω → β) : ℕ → Ω → β
  | 0 => Y
  | j + 1 => X j

/-- If a sequence is independent and a new variable is independent of the whole
sequence vector, then the prepended sequence is independent. -/
lemma iIndepFun_natCons_of_indepFun_pi
    {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    {Y : Ω → β} {X : ℕ → Ω → β}
    (hX : iIndepFun X P) (hind : IndepFun Y (fun ω i ↦ X i ω) P) :
    iIndepFun (natCons Y X) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let J : Finset ℕ := S.preimage Nat.succ Nat.succ_injective.injOn
  have hJmem {j : ℕ} (hj : j ∈ J) : j + 1 ∈ S := by
    have hj' : j ∈ S.preimage Nat.succ Nat.succ_injective.injOn := hj
    have hj'' := (Finset.mem_preimage (s := S) (f := Nat.succ)
      (hf := Nat.succ_injective.injOn) (x := j)).mp hj'
    simpa only [Nat.succ_eq_add_one] using hj''
  let B : Set (ℕ → β) := (J : Set ℕ).pi (fun j ↦ sets (j + 1))
  have hB : MeasurableSet B := by
    apply MeasurableSet.pi (Finset.countable_toSet J)
    intro j hj
    exact hsets (j + 1) (hJmem hj)
  have hVB : (fun ω i ↦ X i ω) ⁻¹' B = ⋂ j ∈ J, X j ⁻¹' sets (j + 1) := by
    ext ω
    simp only [B, mem_preimage, Set.mem_pi, mem_iInter, Finset.mem_coe]
  have htail : P (⋂ j ∈ J, X j ⁻¹' sets (j + 1)) =
      ∏ j ∈ J, P (X j ⁻¹' sets (j + 1)) :=
    hX.measure_inter_preimage_eq_mul J (fun j hj ↦ hsets (j + 1) (hJmem hj))
  by_cases h0 : 0 ∈ S
  · have hS : S = insert 0 (J.image Nat.succ) := by
      ext i
      cases i with
      | zero => simp [h0]
      | succ j => simp [J]
    have hinter : (⋂ i ∈ S, natCons Y X i ⁻¹' sets i) =
        Y ⁻¹' sets 0 ∩ (⋂ j ∈ J, X j ⁻¹' sets (j + 1)) := by
      ext ω
      simp only [mem_iInter, mem_inter_iff, mem_preimage]
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · simpa only [natCons] using h 0 h0
        · intro j hj
          simpa only [natCons] using h (j + 1) (hJmem hj)
      · rintro ⟨hy, hx⟩ i hi
        cases i with
        | zero => simpa only [natCons] using hy
        | succ j =>
          have hj : j ∈ J := Finset.mem_preimage.mpr hi
          simpa only [natCons] using hx j hj
    calc
      P (⋂ i ∈ S, natCons Y X i ⁻¹' sets i) =
          P (Y ⁻¹' sets 0 ∩ (⋂ j ∈ J, X j ⁻¹' sets (j + 1))) := by rw [hinter]
      _ = P (Y ⁻¹' sets 0 ∩ (fun ω i ↦ X i ω) ⁻¹' B) := by rw [hVB]
      _ = P (Y ⁻¹' sets 0) * P ((fun ω i ↦ X i ω) ⁻¹' B) :=
        hind.measure_inter_preimage_eq_mul (sets 0) B (hsets 0 h0) hB
      _ = P (Y ⁻¹' sets 0) * P (⋂ j ∈ J, X j ⁻¹' sets (j + 1)) := by rw [hVB]
      _ = P (Y ⁻¹' sets 0) * ∏ j ∈ J, P (X j ⁻¹' sets (j + 1)) := by rw [htail]
      _ = ∏ i ∈ S, P (natCons Y X i ⁻¹' sets i) := by
        rw [hS, Finset.prod_insert]
        · rw [Finset.prod_image Nat.succ_injective.injOn]
          simp only [natCons]
        · simp
  · have hS : S = J.image Nat.succ := by
      ext i
      cases i with
      | zero => simp [h0]
      | succ j => simp [J]
    have hinter : (⋂ i ∈ S, natCons Y X i ⁻¹' sets i) =
        ⋂ j ∈ J, X j ⁻¹' sets (j + 1) := by
      ext ω
      simp only [mem_iInter, mem_preimage]
      constructor
      · intro h j hj
        simpa only [natCons] using h (j + 1) (hJmem hj)
      · intro h i hi
        cases i with
        | zero => exact (h0 hi).elim
        | succ j =>
          have hj : j ∈ J := Finset.mem_preimage.mpr hi
          simpa only [natCons] using h j hj
    calc
      P (⋂ i ∈ S, natCons Y X i ⁻¹' sets i) =
          P (⋂ j ∈ J, X j ⁻¹' sets (j + 1)) := by rw [hinter]
      _ = ∏ j ∈ J, P (X j ⁻¹' sets (j + 1)) := htail
      _ = ∏ i ∈ S, P (natCons Y X i ⁻¹' sets i) := by
        rw [hS, Finset.prod_image Nat.succ_injective.injOn]
        simp only [natCons]

/-- Every tail coordinate retains its exponential law after conditioning. -/
theorem hasLaw_futureTail_coordinate_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k j : ℕ) :
    HasLaw (futureTail T k j) (expMeasure r) P[|straddleEvent T s k] := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have heval : HasLaw (fun v : ℕ → ℝ ↦ v j) (expMeasure r)
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)) := by
    refine ⟨(measurable_pi_apply j).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure r) j
  have h := heval.comp (hasLaw_futureTail_cond_straddle hr hs hTm hTlaw hind k)
  simpa only [Function.comp_def] using h

/-- The complete post-straddling tail is an independent family after
conditioning, with no finite truncation. -/
theorem iIndepFun_futureTail_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    iIndepFun (fun j ↦ futureTail T k j) P[|straddleEvent T s k] := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure P[|straddleEvent T s k] :=
    cond_isProbabilityMeasure (straddleEvent_ne_zero hr hs hTlaw hind k)
  have hcoord : ∀ j, HasLaw (futureTail T k j) (expMeasure r)
      P[|straddleEvent T s k] :=
    hasLaw_futureTail_coordinate_cond_straddle hr hs hTm hTlaw hind k
  have hm : AEMeasurable (fun ω j ↦ futureTail T k j ω) P[|straddleEvent T s k] :=
    (measurable_pi_lambda _ (fun j ↦ measurable_futureTail hTm k j)).aemeasurable
  exact (iIndepFun_iff_hasLaw_Pi_infinitePi hcoord hm).mpr
    (hasLaw_futureTail_cond_straddle hr hs hTm hTlaw hind k)

/-- **Whole post-straddle future.** Conditioned on any fixed straddling event,
the overshoot followed by all later gaps is an independent sequence. -/
theorem iIndepFun_futureGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    iIndepFun (futureGap T s k) P[|straddleEvent T s k] := by
  have hcons : futureGap T s k = natCons (overshoot T s k) (futureTail T k) := by
    funext i ω
    cases i <;> rfl
  rw [hcons]
  exact iIndepFun_natCons_of_indepFun_pi
    (iIndepFun_futureTail_cond_straddle hr hs hTm hTlaw hind k)
    (indepFun_overshoot_futureTail_cond_straddle hr hs hTm hTlaw hind k)

/-- Every member of the complete future has the original exponential law. -/
theorem hasLaw_futureGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k i : ℕ) :
    HasLaw (futureGap T s k i) (expMeasure r) P[|straddleEvent T s k] := by
  cases i with
  | zero => exact hasLaw_overshoot_cond_straddle hr hs hTm hTlaw hind k
  | succ j => exact hasLaw_futureTail_coordinate_cond_straddle hr hs hTm hTlaw hind k j

/-- The joint law of the entire residual future is exactly the untruncated
infinite product of the original exponential measures. -/
theorem hasLaw_futureGap_pi_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) :
    HasLaw (fun ω i ↦ futureGap T s k i ω)
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure r)) P[|straddleEvent T s k] := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (iIndepFun_futureGap_cond_straddle hr hs hTm hTlaw hind k).hasLaw_infinitePi
    (hasLaw_futureGap_cond_straddle hr hs hTm hTlaw hind k)
    (measurable_pi_lambda _ (fun i ↦ measurable_futureGap hTm s k i)).aemeasurable

/-- Concrete rate-two independence on the canonical restart clock space. -/
theorem iIndepFun_concrete_rateTwo_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iIndepFun (futureGap restartGap s k)
      restartGapLaw[|straddleEvent restartGap s k] :=
  iIndepFun_futureGap_cond_straddle (by norm_num) hs measurable_restartGap
    hasLaw_restartGap iIndepFun_restartGap k

/-- Concrete rate-two whole-future law on the canonical clock: conditioning on
any fixed straddle gives exactly the original gap product measure. -/
theorem hasLaw_concrete_rateTwo_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasLaw (fun ω i ↦ futureGap restartGap s k i ω) restartGapLaw
      restartGapLaw[|straddleEvent restartGap s k] := by
  change HasLaw (fun ω i ↦ futureGap restartGap s k i ω)
    (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 : ℝ)))
    restartGapLaw[|straddleEvent restartGap s k]
  exact hasLaw_futureGap_pi_cond_straddle (by norm_num) hs measurable_restartGap
    hasLaw_restartGap iIndepFun_restartGap k

/-- The two concrete clock measures are definitionally the same infinite
product; this is only a dictionary, not a second independence proof. -/
theorem restartGapLaw_eq_rateTwoGapLaw :
    restartGapLaw = SquareIce.FullPlaneWalk.rateTwoGapLaw := rfl

open SquareIce.FullPlaneWalk

/-- Whole-future independence on the campaign's actual rate-two clock law. -/
theorem iIndepFun_actual_rateTwo_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    iIndepFun (futureGap (fun i (g : RateTwoClockSpace) ↦ g i) s k)
      rateTwoGapLaw[|straddleEvent (fun i (g : RateTwoClockSpace) ↦ g i) s k] := by
  exact iIndepFun_futureGap_cond_straddle (by norm_num) hs
    (fun i ↦ measurable_pi_apply i) hasLaw_rateTwoGap iIndepFun_rateTwoGap k

/-- The whole post-straddle future on the actual rate-two clock has exactly the
original `rateTwoGapLaw`, without a new independent-clock construction. -/
theorem hasLaw_actual_rateTwo_futureGap_cond_straddle
    {s : ℝ} (hs : 0 < s) (k : ℕ) :
    HasLaw (fun g i ↦ futureGap (fun i (g : RateTwoClockSpace) ↦ g i) s k i g)
      rateTwoGapLaw
      rateTwoGapLaw[|straddleEvent (fun i (g : RateTwoClockSpace) ↦ g i) s k] := by
  change HasLaw (fun g i ↦ futureGap (fun i (g : RateTwoClockSpace) ↦ g i) s k i g)
    (Measure.infinitePi (fun _ : ℕ ↦ expMeasure (2 : ℝ)))
    rateTwoGapLaw[|straddleEvent (fun i (g : RateTwoClockSpace) ↦ g i) s k]
  exact hasLaw_futureGap_pi_cond_straddle (by norm_num) hs
    (fun i ↦ measurable_pi_apply i) hasLaw_rateTwoGap iIndepFun_rateTwoGap k

end SquareIce.PoissonRestart
