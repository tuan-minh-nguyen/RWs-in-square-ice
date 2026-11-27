/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.ConditionalResidualIncrement
import Mathlib.Probability.Independence.Process.Basic

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace SquareIce.FixedTimePoisson.WholeResidualStrongMarkov

open SquareIce.FixedTimePoisson
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.PostStraddleCount
open SquareIce.PoissonRestart
open SquareIce.FixedTimePoisson.IncrementDeconditioning

/-- The straddling gap is independent of the strict prefix, any finite
later-gap tuple, and the current arrival, taken jointly. -/
theorem indepFun_prefix_tailFinset_arrival_next
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} (hTm : ∀ i, Measurable (T i))
    (hind : iIndepFun T P) (k : ℕ) (I : Finset ℕ) :
    IndepFun (fun ω ↦ ((gapPrefix T k ω, fun i : ↥I ↦ T (k + i.1 + 1) ω),
      arrival T k ω)) (T k) P := by
  let f : ℕ → ℕ := fun i ↦ k + i + 1
  let J : Finset ℕ := I.image f
  let H : Finset ℕ := Finset.range k ∪ J
  have hdis : Disjoint ({k} : Finset ℕ) H := by
    rw [Finset.disjoint_left]
    intro a haL haR
    rw [Finset.mem_singleton] at haL
    subst a
    have hk : k ∉ H := by
      simp only [H, Finset.mem_union, Finset.mem_range, J, Finset.mem_image]
      push_neg
      refine ⟨Nat.le_refl k, ?_⟩
      intro i hi heq
      dsimp [f] at heq
      omega
    exact hk haR
  have hbase := hind.indepFun_finset ({k} : Finset ℕ) H hdis hTm
  have hleft : Measurable (fun v : (↥H → ℝ) ↦
      ((fun i : ↥(Finset.range k) ↦
          v ⟨i.1, Finset.mem_union_left J i.2⟩,
        fun i : ↥I ↦ v ⟨f i.1, Finset.mem_union_right (Finset.range k)
          (Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩)⟩),
        ∑ i : ↥(Finset.range k),
          v ⟨i.1, Finset.mem_union_left J i.2⟩)) := by
    fun_prop
  have hright : Measurable (fun v : (↥({k} : Finset ℕ) → ℝ) ↦
      v ⟨k, Finset.mem_singleton_self k⟩) := by fun_prop
  have hc := hbase.symm.comp hleft hright
  have hsum (ω : Ω) :
      (∑ i : ↥(Finset.range k), T i.1 ω) = arrival T k ω := by
    simpa [arrival] using (Finset.sum_coe_sort (Finset.range k) (fun i ↦ T i ω))
  have hfun :
      (fun ω ↦ ((gapPrefix T k ω, fun i : ↥I ↦ T (k + i.1 + 1) ω),
        arrival T k ω)) =
      (fun ω ↦ (((fun i : ↥(Finset.range k) ↦ T i.1 ω,
        fun i : ↥I ↦ T (k + i.1 + 1) ω),
        ∑ i : ↥(Finset.range k), T i.1 ω))) := by
    funext ω
    rw [hsum]
    rfl
  rw [hfun]
  simpa only [Function.comp_def, f, J, H] using hc

/-- The strict prefix, current arrival, and straddling gap are jointly
independent of the entire later-gap process. -/
theorem indepFun_prefix_arrival_next_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} (hTm : ∀ i, Measurable (T i))
    (hind : iIndepFun T P) (k : ℕ) :
    IndepFun (fun ω ↦ ((gapPrefix T k ω, arrival T k ω), T k ω))
      (fun ω i ↦ T (k + i + 1) ω) P := by
  apply IndepFun.indepFun_process
    ((measurable_gapPrefix hTm k).prodMk (measurable_arrival hTm k) |>.prodMk (hTm k))
    (fun i ↦ hTm (k + i + 1))
  intro I
  let f : ℕ → ℕ := fun i ↦ k + i + 1
  let J : Finset ℕ := I.image f
  have hdis : Disjoint (Finset.range (k + 1)) J := by
    rw [Finset.disjoint_left]
    intro a haL haR
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp haR
    simp only [Finset.mem_range] at haL
    dsimp [f] at haL
    omega
  have hbase := hind.indepFun_finset (Finset.range (k + 1)) J hdis hTm
  have hleft : Measurable (fun v : (↥(Finset.range (k + 1)) → ℝ) ↦
      ((fun i : ↥(Finset.range k) ↦
          v ⟨i.1, Finset.mem_range.mpr
          ((Finset.mem_range.mp i.2).trans (Nat.lt_succ_self k))⟩,
        ∑ i : ↥(Finset.range k),
          v ⟨i.1, Finset.mem_range.mpr
            ((Finset.mem_range.mp i.2).trans (Nat.lt_succ_self k))⟩),
        v ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)) := by
    fun_prop
  have hright : Measurable (fun v : (↥J → ℝ) ↦ fun i : ↥I ↦
      v ⟨f i.1, Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩⟩) := by
    fun_prop
  have hc := hbase.comp hleft hright
  have hsum (ω : Ω) :
      (∑ i : ↥(Finset.range k), T i.1 ω) = arrival T k ω := by
    simpa [arrival] using (Finset.sum_coe_sort (Finset.range k) (fun i ↦ T i ω))
  have hfun :
      (fun ω ↦ ((gapPrefix T k ω, arrival T k ω), T k ω)) =
        (fun ω ↦ ((fun i : ↥(Finset.range k) ↦ T i.1 ω,
          ∑ i : ↥(Finset.range k), T i.1 ω), T k ω)) := by
    funext ω
    rw [hsum]
    rfl
  rw [hfun]
  simpa only [Function.comp_def, f, J] using hc

/-- Unnormalized joint renewal cylinders for the strict prefix, the
overshoot, and an arbitrary finite tuple of later gaps. -/
theorem measure_straddle_prefix_tailFinset_overshoot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) (I : Finset ℕ)
    {B : Set (↥(Finset.range k) → ℝ)} (hB : MeasurableSet B)
    {C : Set (↥I → ℝ)} (hC : MeasurableSet C) {A : Set ℝ} (hA : MeasurableSet A) :
    P {ω | gapPrefix T k ω ∈ B ∧ (fun i : ↥I ↦ T (k + i.1 + 1) ω) ∈ C ∧
        arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω ∧ overshoot T s k ω ∈ A} =
      P {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω} *
        P ((fun ω ↦ fun i : ↥I ↦ T (k + i.1 + 1) ω) ⁻¹' C) * expMeasure r A := by
  let V : Ω → (↥I → ℝ) := fun ω i ↦ T (k + i.1 + 1) ω
  let L : Ω → (((↥(Finset.range k) → ℝ) × ℝ) × ℝ) :=
    fun ω ↦ ((gapPrefix T k ω, arrival T k ω), T k ω)
  have hVm : Measurable V := measurable_pi_lambda _ fun i ↦ hTm (k + i.1 + 1)
  have hLm : Measurable L :=
    ((measurable_gapPrefix hTm k).prodMk (measurable_arrival hTm k)).prodMk (hTm k)
  have hLV : IndepFun L V P := by
    have h := (indepFun_prefix_arrival_next_tail hTm hind k).comp measurable_id
      (measurable_pi_lambda _ (fun i : ↥I ↦ measurable_pi_apply i.1))
    simpa only [Function.comp_def, id_eq, L, V] using h
  let F : Set (((↥(Finset.range k) → ℝ) × ℝ) × ℝ) :=
    {q | q.1.1 ∈ B ∧ q.1.2 ≤ s ∧ s < q.1.2 + q.2}
  have hF : MeasurableSet F := by
    dsimp [F]
    measurability
  have hinter : L ⁻¹' F ∩ V ⁻¹' C =
      {ω | gapPrefix T k ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, F, L, mem_setOf_eq, arrival_succ]
    tauto
  have hfirst : L ⁻¹' F =
      {ω | gapPrefix T k ω ∈ B ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω} := by
    ext ω
    simp only [mem_preimage, F, L, mem_setOf_eq, arrival_succ]
  have hbasefactor := hLV.measure_inter_preimage_eq_mul F C hF hC
  rw [hinter, hfirst] at hbasefactor
  have hrenew := measure_straddle_pastCylinder
    (W := fun ω ↦ (gapPrefix T k ω, V ω)) (S := arrival T k) (Y := T k)
    hr hs ((measurable_gapPrefix hTm k).prodMk hVm) (measurable_arrival hTm k)
    (hTm k) (hTlaw k) (indepFun_prefix_tailFinset_arrival_next hTm hind k I)
    (B ×ˢ C) (hB.prod hC) hA
  have hrenew' :
      P {ω | gapPrefix T k ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω ∧ overshoot T s k ω ∈ A} =
        P {ω | gapPrefix T k ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
          s < arrival T (k + 1) ω} * expMeasure r A := by
    simpa only [Set.mem_prod, arrival_succ, overshoot, and_assoc] using hrenew
  change P {ω | gapPrefix T k ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
      s < arrival T (k + 1) ω ∧ overshoot T s k ω ∈ A} = _
  rw [hrenew', hbasefactor]

/-- A finite later-gap tuple has its original finite product law. -/
theorem hasLaw_tailFinset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ} {r : ℝ}
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) (I : Finset ℕ) :
    HasLaw (fun ω ↦ fun i : ↥I ↦ T (k + i.1 + 1) ω)
      (Measure.pi fun _ : ↥I ↦ expMeasure r) P := by
  apply iIndepFun.hasLaw_pi (fun i : ↥I ↦ hTlaw (k + i.1 + 1))
  exact hind.precomp (g := fun i : ↥I ↦ k + i.1 + 1) (by
    intro a b hab
    apply Subtype.ext
    dsimp at hab
    omega)

/-- Conditioning on a nonnull straddle leaves a finite later-gap tuple's
product law unchanged. -/
theorem hasLaw_tailFinset_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) (I : Finset ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    HasLaw (fun ω ↦ fun i : ↥I ↦ T (k + i.1 + 1) ω)
      (Measure.pi fun _ : ↥I ↦ expMeasure r) P[|straddleEvent T s k] := by
  let _ := isProbabilityMeasure_expMeasure hr
  let Q := P[|straddleEvent T s k]
  let V : Ω → (↥I → ℝ) := fun ω i ↦ T (k + i.1 + 1) ω
  have hVm : Measurable V := measurable_pi_lambda _ fun i ↦ hTm (k + i.1 + 1)
  have hQm : AEMeasurable V Q := hVm.aemeasurable.mono_ac cond_absolutelyContinuous
  have hp := hasLaw_tailFinset hTm hTlaw hind k I
  change HasLaw V (Measure.pi fun _ : ↥I ↦ expMeasure r) P at hp
  refine ⟨hQm, ?_⟩
  ext C hC
  have hpC : P {ω | V ω ∈ C} = (Measure.pi fun _ : ↥I ↦ expMeasure r) C := by
    exact hp.measure_eq hC
  rw [Measure.map_apply_of_aemeasurable hQm hC, ← hpC]
  have hm := measure_straddle_prefix_tailFinset_overshoot hr hs hTm hTlaw hind k I
    (B := Set.univ) (C := C) (A := Set.univ) MeasurableSet.univ hC MeasurableSet.univ
  have hmaster : P {ω | V ω ∈ C ∧ arrival T k ω ≤ s ∧
      s < arrival T (k + 1) ω} =
      P {ω | arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} *
        P {ω | V ω ∈ C} := by
    simp only [Set.mem_univ, true_and, and_true, measure_univ, mul_one, V] at hm
    change P {ω | V ω ∈ C ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω} =
      P {ω | arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} *
        P {ω | V ω ∈ C} at hm
    exact hm
  change Q {ω | V ω ∈ C} = P {ω | V ω ∈ C}
  rw [ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k)]
  have hset : straddleEvent T s k ∩ {ω | V ω ∈ C} =
      {ω | V ω ∈ C ∧ arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, straddleEvent, mem_setOf_eq]
    tauto
  have hbase : straddleEvent T s k =
      {ω | arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} := rfl
  rw [hset, hmaster, hbase]
  calc
    (P (straddleEvent T s k))⁻¹ *
        (P (straddleEvent T s k) * P {ω | V ω ∈ C}) =
      ((P (straddleEvent T s k))⁻¹ * P (straddleEvent T s k)) *
        P {ω | V ω ∈ C} := by ac_rfl
    _ = P {ω | V ω ∈ C} := by
      rw [ENNReal.inv_mul_cancel hE (measure_ne_top _ _), one_mul]

/-- Conditional joint law of the strict prefix, residual overshoot, and any
finite later-gap tuple. -/
theorem hasLaw_prefix_overshoot_tailFinset_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ) (I : Finset ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    HasLaw (fun ω ↦ (gapPrefix T k ω, overshoot T s k ω,
      fun i : ↥I ↦ T (k + i.1 + 1) ω))
      ((P[|straddleEvent T s k].map (gapPrefix T k)).prod
        ((expMeasure r).prod (Measure.pi fun _ : ↥I ↦ expMeasure r)))
      P[|straddleEvent T s k] := by
  let _ := isProbabilityMeasure_expMeasure hr
  let Q := P[|straddleEvent T s k]
  let V : Ω → (↥I → ℝ) := fun ω i ↦ T (k + i.1 + 1) ω
  let X : Ω → (↥(Finset.range k) → ℝ) := gapPrefix T k
  let R : Ω → ℝ := overshoot T s k
  have hXm : Measurable X := measurable_gapPrefix hTm k
  have hRm : Measurable R := measurable_overshoot hTm s k
  have hVm : Measurable V := measurable_pi_lambda _ fun i ↦ hTm (k + i.1 + 1)
  have hQm : AEMeasurable (fun ω ↦ (X ω, R ω, V ω)) Q :=
    (hXm.prodMk (hRm.prodMk hVm)).aemeasurable.mono_ac cond_absolutelyContinuous
  have hQX : AEMeasurable X Q := hXm.aemeasurable.mono_ac cond_absolutelyContinuous
  refine ⟨hQm, ?_⟩
  apply Measure.ext_prod₃
  intro B A C hB hA hC
  rw [Measure.map_apply_of_aemeasurable hQm (hB.prod (hA.prod hC))]
  rw [Measure.prod_prod, Measure.prod_prod]
  rw [Measure.map_apply_of_aemeasurable hQX hB]
  have htailC : P {ω | V ω ∈ C} = (Measure.pi fun _ : ↥I ↦ expMeasure r) C := by
    exact (hasLaw_tailFinset hTm hTlaw hind k I).measure_eq hC
  rw [← htailC]
  change Q {ω | X ω ∈ B ∧ R ω ∈ A ∧ V ω ∈ C} =
    Q (X ⁻¹' B) * (expMeasure r A * P {ω | V ω ∈ C})
  rw [ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k),
    ProbabilityTheory.cond_apply (measurableSet_straddleEvent hTm s k)]
  have hset₁ : straddleEvent T s k ∩ {ω | X ω ∈ B ∧ R ω ∈ A ∧ V ω ∈ C} =
      {ω | X ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
        s < arrival T (k + 1) ω ∧ R ω ∈ A} := by
    ext ω
    simp only [mem_inter_iff, mem_setOf_eq, straddleEvent, X, R, V]
    tauto
  have hset₂ : straddleEvent T s k ∩ X ⁻¹' B =
      {ω | X ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, straddleEvent, X]
    tauto
  rw [hset₁, hset₂]
  have hm := measure_straddle_prefix_tailFinset_overshoot hr hs hTm hTlaw hind k I hB hC hA
  change P {ω | X ω ∈ B ∧ V ω ∈ C ∧ arrival T k ω ≤ s ∧
      s < arrival T (k + 1) ω ∧ R ω ∈ A} =
    P {ω | X ω ∈ B ∧ arrival T k ω ≤ s ∧ s < arrival T (k + 1) ω} *
      P {ω | V ω ∈ C} * expMeasure r A at hm
  rw [hm]
  ac_rfl

/-- The entire post-straddle residual sequence has the original independent
exponential product law under a nonnull straddle conditioning. -/
theorem hasLaw_postStraddleGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    HasLaw (fun ω i ↦ postStraddleGap T s k i ω)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure r) P[|straddleEvent T s k] := by
  classical
  let _ := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure P[|straddleEvent T s k] :=
    ProbabilityTheory.cond_isProbabilityMeasure hE
  let Q := P[|straddleEvent T s k]
  let U : Ω → (ℕ → ℝ) := fun ω i ↦ postStraddleGap T s k i ω
  let R : Ω → ℝ := overshoot T s k
  let X : Ω → (↥(Finset.range k) → ℝ) := gapPrefix T k
  have hUm : Measurable U := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | zero => exact measurable_overshoot hTm s k
    | succ i => exact hTm (k + i + 1)
  have hXm : Measurable X := measurable_gapPrefix hTm k
  have hQU : AEMeasurable U Q := hUm.aemeasurable.mono_ac cond_absolutelyContinuous
  have hQX : AEMeasurable X Q := hXm.aemeasurable.mono_ac cond_absolutelyContinuous
  refine ⟨hQU, ?_⟩
  apply Measure.eq_infinitePi
  intro I t ht
  rw [Measure.map_apply_of_aemeasurable hQU
    (MeasurableSet.pi I.countable_toSet (fun i _ ↦ ht i))]
  let J : Finset ℕ := (I.erase 0).image Nat.pred
  let A : Set ℝ := if 0 ∈ I then t 0 else Set.univ
  let C : Set (↥J → ℝ) := Set.univ.pi fun j : ↥J ↦ t (j.1 + 1)
  have hA : MeasurableSet A := by
    dsimp [A]
    split_ifs <;> measurability
  have hC : MeasurableSet C := by
    exact MeasurableSet.pi Set.countable_univ (fun j _ ↦ ht (j.1 + 1))
  have hprodJ : (∏ j ∈ J, expMeasure r (t (j + 1))) =
      ∏ i ∈ I.erase 0, expMeasure r (t i) := by
    apply Finset.prod_bij (fun j _ ↦ j + 1)
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
      apply Finset.mem_erase.mpr
      refine ⟨by omega, ?_⟩
      simpa only [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi0)] using hiI
    · intro a₁ ha₁ a₂ ha₂ heq
      omega
    · intro b hb
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      refine ⟨b - 1, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
      omega
    · intro a ha
      rfl
  have hpi : (Measure.pi fun _ : ↥J ↦ expMeasure r) C =
      ∏ i ∈ I.erase 0, expMeasure r (t i) := by
    dsimp [C]
    rw [Measure.pi_pi, ← hprodJ]
    simpa only [Finset.univ_eq_attach] using
      (J.prod_attach (fun j ↦ expMeasure r (t (j + 1))))
  have htri := hasLaw_prefix_overshoot_tailFinset_cond_straddle
    hr hs hTm hTlaw hind k J hE
  let V : Ω → (↥J → ℝ) := fun ω i ↦ T (k + i.1 + 1) ω
  have hrect : Q {ω | X ω ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ∧
      R ω ∈ A ∧ V ω ∈ C} =
      (Q.map X Set.univ) * ((expMeasure r) A *
        (Measure.pi fun _ : ↥J ↦ expMeasure r) C) := by
    have he := htri.measure_eq
      (p := fun q ↦ q ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ×ˢ A ×ˢ C)
      (MeasurableSet.univ.prod (hA.prod hC))
    change Q {ω | X ω ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ∧
        R ω ∈ A ∧ V ω ∈ C} =
      ((Q.map X).prod ((expMeasure r).prod
        (Measure.pi fun _ : ↥J ↦ expMeasure r))) (Set.univ ×ˢ A ×ˢ C) at he
    rw [Measure.prod_prod, Measure.prod_prod] at he
    exact he
  have hXuniv : Q.map X Set.univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable hQX MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  rw [hXuniv, one_mul, hpi] at hrect
  have hset : U ⁻¹' Set.pi (I : Set ℕ) t = {ω | R ω ∈ A ∧ V ω ∈ C} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_univ, forall_true_left]
    constructor
    · intro hu
      constructor
      · dsimp [A]
        split_ifs with h0
        · have hu0 := hu 0 h0
          simpa only [U, R, postStraddleGap_zero_eq_overshoot] using hu0
        · trivial
      · intro j _
        obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp j.2
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hiI : i ∈ I := (Finset.mem_erase.mp hi).2
        have hui := hu i hiI
        change T (k + j.1 + 1) ω ∈ t (j.1 + 1)
        rw [← hip]
        cases i with
        | zero => exact (hi0 rfl).elim
        | succ n =>
            simpa only [U, V, postStraddleGap_succ, Nat.pred_succ] using hui
    · rintro ⟨hrA, hvC⟩ i hiI
      cases i with
      | zero =>
          have h0 : 0 ∈ I := hiI
          have hA0 : A = t 0 := by simp [A, h0]
          rw [hA0] at hrA
          simpa only [U, R, postStraddleGap_zero_eq_overshoot] using hrA
      | succ n =>
          have hn0 : n + 1 ≠ 0 := by omega
          have hnJ : n ∈ J := by
            apply Finset.mem_image.mpr
            exact ⟨n + 1, Finset.mem_erase.mpr ⟨hn0, hiI⟩, rfl⟩
          have hv := hvC ⟨n, hnJ⟩ (Set.mem_univ _)
          simpa only [U, V, postStraddleGap_succ] using hv
  have hleft : U ⁻¹' Set.pi (I : Set ℕ) t =
      {ω | X ω ∈ (Set.univ : Set (↥(Finset.range k) → ℝ)) ∧ R ω ∈ A ∧ V ω ∈ C} := by
    rw [hset]
    ext ω
    simp
  rw [hleft, hrect]
  by_cases h0 : 0 ∈ I
  · have hA0 : A = t 0 := by simp [A, h0]
    rw [hA0]
    exact Finset.mul_prod_erase I (fun i ↦ expMeasure r (t i)) h0
  · have hA0 : A = Set.univ := by simp [A, h0]
    have herase : I.erase 0 = I := Finset.erase_eq_of_notMem h0
    rw [hA0, herase, measure_univ, one_mul]

/-- On a nonnull straddle, the entire residual sequence is independent of
the complete strict gap prefix. -/
theorem indepFun_gapPrefix_postStraddleGap_cond_straddle
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ → Ω → ℝ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s)
    (hTm : ∀ i, Measurable (T i)) (hTlaw : ∀ i, HasLaw (T i) (expMeasure r) P)
    (hind : iIndepFun T P) (k : ℕ)
    (hE : P (straddleEvent T s k) ≠ 0) :
    IndepFun (gapPrefix T k) (fun ω i ↦ postStraddleGap T s k i ω)
      P[|straddleEvent T s k] := by
  classical
  let _ := isProbabilityMeasure_expMeasure hr
  let _ : IsProbabilityMeasure P[|straddleEvent T s k] :=
    ProbabilityTheory.cond_isProbabilityMeasure hE
  let Q := P[|straddleEvent T s k]
  let U : Ω → (ℕ → ℝ) := fun ω i ↦ postStraddleGap T s k i ω
  let R : Ω → ℝ := overshoot T s k
  let X : Ω → (↥(Finset.range k) → ℝ) := gapPrefix T k
  have hXm : Measurable X := measurable_gapPrefix hTm k
  have hUm : Measurable U := by
    apply measurable_pi_lambda
    intro i
    cases i with
    | zero => exact measurable_overshoot hTm s k
    | succ i => exact hTm (k + i + 1)
  have hfinite : ∀ I : Finset ℕ, IndepFun X (fun ω (i : ↥I) ↦ U ω i.1) Q := by
    intro I
    let J : Finset ℕ := (I.erase 0).image Nat.pred
    let V : Ω → (↥J → ℝ) := fun ω i ↦ T (k + i.1 + 1) ω
    let Φ : (ℝ × (↥J → ℝ)) → (↥I → ℝ) := fun q i ↦
      if hi : (i : ℕ) = 0 then q.1 else
        q.2 ⟨Nat.pred i.1, Finset.mem_image.mpr
          ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩, rfl⟩⟩
    have hΦ : Measurable Φ := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : (i : ℕ) = 0
      · simpa only [Φ, dif_pos hi] using (measurable_fst : Measurable
          (fun q : ℝ × (↥J → ℝ) ↦ q.1))
      · simp only [Φ, dif_neg hi]
        exact (measurable_pi_apply _).comp measurable_snd
    have htri := hasLaw_prefix_overshoot_tailFinset_cond_straddle
      hr hs hTm hTlaw hind k J hE
    have hXlaw : HasLaw X (Q.map X) Q :=
      ⟨hXm.aemeasurable.mono_ac cond_absolutelyContinuous, rfl⟩
    let _ : IsProbabilityMeasure (Q.map X) :=
      Measure.isProbabilityMeasure_map hXlaw.aemeasurable
    have hsnd : HasLaw
        (Prod.snd : (↥(Finset.range k) → ℝ) × (ℝ × (↥J → ℝ)) → ℝ × (↥J → ℝ))
        ((expMeasure r).prod (Measure.pi fun _ : ↥J ↦ expMeasure r))
        ((Q.map X).prod ((expMeasure r).prod
          (Measure.pi fun _ : ↥J ↦ expMeasure r))) := by
      exact measurePreserving_snd.hasLaw
    have hY : HasLaw (fun ω ↦ (R ω, V ω))
        ((expMeasure r).prod (Measure.pi fun _ : ↥J ↦ expMeasure r)) Q := by
      have hc := hsnd.comp htri
      exact hc
    have hjoint : IndepFun X (fun ω ↦ (R ω, V ω)) Q := by
      rw [indepFun_iff_hasLaw_prodMk_prod hXlaw hY]
      exact htri
    have hc := hjoint.comp measurable_id hΦ
    have hpoint (ω : Ω) : (fun i : ↥I ↦ U ω i.1) = Φ (R ω, V ω) := by
      funext i
      rcases i with ⟨(_ | n), hiI⟩
      · simp only [Φ, dif_pos rfl, U, R, postStraddleGap_zero_eq_overshoot]
      · have hn0 : n + 1 ≠ 0 := by omega
        simp only [Φ, dif_neg hn0, Nat.pred_succ, U, V, postStraddleGap_succ]
    have heq : (fun ω ↦ Φ (R ω, V ω)) = (fun ω (i : ↥I) ↦ U ω i.1) := by
      funext ω
      exact (hpoint ω).symm
    simp only [Function.comp_def, id_eq] at hc
    rw [heq] at hc
    exact hc
  have h := IndepFun.indepFun_process hXm
    (fun i ↦ (measurable_pi_apply i).comp hUm) hfinite
  exact h

/-- Literal rate-two whole-residual law and prefix independence on the
canonical clock, in the exact form consumed by the increment reduction. -/
theorem rateTwo_wholeResidual_conditional_package {s : ℝ≥0} (hs : 0 < s) (k : ℕ) :
    HasLaw
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      canonicalGapMeasure rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] ∧
    IndepFun (gapPrefix canonicalGap k)
      (fun g : RateTwoClockSpace ↦ fun i ↦ postStraddleGap canonicalGap (s : ℝ) k i g)
      rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  have hE := rateTwo_straddleEvent_ne_zero hs k
  have hs' : 0 ≤ (s : ℝ) := NNReal.coe_nonneg s
  constructor
  · exact hasLaw_postStraddleGap_cond_straddle (by norm_num) hs'
      measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k hE
  · exact indepFun_gapPrefix_postStraddleGap_cond_straddle (by norm_num) hs'
      measurable_canonicalGap hasLaw_rateTwoGap iIndepFun_rateTwoGap k hE

/-- The literal rate-two increment law, with all whole-residual premises
now discharged on every straddle event. -/
theorem hasLaw_rateTwo_count_sub {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
      (poissonMeasure ((2 : ℝ≥0) * (t - s))) rateTwoGapLaw := by
  apply hasLaw_rateTwo_count_sub_of_whole_residual_law hs hst
  intro k
  exact (rateTwo_wholeResidual_conditional_package hs k).1

/-- Conditional exact increment law and independence from the complete strict
prefix on each straddle event. -/
theorem rateTwo_conditional_increment_law_and_gapPrefix_indep
    {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (k : ℕ) :
    HasLaw (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
        (poissonMeasure ((2 : ℝ≥0) * (t - s)))
        rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] ∧
      IndepFun (gapPrefix canonicalGap k)
        (fun g : RateTwoClockSpace ↦ count canonicalGap t g - count canonicalGap s g)
        rateTwoGapLaw[|straddleEvent canonicalGap (s : ℝ) k] := by
  have hp := rateTwo_wholeResidual_conditional_package hs k
  exact conditional_increment_law_and_gapPrefix_indep_of_whole_residual
    hs hst k hp.1 hp.2

end SquareIce.FixedTimePoisson.WholeResidualStrongMarkov
