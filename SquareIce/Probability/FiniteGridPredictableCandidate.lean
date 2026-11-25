/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.FiniteGridPredictableVariationConvergence
import Mathlib.Topology.EMetricSpace.BoundedVariation

set_option maxHeartbeats 1000000

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory ComplexConjugate

namespace SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate

noncomputable section

open InfiniteVolume InfiniteVolume.StationaryModel
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridCovariation
open SquareIce.FullPlaneWalk.FiniteGridMaximal
open SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableConvergence
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

noncomputable def realTimeGridIndex (s δ t : ℝ≥0) : ℕ :=
  if t < s then 0 else ⌊(t - s) / δ⌋₊

noncomputable def gridStepProcess (s δ : ℝ≥0) (A : ℕ → Ω → ℝ) :
    ℝ≥0 → Ω → ℝ := fun t z => A (realTimeGridIndex s δ t) z

lemma realTimeGridIndex_eq_iff {s δ t : ℝ≥0} (hδ : 0 < δ) (hts : s ≤ t) (n : ℕ) :
    realTimeGridIndex s δ t = n ↔
      correctedGridTime s δ n ≤ t ∧ t < correctedGridTime s δ (n + 1) := by
  have hnot : ¬ t < s := not_lt.mpr hts
  rw [realTimeGridIndex, if_neg hnot, Nat.floor_eq_iff (by positivity)]
  constructor
  · rintro ⟨hn, hnext⟩
    have h1 : (n : ℝ≥0) * δ ≤ t - s := (le_div_iff₀ hδ).mp hn
    have h2 : t - s < ((n + 1 : ℕ) : ℝ≥0) * δ := (div_lt_iff₀ hδ).mp (by
      simpa only [Nat.cast_add, Nat.cast_one] using hnext)
    constructor
    · unfold correctedGridTime
      simpa only [add_comm] using (le_tsub_iff_right hts).mp h1
    · unfold correctedGridTime
      have h := (tsub_lt_iff_right hts).mp h2
      simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
        add_left_comm, add_assoc] using h
  · rintro ⟨hn, hnext⟩
    have h1 : (n : ℝ≥0) * δ ≤ t - s := by
      apply (le_tsub_iff_right hts).mpr
      simpa only [correctedGridTime, add_comm] using hn
    have h2 : t - s < ((n + 1 : ℕ) : ℝ≥0) * δ := by
      apply (tsub_lt_iff_right hts).mpr
      simpa only [correctedGridTime, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm, add_left_comm, add_assoc] using hnext
    exact ⟨(le_div_iff₀ hδ).mpr h1, by
      have h := (div_lt_iff₀ hδ).mpr h2
      simpa only [Nat.cast_add, Nat.cast_one] using h⟩

lemma monotone_realTimeGridIndex (s δ : ℝ≥0) : Monotone (realTimeGridIndex s δ) := by
  intro a b hab
  unfold realTimeGridIndex
  by_cases ha : a < s
  · simp [ha]
  · have hb : ¬ b < s := fun h => ha (hab.trans_lt h)
    simp only [ha, hb, if_false]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (tsub_le_tsub_right hab s) (zero_le))

private lemma measurableSet_time_vertical
    (N : Filtration ℝ≥0 m0) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    MeasurableSet[N.predictable] (S ×ˢ (Set.univ : Set Ω)) := by
  rw [(BorelSpace.measurable_eq (α := ℝ≥0)), borel_eq_generateFrom_Ioi] at hS
  induction S, hS using MeasurableSpace.generateFrom_induction with
  | hC T hT _ =>
      obtain ⟨r, rfl⟩ := hT
      exact measurableSet_predictable_Ioi_prod (𝓕 := N) MeasurableSet.univ
  | empty => simp
  | compl T hT ih =>
      have heq : Tᶜ ×ˢ (Set.univ : Set Ω) = (T ×ˢ (Set.univ : Set Ω))ᶜ := by
        ext p
        simp
      rw [heq]
      exact ih.compl
  | iUnion f hf ih =>
      have heq : (⋃ i, f i) ×ˢ (Set.univ : Set Ω) = ⋃ i, f i ×ˢ (Set.univ : Set Ω) := by
        ext p
        simp
      rw [heq]
      exact MeasurableSet.iUnion ih

private lemma isStronglyPredictable_supported
    (N : Filtration ℝ≥0 m0) {r : ℝ≥0} {S : Set ℝ≥0}
    (hS : MeasurableSet S) (hSr : S ⊆ Set.Ioi r) {A : Ω → ℝ}
    (hA : StronglyMeasurable[N r] A) :
    IsStronglyPredictable N (fun t z => S.indicator (fun _ => A z) t) := by
  let u : ℝ≥0 × Ω → ℝ := fun p => S.indicator (fun _ => A p.2) p.1
  change StronglyMeasurable[N.predictable] u
  apply Measurable.stronglyMeasurable
  have hmain : ∀ B : Set ℝ, MeasurableSet B → 0 ∉ B → MeasurableSet[N.predictable] (u ⁻¹' B) := by
    intro B hB h0
    have hAB : MeasurableSet[N r] (A ⁻¹' B) := hA.measurable hB
    have hprod : MeasurableSet[N.predictable] (Set.Ioi r ×ˢ (A ⁻¹' B)) :=
      measurableSet_predictable_Ioi_prod hAB
    have hvert := measurableSet_time_vertical N hS
    have heq : u ⁻¹' B = (Set.Ioi r ×ˢ (A ⁻¹' B)) ∩ (S ×ˢ (Set.univ : Set Ω)) := by
      ext ⟨t, z⟩
      by_cases ht : t ∈ S
      · simp [u, ht, hSr ht]
      · simp [u, ht, h0]
    rw [heq]
    exact hprod.inter hvert
  intro B hB
  by_cases h0 : (0 : ℝ) ∈ B
  · have hc := hmain Bᶜ hB.compl (by simp [h0])
    have heq : u ⁻¹' B = (u ⁻¹' Bᶜ)ᶜ := by
      ext p
      simp
    rw [heq]
    exact hc.compl
  · exact hmain B hB h0

private lemma strictMono_correctedGridTime {s δ : ℝ≥0} (hδ : 0 < δ) :
    StrictMono (correctedGridTime s δ) := by
  intro a b hab
  unfold correctedGridTime
  gcongr

private noncomputable def gridPredictablePiece (s δ : ℝ≥0) (A : ℕ → Ω → ℝ)
    (n : ℕ) : ℝ≥0 → Ω → ℝ := fun t z =>
  (Set.Ico (correctedGridTime s δ (n + 1)) (correctedGridTime s δ (n + 2))).indicator
    (fun _ => A (n + 1) z) t

private lemma isStronglyPredictable_gridPredictablePiece
    (N : Filtration ℝ≥0 m0) {s δ : ℝ≥0} (hδ : 0 < δ) {A : ℕ → Ω → ℝ}
    (hA : ∀ n, StronglyMeasurable[N (correctedGridTime s δ n)] (A (n + 1))) (n : ℕ) :
    IsStronglyPredictable N (gridPredictablePiece s δ A n) := by
  apply isStronglyPredictable_supported N measurableSet_Ico _ (hA n)
  intro t ht
  exact (strictMono_correctedGridTime hδ (Nat.lt_succ_self n)).trans_le ht.1

private lemma gridPredictablePiece_ne_zero_imp_index
    {s δ t : ℝ≥0} (hδ : 0 < δ) (hts : s ≤ t) {n : ℕ}
    (ht : t ∈ Set.Ico (correctedGridTime s δ (n + 1))
      (correctedGridTime s δ (n + 2))) :
    realTimeGridIndex s δ t = n + 1 :=
  (realTimeGridIndex_eq_iff hδ hts (n + 1)).2 ht

private lemma gridPartialSum_eq {s δ : ℝ≥0} (hδ : 0 < δ) (A : ℕ → Ω → ℝ)
    (hA0 : A 0 = 0) (N : ℕ) (t : ℝ≥0) (z : Ω)
    (hN : realTimeGridIndex s δ t < N) :
    (∑ n ∈ Finset.range N, gridPredictablePiece s δ A n t z) = gridStepProcess s δ A t z := by
  classical
  by_cases hts : t < s
  · have hi : realTimeGridIndex s δ t = 0 := by simp [realTimeGridIndex, hts]
    have hzero : ∀ n : ℕ, gridPredictablePiece s δ A n t z = 0 := by
      intro n
      apply Set.indicator_of_notMem
      intro ht
      have hs : s ≤ correctedGridTime s δ (n + 1) := by
        have := monotone_correctedGridTime s δ (Nat.zero_le (n + 1))
        simpa only [correctedGridTime, Nat.cast_zero, zero_mul, add_zero] using this
      exact (not_le.mpr hts) (hs.trans ht.1)
    simp only [hzero, Finset.sum_const_zero, gridStepProcess, hi]
    change 0 = A 0 z
    rw [hA0]
    rfl
  · have hst : s ≤ t := not_lt.mp hts
    have hi := (realTimeGridIndex_eq_iff hδ hst (realTimeGridIndex s δ t)).mp rfl
    generalize hm : realTimeGridIndex s δ t = m at hi hN ⊢
    cases m with
    | zero =>
        have hzero : ∀ n : ℕ, gridPredictablePiece s δ A n t z = 0 := by
          intro n
          apply Set.indicator_of_notMem
          intro ht
          have hindex := gridPredictablePiece_ne_zero_imp_index hδ hst ht
          rw [hm] at hindex
          omega
        simp only [hzero, Finset.sum_const_zero, gridStepProcess, hm]
        change 0 = A 0 z
        rw [hA0]
        rfl
    | succ k =>
        have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single_of_mem k hkN]
        · simp only [gridPredictablePiece, gridStepProcess, hm]
          have hi' : t ∈ Set.Ico (correctedGridTime s δ (k + 1))
              (correctedGridTime s δ (k + 2)) := by
            rw [show k + 2 = k + (1 + 1) by omega]
            exact hi
          rw [Set.indicator_of_mem hi']
        · intro b hb hkb
          apply Set.indicator_of_notMem
          intro ht
          have hindex := gridPredictablePiece_ne_zero_imp_index hδ hst ht
          rw [hm] at hindex
          omega

lemma isStronglyPredictable_gridStepProcess
    (N : Filtration ℝ≥0 m0) {s δ : ℝ≥0} (hδ : 0 < δ) {A : ℕ → Ω → ℝ}
    (hA0 : A 0 = 0)
    (hA : ∀ n, StronglyMeasurable[N (correctedGridTime s δ n)] (A (n + 1))) :
    IsStronglyPredictable N (gridStepProcess s δ A) := by
  change StronglyMeasurable[N.predictable] (Function.uncurry (gridStepProcess s δ A))
  refine stronglyMeasurable_of_tendsto (u := Filter.atTop)
    (f := fun M : ℕ => fun p : ℝ≥0 × Ω =>
      ∑ n ∈ Finset.range M, gridPredictablePiece s δ A n p.1 p.2) ?_ ?_
  · intro M
    let v : ℕ → (ℝ≥0 × Ω) → ℝ := fun n p => gridPredictablePiece s δ A n p.1 p.2
    have hv : ∀ n ∈ Finset.range M, StronglyMeasurable[N.predictable] (v n) := by
      intro n hn
      exact isStronglyPredictable_gridPredictablePiece N hδ hA n
    have h := Finset.stronglyMeasurable_sum (Finset.range M) hv
    have heq : (fun p : ℝ≥0 × Ω =>
        ∑ n ∈ Finset.range M, gridPredictablePiece s δ A n p.1 p.2) =
        ∑ n ∈ Finset.range M, v n := by
      funext p
      simp [v]
    rw [heq]
    exact h
  · rw [tendsto_pi_nhds]
    intro p
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (realTimeGridIndex s δ p.1 + 1)] with M hM
    exact gridPartialSum_eq hδ A hA0 M p.1 p.2 (by omega)

private lemma gridStepProcess_const_of_lt {s δ t : ℝ≥0} (hts : t < s) (A : ℕ → Ω → ℝ) :
    gridStepProcess s δ A t = A 0 := by
  funext z
  simp [gridStepProcess, realTimeGridIndex, hts]

private lemma le_correctedGridTime (s δ : ℝ≥0) (n : ℕ) :
    s ≤ correctedGridTime s δ n := by
  unfold correctedGridTime
  exact le_add_of_nonneg_right (by positivity)

lemma cadlag_gridStepProcess {s δ : ℝ≥0} (hδ : 0 < δ) (A : ℕ → Ω → ℝ) (z : Ω) :
    (∀ t : ℝ≥0, ContinuousWithinAt (fun u => gridStepProcess s δ A u z) (Set.Ioi t) t) ∧
      (∀ t : ℝ≥0, ∃ l : ℝ, Tendsto (fun u => gridStepProcess s δ A u z) (𝓝[<] t) (𝓝 l)) := by
  have hright (t : ℝ≥0) : ContinuousWithinAt (fun u => gridStepProcess s δ A u z) (Set.Ioi t) t := by
    by_cases hts : t < s
    · apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with u hut hu
      change u < s at hu
      simp [gridStepProcess, realTimeGridIndex, hts, hu]
    · have hst : s ≤ t := not_lt.mp hts
      let m := realTimeGridIndex s δ t
      have hi := (realTimeGridIndex_eq_iff hδ hst m).mp rfl
      apply (tendsto_congr' ?_).2 tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hi.2)] with u hut hu
      have hsu : s ≤ u := (le_correctedGridTime s δ m).trans (hi.1.trans hut.le)
      have hidx : realTimeGridIndex s δ u = m :=
        (realTimeGridIndex_eq_iff hδ hsu m).2 ⟨hi.1.trans hut.le, hu⟩
      simp only [gridStepProcess, hidx, m]
  refine ⟨hright, ?_⟩
  intro t
  by_cases hts : t < s
  · refine ⟨A 0 z, ?_⟩
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)] with u hut hu
    change u < s at hu
    simp [gridStepProcess, realTimeGridIndex, hu]
  · have hst : s ≤ t := not_lt.mp hts
    generalize hm : realTimeGridIndex s δ t = m
    have hi := (realTimeGridIndex_eq_iff hδ hst m).mp hm
    cases m with
    | zero =>
        refine ⟨A 0 z, ?_⟩
        apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with u hut
        by_cases hus : u < s
        · simp [gridStepProcess, realTimeGridIndex, hus]
        · have hsu : s ≤ u := not_lt.mp hus
          have hidx : realTimeGridIndex s δ u = 0 :=
            (realTimeGridIndex_eq_iff hδ hsu 0).2 ⟨by simpa [correctedGridTime],
              hut.trans hi.2⟩
          simp only [gridStepProcess, hidx]
    | succ k =>
        by_cases hboundary : correctedGridTime s δ (k + 1) = t
        · refine ⟨A k z, ?_⟩
          have hkt : correctedGridTime s δ k < t :=
            (strictMono_correctedGridTime hδ (Nat.lt_succ_self k)).trans_le hi.1
          apply (tendsto_congr' ?_).2 tendsto_const_nhds
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hkt)] with u hut hu
          have hsu : s ≤ u := by
            have hs : correctedGridTime s δ 0 ≤ correctedGridTime s δ k :=
              monotone_correctedGridTime s δ (Nat.zero_le k)
            have hsku : correctedGridTime s δ k ≤ u := hu.le
            exact (by simpa [correctedGridTime] using hs.trans hsku)
          have hidx : realTimeGridIndex s δ u = k :=
            (realTimeGridIndex_eq_iff hδ hsu k).2 ⟨hu.le, by simpa [hboundary] using hut⟩
          simp only [gridStepProcess, hidx]
        · have hlt : correctedGridTime s δ (k + 1) < t := lt_of_le_of_ne hi.1 hboundary
          refine ⟨A (k + 1) z, ?_⟩
          apply (tendsto_congr' ?_).2 tendsto_const_nhds
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with u hut hu
          have hsu : s ≤ u := (le_correctedGridTime s δ (k + 1)).trans hu.le
          have hidx : realTimeGridIndex s δ u = k + 1 :=
            (realTimeGridIndex_eq_iff hδ hsu (k + 1)).2 ⟨hu.le, hut.trans hi.2⟩
          simp only [gridStepProcess, hidx]

lemma locallyBoundedVariationOn_gridStepProcess {s δ : ℝ≥0} {A : ℕ → Ω → ℝ}
    (z : Ω) (hA : Monotone (fun n => A n z)) :
    LocallyBoundedVariationOn (fun t => gridStepProcess s δ A t z) Set.univ := by
  exact ((hA.comp (monotone_realTimeGridIndex s δ)).monotoneOn Set.univ).locallyBoundedVariationOn

lemma ae_locallyBoundedVariationOn_gridPredictableQuadraticVariation
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (s δ : ℝ≥0) :
    ∀ᵐ z ∂P, LocallyBoundedVariationOn (fun t => gridStepProcess s δ
      (gridPredictableQuadraticVariation P N X) t z) Set.univ := by
  have hnn : ∀ᵐ z ∂P, ∀ k : ℕ,
      0 ≤ P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] z :=
    ae_all_iff.mpr fun k => condExp_nonneg (ae_of_all _ fun w => sq_nonneg _)
  filter_upwards [hnn] with z hz
  apply locallyBoundedVariationOn_gridStepProcess z
  apply monotone_nat_of_le_succ
  intro n
  have hsucc : gridPredictableQuadraticVariation P N X (n + 1) z =
      gridPredictableQuadraticVariation P N X n z +
        P[fun v => (X (n + 1) v - X n v) ^ 2 | N n] z := by
    simp [gridPredictableQuadraticVariation, Finset.sum_range_succ]
  rw [hsucc]
  exact le_add_of_nonneg_right (hz n)

private lemma stronglyAdapted_gridPredictableQuadraticVariation
    {P : Measure Ω} {N : Filtration ℕ m0} {X : ℕ → Ω → ℝ} :
    StronglyAdapted N (gridPredictableQuadraticVariation P N X) := by
  intro n
  have heq : gridPredictableQuadraticVariation P N X n =
      ∑ k ∈ Finset.range n, P[fun w => (X (k + 1) w - X k w) ^ 2 | N k] := by
    funext z
    simp [gridPredictableQuadraticVariation]
  rw [heq]
  apply Finset.stronglyMeasurable_sum
  intro k hk
  exact stronglyMeasurable_condExp.mono (N.mono (Finset.mem_range_le hk))

end

end SquareIce.FullPlaneWalk.ContinuousNaturalTimeGridPredictableCandidate
