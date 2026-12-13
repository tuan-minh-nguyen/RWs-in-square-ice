import SquareIce.Probability.Trajectories.EvaluationMeasurability

/-!
# Finite-arrival paths in the genuine J1 topology

This module constructs piecewise-linear time changes from finite ordered knot
vectors. The construction is native; the inspected Atlas finite-vector step
construction is on a fixed grid and does not supply variable jump times.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

private def ramp (a d t : ℝ) : ℝ := min d (max 0 (t - a))

private lemma ramp_nonneg {a d : ℝ} (hd : 0 ≤ d) (t : ℝ) : 0 ≤ ramp a d t := by
  exact le_min hd (le_max_left _ _)

private lemma ramp_le_length (a d t : ℝ) : ramp a d t ≤ d := min_le_left _ _

private lemma monotone_ramp (a d : ℝ) : Monotone (ramp a d) := by
  intro s t hst
  exact min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hst a))

private lemma continuous_ramp (a d : ℝ) : Continuous (ramp a d) :=
  continuous_const.min (continuous_const.max (continuous_id.sub continuous_const))

private lemma ramp_eq_zero_of_le {a d t : ℝ} (hd : 0 ≤ d) (ht : t ≤ a) :
    ramp a d t = 0 := by
  have hi : 0 ≤ d := hd
  simp [ramp, max_eq_left (sub_nonpos.mpr ht), min_eq_right hi]

private lemma ramp_eq_length_of_ge {a d t : ℝ} (_hd : 0 ≤ d) (ht : a + d ≤ t) :
    ramp a d t = d := by
  have h : d ≤ max 0 (t - a) := by
    apply le_max_of_le_right
    linarith
  exact min_eq_left h

private lemma ramp_eq_sub_of_mem {a d t : ℝ} (hat : a ≤ t) (ht : t ≤ a + d) :
    ramp a d t = t - a := by
  have hnonneg : 0 ≤ t - a := sub_nonneg.mpr hat
  have hle : t - a ≤ d := by linarith
  simp [ramp, max_eq_right hnonneg, min_eq_right hle]

private lemma ramp_strict_of_between {a d s t : ℝ} (hd : 0 < d)
    (hsu : a < t) (hst : s < t) (hse : s < a + d) :
    ramp a d s < ramp a d t := by
  by_cases hsa : s ≤ a
  · rw [ramp_eq_zero_of_le hd.le hsa]
    have ht : a < t := hsu
    have hpos : 0 < min d (t - a) := lt_min hd (sub_pos.mpr ht)
    have hmax : max 0 (t - a) = t - a := max_eq_right (sub_nonneg.mpr ht.le)
    rw [ramp, hmax]
    exact hpos
  · have has : a < s := lt_of_not_ge hsa
    by_cases ht : a + d ≤ t
    · rw [ramp_eq_length_of_ge hd.le ht, ramp_eq_sub_of_mem has.le hse.le]
      linarith
    · have htt : t ≤ a + d := le_of_not_ge ht
      rw [ramp_eq_sub_of_mem has.le hse.le, ramp_eq_sub_of_mem hsu.le htt]
      linarith


private def knotsLength (s : Fin (K + 2) → ℝ) (i : Fin (K + 1)) : ℝ :=
  s i.succ - s i.castSucc

private lemma knotsLength_pos {s : Fin (K + 2) → ℝ} (hs : StrictMono s)
    (i : Fin (K + 1)) : 0 < knotsLength s i :=
  sub_pos.mpr ((Fin.strictMono_iff_lt_succ.mp hs) i)

private lemma start_add_knotsLength (s : Fin (K + 2) → ℝ) (i : Fin (K + 1)) :
    s i.castSucc + knotsLength s i = s i.succ := by
  simp [knotsLength]

private def rampSum (s : Fin (K + 2) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (K + 1), ramp (s i.castSucc) (knotsLength s i) t

private lemma rampSum_eq_sub {n : ℕ} (s : Fin (n + 2) → ℝ) (hs : StrictMono s)
    {t : ℝ} (ht0 : s 0 ≤ t) (htlast : t ≤ s (Fin.last (n + 1))) :
    rampSum s t = t - s 0 := by
  induction n with
  | zero =>
      change t ≤ s 1 at htlast
      simp only [rampSum, Fin.sum_univ_succ]
      have h := ramp_eq_sub_of_mem (a := s (0 : Fin 1).castSucc)
        (d := knotsLength s 0) (t := t) ht0 (by rwa [start_add_knotsLength])
      simpa using h
  | succ n ih =>
      let s' : Fin (n + 2) → ℝ := fun i => s i.succ
      have hs' : StrictMono s' := fun _ _ h => hs (Fin.succ_lt_succ_iff.mpr h)
      rw [rampSum, Fin.sum_univ_succ]
      by_cases ht : t ≤ s 1
      · have hfirst : ramp (s (0 : Fin (n + 2)).castSucc)
            (knotsLength s 0) t = t - s 0 := by
          have h := ramp_eq_sub_of_mem (a := s (0 : Fin (n + 2)).castSucc)
            (d := knotsLength s 0) (t := t) ht0 (by rwa [start_add_knotsLength])
          simpa using h
        have htail : ∀ i : Fin (n + 1),
            ramp (s i.succ.castSucc) (knotsLength s i.succ) t = 0 := by
          intro i
          apply ramp_eq_zero_of_le (knotsLength_pos hs _).le
          apply ht.trans
          apply hs.monotone
          change (1 : ℕ) ≤ (i.succ.castSucc : ℕ)
          simp
        rw [hfirst]
        simp only [htail, Finset.sum_const_zero, add_zero]
      · have ht1 : s 1 ≤ t := le_of_not_ge ht
        have hfirst : ramp (s (0 : Fin (n + 2)).castSucc)
            (knotsLength s 0) t = s 1 - s 0 := by
          have h := ramp_eq_length_of_ge (a := s (0 : Fin (n + 2)).castSucc)
            (d := knotsLength s 0) (t := t) (knotsLength_pos hs 0).le
            (by rw [start_add_knotsLength]; exact ht1)
          calc
            _ = knotsLength s 0 := h
            _ = s 1 - s 0 := by simp [knotsLength]
        have htail : (∑ i : Fin (n + 1),
            ramp (s i.succ.castSucc) (knotsLength s i.succ) t) = rampSum s' t := rfl
        rw [hfirst, htail]
        have h0' : s' 0 = s 1 := rfl
        have hlast' : s' (Fin.last (n + 1)) = s (Fin.last (n + 2)) := by
          simp [s', Fin.succ_last]
        rw [← h0'] at ht1
        rw [← hlast'] at htlast
        rw [ih s' hs' ht1 htlast, h0']
        ring

private lemma exists_segment {s : Fin (K + 2) → ℝ} (_hs : StrictMono s)
    {t u : ℝ} (ht0 : s 0 ≤ t) (hu : u ≤ s (Fin.last (K + 1))) (htu : t < u) :
    ∃ i : Fin (K + 1), s i.castSucc < u ∧ t < s i.succ := by
  have hlast : t < s (Fin.last (K + 1)) := htu.trans_le hu
  have hex : ∃ k : ℕ, ∃ hk : k < K + 1,
      t < s ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
    refine ⟨K, Nat.lt_succ_self _, ?_⟩
    simpa [Fin.last] using hlast
  let k := Nat.find hex
  obtain ⟨hk, htk⟩ := Nat.find_spec hex
  let i : Fin (K + 1) := ⟨k, hk⟩
  have hi : t < s i.succ := htk
  refine ⟨i, ?_, hi⟩
  by_cases hk0 : k = 0
  · have hi0 : i.castSucc = 0 := by
      apply Fin.ext
      simp [i, hk0]
    rw [hi0]
    exact ht0.trans_lt htu
  · have hmin := Nat.find_min hex (Nat.pred_lt hk0)
    have hkle : k - 1 < K + 1 := by omega
    have hnot : ¬ t < s i.castSucc := by
      intro h
      apply hmin
      refine ⟨hkle, ?_⟩
      change t < s ⟨k - 1 + 1, by omega⟩
      have heq : (⟨k - 1 + 1, by omega⟩ : Fin (K + 2)) = i.castSucc := by
        apply Fin.ext
        simp [i]
        omega
      rw [heq]
      exact h
    exact (le_of_not_gt hnot).trans_lt htu

private lemma strictMonoOn_rampSum {s : Fin (K + 2) → ℝ} (hs : StrictMono s) :
    StrictMonoOn (rampSum s) (Set.Icc (s 0) (s (Fin.last (K + 1)))) := by
  intro t ht u hu htu
  obtain ⟨i, hiu, hti⟩ := exists_segment hs ht.1 hu.2 htu
  apply Finset.sum_lt_sum
  · intro j hj
    exact monotone_ramp _ _ htu.le
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    apply ramp_strict_of_between (knotsLength_pos hs i) hiu htu
    rwa [start_add_knotsLength]

private def knotMap (s r : Fin (K + 2) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (K + 1),
    (knotsLength r i / knotsLength s i) * ramp (s i.castSucc) (knotsLength s i) t

private lemma continuous_knotMap (s r : Fin (K + 2) → ℝ) : Continuous (knotMap s r) := by
  apply continuous_finsetSum Finset.univ
  intro i hi
  exact continuous_const.mul (continuous_ramp _ _)

private lemma monotone_knotMap {s r : Fin (K + 2) → ℝ}
    (hs : StrictMono s) (hr : StrictMono r) : Monotone (knotMap s r) := by
  intro t u htu
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (monotone_ramp _ _ htu) (div_nonneg (knotsLength_pos hr i).le
    (knotsLength_pos hs i).le)

private lemma strictMonoOn_knotMap {s r : Fin (K + 2) → ℝ}
    (hs : StrictMono s) (hr : StrictMono r) :
    StrictMonoOn (knotMap s r) (Set.Icc (s 0) (s (Fin.last (K + 1)))) := by
  intro t ht u hu htu
  obtain ⟨i, hiu, hti⟩ := exists_segment hs ht.1 hu.2 htu
  apply Finset.sum_lt_sum
  · intro j hj
    exact mul_le_mul_of_nonneg_left (monotone_ramp _ _ htu.le) (div_nonneg (knotsLength_pos hr j).le
      (knotsLength_pos hs j).le)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    have hramp := ramp_strict_of_between (knotsLength_pos hs i) hiu htu (by
      rwa [start_add_knotsLength])
    exact mul_lt_mul_of_pos_left hramp (div_pos (knotsLength_pos hr i)
      (knotsLength_pos hs i))

private lemma knotMap_apply_zero {s : Fin (K + 2) → ℝ} (hs : StrictMono s)
    (r : Fin (K + 2) → ℝ) : knotMap s r (s 0) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  apply mul_eq_zero_of_right
  apply ramp_eq_zero_of_le (knotsLength_pos hs i).le
  exact hs.monotone (Fin.zero_le _)

private lemma knotMap_self {s : Fin (K + 2) → ℝ} (hs : StrictMono s)
    {t : ℝ} (ht0 : s 0 ≤ t) (htlast : t ≤ s (Fin.last (K + 1))) :
    knotMap s s t = t - s 0 := by
  rw [← rampSum_eq_sub s hs ht0 htlast]
  apply Finset.sum_congr rfl
  intro i hi
  rw [div_self (ne_of_gt (knotsLength_pos hs i)), one_mul]

private lemma knotMap_at_knot {n : ℕ} (s r : Fin (n + 2) → ℝ) (hs : StrictMono s)
    (j : Fin (n + 2)) : knotMap s r (s j) = r j - r 0 := by
  induction n with
  | zero =>
      fin_cases j
      · change knotMap s r (s 0) = r 0 - r 0
        rw [knotMap_apply_zero hs]
        simp
      · change knotMap s r (s 1) = r 1 - r 0
        simp only [knotMap, Fin.sum_univ_succ]
        have hramp : ramp (s (0 : Fin 1).castSucc) (knotsLength s 0)
            (s 1) = knotsLength s 0 := by
          apply ramp_eq_length_of_ge (knotsLength_pos hs 0).le
          rw [start_add_knotsLength, Fin.succ_zero_eq_one]
        rw [hramp, div_mul_cancel₀ _ (ne_of_gt (knotsLength_pos hs 0))]
        simp [knotsLength]
  | succ n ih =>
      let s' : Fin (n + 2) → ℝ := fun i => s i.succ
      let r' : Fin (n + 2) → ℝ := fun i => r i.succ
      have hs' : StrictMono s' := fun _ _ h => hs (Fin.succ_lt_succ_iff.mpr h)
      refine Fin.cases ?_ (fun j => ?_) j
      · change knotMap s r (s 0) = r 0 - r 0
        rw [knotMap_apply_zero hs]
        simp
      · rw [knotMap, Fin.sum_univ_succ]
        have hge : s 1 ≤ s j.succ := by
          apply hs.monotone
          change 1 ≤ j.1 + 1
          omega
        have hfirst : (knotsLength r 0 / knotsLength s 0) *
            ramp (s (0 : Fin (n + 2)).castSucc) (knotsLength s 0) (s j.succ) =
            knotsLength r 0 := by
          rw [ramp_eq_length_of_ge (a := s (0 : Fin (n + 2)).castSucc)
            (d := knotsLength s 0) (t := s j.succ) (knotsLength_pos hs 0).le
            (by rwa [start_add_knotsLength])]
          exact div_mul_cancel₀ _ (ne_of_gt (knotsLength_pos hs 0))
        have htail : (∑ i : Fin (n + 1), (knotsLength r i.succ / knotsLength s i.succ) *
            ramp (s i.succ.castSucc) (knotsLength s i.succ) (s j.succ)) =
            knotMap s' r' (s' j) := rfl
        rw [hfirst, htail, ih s' r' hs' j]
        simp [knotsLength, r']

abbrev OrderedJumpKnots (U : ℝ≥0) (K : ℕ) :=
  {s : Fin (K + 2) → ℝ // StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (K + 1)) = (U : ℝ)}

private lemma knotMap_normalized_first {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) : knotMap s.1 r.1 0 = 0 := by
  calc
    knotMap s.1 r.1 0 = knotMap s.1 r.1 (s.1 0) :=
      congrArg (knotMap s.1 r.1) s.2.2.1.symm
    _ = 0 := knotMap_apply_zero s.2.1 r.1

private lemma knotMap_normalized_last {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) : knotMap s.1 r.1 (U : ℝ) = (U : ℝ) := by
  calc
    knotMap s.1 r.1 (U : ℝ) = knotMap s.1 r.1 (s.1 (Fin.last (K + 1))) :=
      congrArg (knotMap s.1 r.1) s.2.2.2.symm
    _ = r.1 (Fin.last (K + 1)) - r.1 0 := knotMap_at_knot s.1 r.1 s.2.1 _
    _ = (U : ℝ) := by rw [r.2.2.1, r.2.2.2, sub_zero]

private noncomputable def knotMapHorizon {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) : Horizon U := by
  refine ⟨knotMap s.1 r.1 t.1, ?_, ?_⟩
  · calc
      0 = knotMap s.1 r.1 0 := (knotMap_normalized_first s r).symm
      _ ≤ knotMap s.1 r.1 t.1 := monotone_knotMap s.2.1 r.2.1 t.2.1
  · calc
      knotMap s.1 r.1 t.1 ≤ knotMap s.1 r.1 (U : ℝ) :=
        monotone_knotMap s.2.1 r.2.1 t.2.2
      _ = (U : ℝ) := knotMap_normalized_last s r

@[simp] private lemma knotMapHorizon_coe {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) :
    (knotMapHorizon s r t : ℝ) = knotMap s.1 r.1 t.1 := rfl

private noncomputable def knotOrderIso {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) : TimeChange U := by
  apply StrictMono.orderIsoOfSurjective (knotMapHorizon s r)
  · intro t u htu
    apply strictMonoOn_knotMap s.2.1 r.2.1
    · constructor
      · calc
          s.1 0 = 0 := s.2.2.1
          _ ≤ t.1 := t.2.1
      · calc
          t.1 ≤ (U : ℝ) := t.2.2
          _ = s.1 (Fin.last (K + 1)) := s.2.2.2.symm
    · constructor
      · calc
          s.1 0 = 0 := s.2.2.1
          _ ≤ u.1 := u.2.1
      · calc
          u.1 ≤ (U : ℝ) := u.2.2
          _ = s.1 (Fin.last (K + 1)) := s.2.2.2.symm
    · exact htu
  · intro y
    have hy : y.1 ∈ Set.Icc (knotMap s.1 r.1 0) (knotMap s.1 r.1 (U : ℝ)) := by
      rw [knotMap_normalized_first s r, knotMap_normalized_last s r]
      exact y.2
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc U.2
      (continuous_knotMap s.1 r.1).continuousOn hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

@[simp] private lemma knotOrderIso_apply_coe {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) :
    ((knotOrderIso s r) t : ℝ) = knotMap s.1 r.1 t.1 := rfl

def finiteJumpKnotError {U : ℝ≥0} {K : ℕ} (s r : OrderedJumpKnots U K) : ℝ :=
  ∑ i : Fin (K + 1),
    |knotsLength r.1 i / knotsLength s.1 i - 1| * knotsLength s.1 i

/-- The knot error is exactly the sum of absolute differences of the corresponding
holding lengths, with no ratio left in the public normalization. -/
theorem finiteJumpKnotError_eq_sum_abs {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) :
    finiteJumpKnotError s r = ∑ i : Fin (K + 1),
      |(r.1 i.succ - r.1 i.castSucc) - (s.1 i.succ - s.1 i.castSucc)| := by
  unfold finiteJumpKnotError
  apply Finset.sum_congr rfl
  intro i hi
  have hs : 0 < s.1 i.succ - s.1 i.castSucc := knotsLength_pos s.2.1 i
  change |(r.1 i.succ - r.1 i.castSucc) / (s.1 i.succ - s.1 i.castSucc) - 1| *
      (s.1 i.succ - s.1 i.castSucc) = _
  calc
    _ = |((r.1 i.succ - r.1 i.castSucc) / (s.1 i.succ - s.1 i.castSucc) - 1) *
        (s.1 i.succ - s.1 i.castSucc)| := by
      rw [abs_mul, abs_of_pos hs]
    _ = |(r.1 i.succ - r.1 i.castSucc) - (s.1 i.succ - s.1 i.castSucc)| := by
      congr 1
      field_simp [ne_of_gt hs]

private lemma finiteJumpKnotError_nonneg {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) : 0 ≤ finiteJumpKnotError s r := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (abs_nonneg _) (knotsLength_pos s.2.1 i).le

private lemma abs_knotMap_sub_le {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) :
    |knotMap s.1 r.1 t.1 - t.1| ≤ finiteJumpKnotError s r := by
  have ht0 : s.1 0 ≤ t.1 := by rw [s.2.2.1]; exact t.2.1
  have htlast : t.1 ≤ s.1 (Fin.last (K + 1)) := by rw [s.2.2.2]; exact t.2.2
  have hid : knotMap s.1 s.1 t.1 = t.1 := by
    rw [knotMap_self s.2.1 ht0 htlast, s.2.2.1, sub_zero]
  have hsub : knotMap s.1 r.1 t.1 - t.1 =
      knotMap s.1 r.1 t.1 - knotMap s.1 s.1 t.1 :=
    congrArg (fun y => knotMap s.1 r.1 t.1 - y) hid.symm
  rw [hsub]
  unfold knotMap finiteJumpKnotError
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin (K + 1),
        ((knotsLength r.1 i / knotsLength s.1 i) *
            ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1 -
          (knotsLength s.1 i / knotsLength s.1 i) *
            ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1)| ≤
        ∑ i : Fin (K + 1),
          |(knotsLength r.1 i / knotsLength s.1 i) *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1 -
            (knotsLength s.1 i / knotsLength s.1 i) *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (K + 1),
          |knotsLength r.1 i / knotsLength s.1 i - 1| *
            ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1 := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        |(knotsLength r.1 i / knotsLength s.1 i) *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1 -
            (knotsLength s.1 i / knotsLength s.1 i) *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1| =
            |(knotsLength r.1 i / knotsLength s.1 i - 1) *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1| := by
          congr 1
          rw [div_self (ne_of_gt (knotsLength_pos s.2.1 i))]
          ring
        _ = |knotsLength r.1 i / knotsLength s.1 i - 1| *
              |ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1| := abs_mul _ _
        _ = |knotsLength r.1 i / knotsLength s.1 i - 1| *
              ramp (s.1 i.castSucc) (knotsLength s.1 i) t.1 := by
          rw [abs_of_nonneg (ramp_nonneg (knotsLength_pos s.2.1 i).le t.1)]
    _ ≤ finiteJumpKnotError s r := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (ramp_le_length _ _ _) (abs_nonneg _)

private lemma timeDistortion_knotOrderIso_le {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) :
    timeDistortion (knotOrderIso s r) ≤ ENNReal.ofReal (finiteJumpKnotError s r) := by
  apply iSup_le
  intro t
  calc
    boundedEDist ((knotOrderIso s r) t) t ≤ edist ((knotOrderIso s r) t) t :=
      min_le_right _ _
    _ = ENNReal.ofReal (dist ((knotOrderIso s r) t) t) := edist_dist _ _
    _ = ENNReal.ofReal |knotMap s.1 r.1 t.1 - t.1| := by
      congr 1
    _ ≤ ENNReal.ofReal (finiteJumpKnotError s r) :=
      ENNReal.ofReal_le_ofReal (abs_knotMap_sub_le s r t)

private lemma continuous_finiteJumpKnotError {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) : Continuous (finiteJumpKnotError s) := by
  have hr (j : Fin (K + 2)) : Continuous (fun r : OrderedJumpKnots U K => r.1 j) :=
    (continuous_apply j).comp continuous_subtype_val
  apply continuous_finsetSum Finset.univ
  intro i hi
  exact (((((hr i.succ).sub (hr i.castSucc)).div continuous_const
    (fun _ => ne_of_gt (knotsLength_pos s.2.1 i))).sub continuous_const).abs).mul
      continuous_const

private lemma finiteJumpKnotError_self {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) : finiteJumpKnotError s s = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [div_self (ne_of_gt (knotsLength_pos s.2.1 i)), sub_self, abs_zero, zero_mul]

private lemma tendsto_timeDistortion_knotOrderIso {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) :
    Tendsto (fun r => timeDistortion (knotOrderIso s r)) (𝓝 s) (𝓝 0) := by
  have herr : Tendsto (finiteJumpKnotError s) (𝓝 s) (𝓝 0) := by
    have h : ContinuousAt (finiteJumpKnotError s) s :=
      (continuous_finiteJumpKnotError s).continuousAt
    change Tendsto (finiteJumpKnotError s) (𝓝 s) (𝓝 (finiteJumpKnotError s s)) at h
    simpa only [finiteJumpKnotError_self s] using h
  have hreal : Tendsto (fun r => ENNReal.ofReal (finiteJumpKnotError s r)) (𝓝 s) (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal herr
  exact tendsto_const_nhds.squeeze hreal
    (fun _ => bot_le) (fun r => timeDistortion_knotOrderIso_le s r)

private def interiorKnots {U : ℝ≥0} {K : ℕ} (τ : Fin K → Horizon U) :
    Fin (K + 2) → ℝ :=
  Fin.cases 0 (fun q : Fin (K + 1) => Fin.lastCases (U : ℝ) (fun k => (τ k : ℝ)) q)

@[simp] private lemma interiorKnots_zero {U : ℝ≥0} {K : ℕ} (τ : Fin K → Horizon U) :
    interiorKnots τ 0 = 0 := rfl

@[simp] private lemma interiorKnots_last {U : ℝ≥0} {K : ℕ} (τ : Fin K → Horizon U) :
    interiorKnots τ (Fin.last (K + 1)) = (U : ℝ) := by
  rw [← Fin.succ_last K]
  simp only [interiorKnots, Fin.cases_succ, Fin.lastCases_last]

@[simp] private lemma interiorKnots_internal {U : ℝ≥0} {K : ℕ}
    (τ : Fin K → Horizon U) (k : Fin K) :
    interiorKnots τ k.castSucc.succ = (τ k : ℝ) := by
  simp [interiorKnots]

def orderedJumpKnotsOfInterior {U : ℝ≥0} (hU : (0 : ℝ) < (U : ℝ)) {K : ℕ}
    (τ : Fin K → Horizon U) (hτ : StrictMono τ) (hpos : ∀ k, 0 < (τ k : ℝ))
    (hlast : ∀ k, (τ k : ℝ) < (U : ℝ)) : OrderedJumpKnots U K := by
  refine ⟨interiorKnots τ, ?_, interiorKnots_zero τ, interiorKnots_last τ⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  refine Fin.lastCases ?_ (fun q : Fin K => ?_) i
  · rw [Fin.succ_last, interiorKnots_last]
    cases K with
    | zero => simpa [interiorKnots] using hU
    | succ n =>
        have heq : (Fin.last (n + 1)).castSucc = (Fin.last n).castSucc.succ := by
          apply Fin.ext
          rfl
        rw [heq, interiorKnots_internal]
        exact hlast (Fin.last n)
  · cases K with
    | zero => exact Fin.elim0 q
    | succ n =>
        refine Fin.cases ?_ (fun j : Fin n => ?_) q
        · change interiorKnots τ 0 < interiorKnots τ (0 : Fin (n + 1)).castSucc.succ
          rw [interiorKnots_zero, interiorKnots_internal]
          exact hpos 0
        · change interiorKnots τ j.succ.castSucc.castSucc <
            interiorKnots τ j.succ.castSucc.succ
          have hleft : j.succ.castSucc.castSucc = j.castSucc.castSucc.succ := by
            apply Fin.ext
            rfl
          rw [hleft, interiorKnots_internal, interiorKnots_internal]
          exact (Fin.strictMono_iff_lt_succ.mp hτ) j

@[simp] lemma orderedJumpKnotsOfInterior_apply_zero {U : ℝ≥0}
    (hU : (0 : ℝ) < (U : ℝ)) {K : ℕ} (τ : Fin K → Horizon U) (hτ : StrictMono τ)
    (hpos : ∀ k, 0 < (τ k : ℝ)) (hlast : ∀ k, (τ k : ℝ) < (U : ℝ)) :
    (orderedJumpKnotsOfInterior hU τ hτ hpos hlast).1 0 = 0 :=
  (orderedJumpKnotsOfInterior hU τ hτ hpos hlast).2.2.1

@[simp] lemma orderedJumpKnotsOfInterior_apply_last {U : ℝ≥0}
    (hU : (0 : ℝ) < (U : ℝ)) {K : ℕ} (τ : Fin K → Horizon U) (hτ : StrictMono τ)
    (hpos : ∀ k, 0 < (τ k : ℝ)) (hlast : ∀ k, (τ k : ℝ) < (U : ℝ)) :
    (orderedJumpKnotsOfInterior hU τ hτ hpos hlast).1 (Fin.last (K + 1)) = (U : ℝ) :=
  (orderedJumpKnotsOfInterior hU τ hτ hpos hlast).2.2.2

@[simp] lemma orderedJumpKnotsOfInterior_apply_internal {U : ℝ≥0}
    (hU : (0 : ℝ) < (U : ℝ)) {K : ℕ} (τ : Fin K → Horizon U) (hτ : StrictMono τ)
    (hpos : ∀ k, 0 < (τ k : ℝ)) (hlast : ∀ k, (τ k : ℝ) < (U : ℝ))
    (k : Fin K) : (orderedJumpKnotsOfInterior hU τ hτ hpos hlast).1 k.castSucc.succ = (τ k : ℝ) := by
  simp [orderedJumpKnotsOfInterior]

/-- Interior knots are horizon points, strictly between the two normalized endpoints. -/
private def knotHorizon {U : ℝ≥0} {K : ℕ} (s : OrderedJumpKnots U K)
    (k : Fin K) : Horizon U :=
  ⟨s.1 k.castSucc.succ, by
    constructor
    · calc
        0 = s.1 0 := s.2.2.1.symm
        _ ≤ s.1 k.castSucc.succ := s.2.1.monotone (Fin.zero_le _)
    · calc
        s.1 k.castSucc.succ ≤ s.1 (Fin.last (K + 1)) := s.2.1.monotone (Fin.le_last _)
        _ = (U : ℝ) := s.2.2.2⟩

private lemma knotHorizon_coe {U : ℝ≥0} {K : ℕ} (s : OrderedJumpKnots U K)
    (k : Fin K) : (knotHorizon s k : ℝ) = s.1 k.castSucc.succ := rfl

private lemma knotHorizon_pos {U : ℝ≥0} {K : ℕ} (s : OrderedJumpKnots U K)
    (k : Fin K) : 0 < (knotHorizon s k : ℝ) := by
  change 0 < s.1 k.castSucc.succ
  calc
    0 = s.1 0 := s.2.2.1.symm
    _ < s.1 k.castSucc.succ := s.2.1 (Fin.mk_lt_mk.mpr (Nat.succ_pos _))

private lemma knotHorizon_lt {U : ℝ≥0} {K : ℕ} (s : OrderedJumpKnots U K)
    (k : Fin K) : (knotHorizon s k : ℝ) < (U : ℝ) := by
  change s.1 k.castSucc.succ < (U : ℝ)
  calc
    s.1 k.castSucc.succ < s.1 (Fin.last (K + 1)) :=
      s.2.1 (Fin.mk_lt_mk.mpr (by omega))
    _ = (U : ℝ) := s.2.2.2

private def finiteJumpOfNat {K : ℕ} (n : ℕ) (hn : n < K) : Fin K := ⟨n, hn⟩

private def finiteJumpTime {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) (n : ℕ) : ℝ :=
  if hn : n < K then (knotHorizon s (finiteJumpOfNat n hn) : ℝ)
  else (U : ℝ) + ((n - K : ℕ) : ℝ) + 1

private lemma finiteJumpTime_of_lt {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {n : ℕ} (hn : n < K) :
    finiteJumpTime s n = (knotHorizon s (finiteJumpOfNat n hn) : ℝ) := by
  simp [finiteJumpTime, hn]

private lemma finiteJumpTime_of_ge {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {n : ℕ} (hn : ¬ n < K) :
    finiteJumpTime s n = (U : ℝ) + ((n - K : ℕ) : ℝ) + 1 := by
  simp [finiteJumpTime, hn]

/-- A nonexplosive clock with the supplied `K` interior knots, followed by unit-spaced
jumps strictly beyond the horizon. -/
private noncomputable def finiteJumpClock {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) : JumpClock where
  jumpTime n := finiteJumpTime s n
  first_pos := by
    by_cases hK : 0 < K
    · rw [finiteJumpTime_of_lt _ hK]
      exact knotHorizon_pos s (finiteJumpOfNat 0 hK)
    · rw [finiteJumpTime_of_ge _ hK]
      have hU : 0 ≤ (U : ℝ) := U.2
      positivity
  strictMono := by
    intro m n hmn
    change finiteJumpTime s m < finiteJumpTime s n
    by_cases hn : n < K
    · have hm : m < K := hmn.trans hn
      rw [finiteJumpTime_of_lt _ hm, finiteJumpTime_of_lt _ hn]
      exact s.2.1 (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hmn 1))
    · by_cases hm : m < K
      · rw [finiteJumpTime_of_lt _ hm, finiteJumpTime_of_ge _ hn]
        have hleft : (knotHorizon s (finiteJumpOfNat m hm) : ℝ) < (U : ℝ) :=
          knotHorizon_lt s _
        have hnonneg : 0 ≤ ((n - K : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      · rw [finiteJumpTime_of_ge _ hm, finiteJumpTime_of_ge _ hn]
        have hsub : m - K < n - K := by omega
        have hcast : ((m - K : ℕ) : ℝ) < ((n - K : ℕ) : ℝ) := by exact_mod_cast hsub
        linarith
  unbounded t := by
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (t - (U : ℝ) - 1)
    refine ⟨K + n, ?_⟩
    have hnot : ¬ K + n < K := by omega
    rw [finiteJumpTime_of_ge _ hnot]
    have hcast : ((K + n - K : ℕ) : ℝ) = (n : ℝ) := by
      congr 1
      omega
    rw [hcast]
    linarith

@[simp] private lemma finiteJumpClock_jumpTime {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) (n : ℕ) :
    (finiteJumpClock s).jumpTime n = finiteJumpTime s n := rfl

private lemma finiteJumpClock_jumpTime_of_lt {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {n : ℕ} (hn : n < K) :
    (finiteJumpClock s).jumpTime n =
      (knotHorizon s (finiteJumpOfNat n hn) : ℝ) := by
  rw [finiteJumpClock_jumpTime, finiteJumpTime_of_lt _ hn]

private lemma finiteJumpClock_jumpTime_of_ge {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {n : ℕ} (hn : ¬ n < K) :
    (finiteJumpClock s).jumpTime n = (U : ℝ) + ((n - K : ℕ) : ℝ) + 1 := by
  rw [finiteJumpClock_jumpTime, finiteJumpTime_of_ge _ hn]

private lemma lt_finiteJumpClock_jumpTime_boundary {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {t : ℝ} (ht : t ≤ (U : ℝ)) :
    t < (finiteJumpClock s).jumpTime K := by
  rw [finiteJumpClock_jumpTime_of_ge _ (by omega)]
  simp only [Nat.sub_self, Nat.cast_zero]
  linarith

private lemma finiteJumpClock_count_le {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) {t : ℝ} (ht : t ≤ (U : ℝ)) :
    (finiteJumpClock s).count t ≤ K :=
  (finiteJumpClock s).count_le_of_lt (lt_finiteJumpClock_jumpTime_boundary s ht)

/-- Saturate a count to the available `K+1` holding values. -/
private def finiteSaturatedIndex {K : ℕ} (n : ℕ) : Fin (K + 1) :=
  ⟨min n K, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The right-continuous finite-jump path with values `v 0, …, v K` on the
successive half-open knot intervals. The final value is also used at the right endpoint. -/
noncomputable def finiteJumpPath {U : ℝ≥0} {K : ℕ} {E : Type*} [TopologicalSpace E]
    (s : OrderedJumpKnots U K) (v : Fin (K + 1) → E) : CadlagInterval U E :=
  restrictRealPath U
    (fun t => v (finiteSaturatedIndex ((finiteJumpClock s).count t)))
    ((finiteJumpClock s).isCadlagPath_subordinate
      (fun n => v (finiteSaturatedIndex n)))

@[simp] private lemma finiteJumpPath_apply_private {U : ℝ≥0} {K : ℕ}
    {E : Type*} [TopologicalSpace E] (s : OrderedJumpKnots U K)
    (v : Fin (K + 1) → E) (t : Horizon U) :
    finiteJumpPath s v t = v (finiteSaturatedIndex ((finiteJumpClock s).count t.1)) := rfl

private lemma knotOrderIso_knot {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (k : Fin K) :
    knotOrderIso s r (knotHorizon s k) = knotHorizon r k := by
  apply Subtype.ext
  change knotMap s.1 r.1 (s.1 k.castSucc.succ) = r.1 k.castSucc.succ
  rw [knotMap_at_knot s.1 r.1 s.2.1, r.2.2.1, sub_zero]

private lemma finiteJumpClock_lt_warp_iff {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) {n : ℕ} (hn : n < K) :
    t.1 < (finiteJumpClock s).jumpTime n ↔
      ((knotOrderIso s r) t).1 < (finiteJumpClock r).jumpTime n := by
  rw [finiteJumpClock_jumpTime_of_lt s hn, finiteJumpClock_jumpTime_of_lt r hn]
  let k : Fin K := finiteJumpOfNat n hn
  change t < knotHorizon s k ↔ (knotOrderIso s r) t < knotHorizon r k
  rw [← knotOrderIso_knot s r k]
  exact (knotOrderIso s r).lt_iff_lt.symm

/-- Minimal jump counts are equal when the clocks are bounded by `K` and have
the same strict threshold tests below `K`. -/
private lemma jumpCount_eq_of_threshold_iff {c d : JumpClock} {t u : ℝ} {K : ℕ}
    (hc : c.count t ≤ K) (hd : d.count u ≤ K)
    (h : ∀ n < K, (t < c.jumpTime n ↔ u < d.jumpTime n)) :
    c.count t = d.count u := by
  rcases lt_trichotomy (c.count t) (d.count u) with hlt | heq | hgt
  · have hn : c.count t < K := hlt.trans_le hd
    have hleft : t < c.jumpTime (c.count t) := c.lt_jumpTime_count t
    have hright : u < d.jumpTime (c.count t) := (h _ hn).1 hleft
    exact False.elim ((not_lt_of_ge (d.jumpTime_le_of_lt_count hlt)) hright)
  · exact heq
  · have hn : d.count u < K := hgt.trans_le hc
    have hright : u < d.jumpTime (d.count u) := d.lt_jumpTime_count u
    have hleft : t < c.jumpTime (d.count u) := (h _ hn).2 hright
    exact False.elim ((not_lt_of_ge (c.jumpTime_le_of_lt_count hgt)) hleft)

private lemma finiteJumpClock_count_warp {U : ℝ≥0} {K : ℕ}
    (s r : OrderedJumpKnots U K) (t : Horizon U) :
    (finiteJumpClock s).count t.1 =
      (finiteJumpClock r).count ((knotOrderIso s r) t).1 := by
  apply jumpCount_eq_of_threshold_iff
  · exact finiteJumpClock_count_le s t.2.2
  · exact finiteJumpClock_count_le r ((knotOrderIso s r) t).2.2
  · intro n hn
    exact finiteJumpClock_lt_warp_iff s r t hn

/-- After the explicit spline time change, only the finite holding-value errors remain. -/
private theorem pathDistortion_finiteJumpPath_le {U : ℝ≥0} {K : ℕ}
    {E : Type*} [PseudoEMetricSpace E] (s r : OrderedJumpKnots U K)
    (v w : Fin (K + 1) → E) :
    pathDistortion (finiteJumpPath s v) (finiteJumpPath r w) (knotOrderIso s r) ≤
      ∑ k, boundedEDist (v k) (w k) := by
  refine iSup_le fun t => ?_
  simp only [finiteJumpPath_apply_private]
  rw [← finiteJumpClock_count_warp s r t]
  exact Finset.single_le_sum
    (f := fun k : Fin (K + 1) => boundedEDist (v k) (w k))
    (fun _ _ => bot_le) (Finset.mem_univ _)

/-- Exact combined knot/value bound for arbitrary finite ordered-knot paths. -/
theorem j1EDist_finiteJumpPath_le {U : ℝ≥0} {K : ℕ}
    {E : Type*} [PseudoEMetricSpace E] (s r : OrderedJumpKnots U K)
    (v w : Fin (K + 1) → E) :
    j1EDist (finiteJumpPath s v) (finiteJumpPath r w) ≤
      max (ENNReal.ofReal (finiteJumpKnotError s r))
        (∑ k, boundedEDist (v k) (w k)) := by
  calc
    j1EDist (finiteJumpPath s v) (finiteJumpPath r w) ≤
        distortion (finiteJumpPath s v) (finiteJumpPath r w) (knotOrderIso s r) :=
      iInf_le _ _
    _ ≤ max (ENNReal.ofReal (finiteJumpKnotError s r))
        (∑ k, boundedEDist (v k) (w k)) :=
      max_le ((timeDistortion_knotOrderIso_le s r).trans (le_max_left _ _))
        ((pathDistortion_finiteJumpPath_le s r v w).trans (le_max_right _ _))

/-- With identical holding values, the finite knot error alone controls J1 distance. -/
theorem j1EDist_finiteJumpPath_same_values_le {U : ℝ≥0} {K : ℕ}
    {E : Type*} [PseudoEMetricSpace E] (s r : OrderedJumpKnots U K)
    (v : Fin (K + 1) → E) :
    j1EDist (finiteJumpPath s v) (finiteJumpPath r v) ≤
      ENNReal.ofReal (finiteJumpKnotError s r) := by
  simpa using j1EDist_finiteJumpPath_le s r v v


private lemma continuous_finiteJumpValueError {U : ℝ≥0} {K : ℕ}
    {E : Type*} [PseudoEMetricSpace E] (v : Fin (K + 1) → E) :
    Continuous (fun q : OrderedJumpKnots U K × (Fin (K + 1) → E) =>
      ∑ k, boundedEDist (v k) (q.2 k)) := by
  apply continuous_finsetSum Finset.univ
  intro k hk
  exact continuous_const.min
    (continuous_const.edist ((continuous_apply k).comp continuous_snd))

/-- Joint finite-knot/value path formation is continuous in the genuine J1 topology. -/
theorem continuous_finiteJumpPath {U : ℝ≥0} {K : ℕ}
    {E : Type*} [PseudoEMetricSpace E] :
    Continuous (fun q : OrderedJumpKnots U K × (Fin (K + 1) → E) =>
      finiteJumpPath q.1 q.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, v⟩
  rw [EMetric.continuousAt_iff']
  intro ε hε
  let g : OrderedJumpKnots U K × (Fin (K + 1) → E) → ℝ≥0∞ := fun q =>
    max (ENNReal.ofReal (finiteJumpKnotError s q.1))
      (∑ k, boundedEDist (v k) (q.2 k))
  have hg : Continuous g := by
    apply Continuous.max
    · exact ENNReal.continuous_ofReal.comp
        ((continuous_finiteJumpKnotError s).comp continuous_fst)
    · exact continuous_finiteJumpValueError v
  have hlim : Tendsto g (𝓝 (s, v)) (𝓝 0) := by
    have h : ContinuousAt g (s, v) := hg.continuousAt
    change Tendsto g (𝓝 (s, v)) (𝓝 (g (s, v))) at h
    simpa [g, finiteJumpKnotError_self] using h
  filter_upwards [(tendsto_order.mp hlim).2 ε hε] with q hq
  change j1EDist (finiteJumpPath q.1 q.2) (finiteJumpPath s v) < ε
  rw [j1EDist_comm]
  apply (j1EDist_finiteJumpPath_le s q.1 v q.2).trans_lt
  exact hq

/-- Measurability of finite knot and holding-value data gives strong J1 measurability.
No Borel-equals-product identification is used. -/
theorem stronglyMeasurable_finiteJumpPath {Ω : Type*} [MeasurableSpace Ω]
    {U : ℝ≥0} {K : ℕ} {E : Type*} [PseudoEMetricSpace E] [MeasurableSpace E]
    [SecondCountableTopology E] [BorelSpace E]
    {s : Ω → OrderedJumpKnots U K} {v : Ω → Fin (K + 1) → E}
    (hs : Measurable s) (hv : Measurable v) :
    StronglyMeasurable (fun ω => finiteJumpPath (s ω) (v ω)) := by
  exact continuous_finiteJumpPath.stronglyMeasurable.comp_measurable (hs.prodMk hv)

private lemma finiteJumpClock_count_at_zero {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) : (finiteJumpClock s).count 0 = 0 :=
  ((finiteJumpClock s).count_eq_zero_iff 0).2 (finiteJumpClock s).first_pos

/-- Before every jump, the finite path has its supplied initial value. -/
theorem finiteJumpPath_apply_zero {U : ℝ≥0} {K : ℕ} {E : Type*} [TopologicalSpace E]
    (s : OrderedJumpKnots U K) (v : Fin (K + 1) → E) :
    finiteJumpPath s v ⟨0, le_rfl, U.2⟩ = v 0 := by
  rw [finiteJumpPath_apply_private, finiteJumpClock_count_at_zero]
  congr 1

private lemma finiteJumpClock_count_at_horizon {U : ℝ≥0} {K : ℕ}
    (s : OrderedJumpKnots U K) : (finiteJumpClock s).count (U : ℝ) = K := by
  cases K with
  | zero =>
      apply ((finiteJumpClock s).count_eq_zero_iff (U : ℝ)).2
      exact lt_finiteJumpClock_jumpTime_boundary s le_rfl
  | succ n =>
      apply ((finiteJumpClock s).count_eq_succ_iff (U : ℝ) n).2
      constructor
      · rw [finiteJumpClock_jumpTime_of_lt _ (Nat.lt_succ_self n)]
        exact (knotHorizon_lt s _).le
      · exact lt_finiteJumpClock_jumpTime_boundary s le_rfl

/-- At the right horizon endpoint the last holding value is used, resolving the
right-endpoint case explicitly rather than extending a half-open interval by convention. -/
theorem finiteJumpPath_apply_right {U : ℝ≥0} {K : ℕ} {E : Type*} [TopologicalSpace E]
    (s : OrderedJumpKnots U K) (v : Fin (K + 1) → E) :
    finiteJumpPath s v ⟨(U : ℝ), U.2, le_rfl⟩ = v (Fin.last K) := by
  rw [finiteJumpPath_apply_private, finiteJumpClock_count_at_horizon]
  congr 1
  apply Fin.ext
  simp [finiteSaturatedIndex, Fin.last]

/-- Any clock-subordinated càdlàg path with the prescribed first `K` jumps and no
next jump by `U` is exactly the finite-knot path, including on ordinary fallback clocks.
No count-fibre measurability assumption or infinite-jump conclusion is present. -/
theorem finiteJumpPath_eq_restrictRealPath {U : ℝ≥0} {K : ℕ}
    {E : Type*} [TopologicalSpace E] (c : JumpClock) (A : ℕ → E)
    (s : OrderedJumpKnots U K)
    (hknots : ∀ k : Fin K, c.jumpTime k.1 = s.1 k.castSucc.succ)
    (hnext : (U : ℝ) < c.jumpTime K) :
    finiteJumpPath s (fun k => A k.1) =
      restrictRealPath U (fun t => A (c.count t)) (c.isCadlagPath_subordinate A) := by
  apply Subtype.ext
  funext t
  change A (finiteSaturatedIndex ((finiteJumpClock s).count t.1)) = A (c.count t.1)
  have hcount : (finiteJumpClock s).count t.1 = c.count t.1 := by
    apply jumpCount_eq_of_threshold_iff
    · exact finiteJumpClock_count_le s t.2.2
    · exact c.count_le_of_lt (t.2.2.trans_lt hnext)
    · intro n hn
      rw [finiteJumpClock_jumpTime_of_lt _ hn]
      let k : Fin K := ⟨n, hn⟩
      change t.1 < s.1 k.castSucc.succ ↔ t.1 < c.jumpTime n
      rw [hknots k]
  rw [hcount]
  congr 1
  exact min_eq_left (c.count_le_of_lt (t.2.2.trans_lt hnext))

/-- On a strictly finite-arrival fibre, the literal positive-time scaled square-ice
path is exactly the corresponding finite-knot path. Physical arrival `k` must be `T`
times the supplied knot and the next physical arrival must be beyond `T*U`. The
realized clock already includes its ordinary regular fallback; `a` and `start` are arbitrary. -/
theorem scaledSquareIcePath_eq_finiteJumpPath_of_arrivals
    (U T : ℝ≥0) (hT : 0 < (T : ℝ)) (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) {K : ℕ} (s : OrderedJumpKnots U K)
    (hknots : ∀ k : Fin K, (realizedJumpClock z.1).jumpTime k.1 =
      (T : ℝ) * s.1 k.castSucc.succ)
    (hnext : (T : ℝ) * (U : ℝ) < (realizedJumpClock z.1).jumpTime K) :
    scaledSquareIcePath U T a start z = finiteJumpPath s (fun k =>
      a⁻¹ • SquareIce.euclideanEmbed (walkState start z.2 k.1)) := by
  have hT0 : T ≠ 0 := ne_of_gt (NNReal.coe_pos.mp hT)
  apply Subtype.ext
  funext t
  rw [scaledSquareIcePath_apply_of_ne_zero hT0]
  change a⁻¹ • SquareIce.euclideanEmbed
      (walkState start z.2 ((realizedJumpClock z.1).count ((T : ℝ) * t.1))) =
    a⁻¹ • SquareIce.euclideanEmbed
      (walkState start z.2 (finiteSaturatedIndex ((finiteJumpClock s).count t.1)))
  have hTU : (T : ℝ) * t.1 < (realizedJumpClock z.1).jumpTime K :=
    (mul_le_mul_of_nonneg_left t.2.2 hT.le).trans_lt hnext
  have hcount : (finiteJumpClock s).count t.1 =
      (realizedJumpClock z.1).count ((T : ℝ) * t.1) := by
    apply jumpCount_eq_of_threshold_iff
    · exact finiteJumpClock_count_le s t.2.2
    · exact (realizedJumpClock z.1).count_le_of_lt hTU
    · intro n hn
      rw [finiteJumpClock_jumpTime_of_lt _ hn]
      let k : Fin K := ⟨n, hn⟩
      change t.1 < s.1 k.castSucc.succ ↔
        (T : ℝ) * t.1 < (realizedJumpClock z.1).jumpTime n
      rw [hknots k]
      exact (mul_lt_mul_iff_of_pos_left hT).symm
  rw [← hcount]
  have hc : (finiteSaturatedIndex ((finiteJumpClock s).count t.1) : ℕ) =
      (finiteJumpClock s).count t.1 :=
    min_eq_left (finiteJumpClock_count_le s t.2.2)
  rw [hc]

/-- The literal scaled square-ice path at acceleration zero fits the no-interior-jump
finite path for every scale and start, without any clock-fibre assumption. -/
theorem scaledSquareIcePath_time_zero_eq_finiteJumpPath
    (U : ℝ≥0) (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (s : OrderedJumpKnots U 0) :
    scaledSquareIcePath U 0 a start z = finiteJumpPath s (fun _ => 0) := by
  apply Subtype.ext
  funext t
  rw [scaledSquareIcePath_apply_zero]
  rfl

end
end SquareIce.FullPlaneWalk.QuenchedJ1
