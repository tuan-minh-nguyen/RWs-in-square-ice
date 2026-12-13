import SquareIce.DKKLM.Plane.EvenSpinFiniteEnergy
import SquareIce.DKKLM.Plane.SpinLimit
import Mathlib.Algebra.Order.Ring.Pow

set_option autoImplicit false
set_option warningAsError true

/-!
# Alternating crossings of bounded width at square ice

For the aspect-48 rectangles, a single prescription of the even spins in
the rectangle excludes every alternating crossing pair. On each bounded
width range, the bound on the number of starts converts this exclusion
probability into an exponential tail. This proves the bounded-width case
of the mechanism in DKKLM, Lemma 19.1, for the square-ice E8 plane limit.
-/

open scoped Topology ENNReal
open Filter MeasureTheory Set ProbabilityTheory
open SquareIce InfiniteVolume Components OrderedRectangleCrossings

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Client EnvironmentCompact Entropy M7

noncomputable section

private def crossingBoundingBox (x : Lattice) (n : ℕ) : Finset Lattice :=
  Finset.Icc (x.1 - 24 * (n : ℤ)) (x.1 + 24 * (n : ℤ)) ×ˢ
    Finset.Icc (x.2 - 24 * (n : ℤ)) (x.2 + 24 * (n : ℤ))

/-- The even faces of the closed aspect-48 crossing rectangle. -/
def crossingEvenFaces (x : Lattice) (n : ℕ) (d : Fin 4) : Finset Lattice := by
  classical
  exact (crossingBoundingBox x n).filter fun z =>
    EvenFace z ∧ integerToPlane z ∈ crossingRectangle x n d

private lemma mem_crossingBoundingBox {x z : Lattice} {n : ℕ} {d : Fin 4}
    (hz : integerToPlane z ∈ crossingRectangle x n d) :
    z ∈ crossingBoundingBox x n := by
  have h := (mem_crossingRectangle_iff d).mp hz
  simp only [crossingBoundingBox, Finset.mem_product, Finset.mem_Icc]
  fin_cases d <;>
    norm_num [crossingProgress, crossingOrder, crossingStart] at h <;>
    omega

@[simp] theorem mem_crossingEvenFaces {x z : Lattice} {n : ℕ} {d : Fin 4} :
    z ∈ crossingEvenFaces x n d ↔
      EvenFace z ∧ integerToPlane z ∈ crossingRectangle x n d := by
  classical
  rw [crossingEvenFaces, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_crossingBoundingBox h.2, h⟩⟩

private theorem card_crossingEvenFaces_le (x : Lattice) (n : ℕ) (d : Fin 4) :
    (crossingEvenFaces x n d).card ≤ (48 * n + 1)^2 := by
  classical
  unfold crossingEvenFaces
  have hcount (z : ℤ) :
      (Finset.Icc (z - 24 * (n : ℤ)) (z + 24 * (n : ℤ))).card = 48 * n + 1 := by
    rw [Int.card_Icc]
    omega
  exact (Finset.card_filter_le _ _).trans (by
    simp [crossingBoundingBox, hcount, pow_two])

private theorem not_hasOrderedCrossings_of_constant_evenSpin
    {h : Lattice → ℤ} {x : Lattice} {n m : ℕ} {d : Fin 4} {k sign : ℤ}
    (hm : 0 < m) (hk : k ≠ 0)
    (hspin : ∀ z ∈ crossingEvenFaces x n d, evenSpin h z = k) :
    ¬ HasOrderedCrossings h x n d sign (2 * m) := by
  rintro ⟨z, _, hpaths⟩
  have hsign (i : Fin (2 * m)) : k = if (i : ℕ) % 2 = 0 then sign else -sign := by
    obtain ⟨path, w, hhead, _, _, _, hsupport, hsigned⟩ := hpaths i
    have hzmem : z i ∈ path := List.mem_of_head? hhead
    have hz := List.forall_iff_forall_mem.mp hsigned.1 _ hzmem
    exact (hspin (z i) (mem_crossingEvenFaces.mpr ⟨hz.1, hsupport _ hzmem⟩)).symm.trans hz.2
  have h0 : k = sign := hsign ⟨0, by omega⟩
  have h1 : k = -sign := hsign ⟨1, by omega⟩
  exact hk (by omega)

private theorem exists_exterior_crossing_tail_of_constant_spin
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState}
    (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P))
    (height : PlaneSpinState → Lattice → ℤ)
    (hspin : ∀ s (S : Finset Lattice), s ∈ planeAllPlusEvent S →
      ∃ k : ℤ, k ≠ 0 ∧ ∀ z ∈ S, evenSpin (height s) z = k)
    (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ), n ≤ N →
        ∀ (B : Set ({z : Lattice // EvenFace z ∧ z ∉ crossingEvenFaces x n d} → Bool)),
          MeasurableSet B →
          (P : Measure PlaneSpinState).real
              (exteriorEvenSpinField (crossingEvenFaces x n d) ⁻¹' B ∩
                {s | HasOrderedCrossings (height s) x n d sign (2 * m)}) ≤
            q ^ m * (P : Measure PlaneSpinState).real
              (exteriorEvenSpinField (crossingEvenFaces x n d) ⁻¹' B) := by
  let δ := ((32 : ℝ) ^ (48 * N + 1)^2)⁻¹
  let M := 24 * N + 1
  let q := 1 - δ / (M : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδlt : δ < 1 := by
    apply inv_lt_one_of_one_lt₀
    apply one_lt_pow₀ (by norm_num : (1 : ℝ) < 32)
    positivity
  have hM : (1 : ℝ) ≤ M := by
    exact_mod_cast (show 1 ≤ M by dsimp [M]; omega)
  have hMpos : (0 : ℝ) < M := zero_lt_one.trans_le hM
  have hqpos : 0 < q := by
    dsimp [q]
    apply sub_pos.mpr
    exact (div_le_self hδ.le hM).trans_lt hδlt
  have hqone : q < 1 := by dsimp [q]; linarith [div_pos hδ hMpos]
  refine ⟨q, hqpos, hqone, fun x n d sign m hn B hB => ?_⟩
  let S := crossingEvenFaces x n d
  let E := exteriorEvenSpinField S ⁻¹' B
  let A := {s | HasOrderedCrossings (height s) x n d sign (2 * m)}
  let T := planeAllPlusEvent S
  let μ : Measure PlaneSpinState := P
  change μ.real (E ∩ A) ≤ q ^ m * μ.real E
  by_cases hm₀ : m = 0
  · simp only [hm₀, pow_zero, one_mul]
    exact measureReal_mono inter_subset_left
  by_cases hm : m ≤ 24 * N
  · have hcard : S.card ≤ (48 * N + 1)^2 :=
      (card_crossingEvenFaces_le x n d).trans (Nat.pow_le_pow_left (by omega) 2)
    have hδS : δ ≤ ((32 : ℝ) ^ S.card)⁻¹ := by
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hcard)
    have hT : MeasurableSet T := (isClopen_planeAllPlusEvent S).1.measurableSet
    have hInsert : δ * μ.real E ≤ μ.real (E ∩ T) := by
      refine (mul_le_mul_of_nonneg_right hδS measureReal_nonneg).trans ?_
      simp only [T, planeAllPlusEvent_eq_cell]
      exact inv_pow_mul_le_planePatternCell_inter_exterior_of_tendsto_e8Sequence hφ hP S
        (fun z hz => (mem_crossingEvenFaces.mp hz).1) (fun _ => true) hB
    have hsub : E ∩ A ⊆ E \ T := by
      rintro s ⟨hE, hA⟩
      refine ⟨hE, fun hT => ?_⟩
      obtain ⟨k, hk, hs⟩ := hspin s S hT
      exact not_hasOrderedCrossings_of_constant_evenSpin (by omega) hk hs hA
    have hreal : μ.real (E ∩ A) ≤ (1 - δ) * μ.real E := by
      have hpart := measureReal_inter_add_sdiff (μ := μ) (s := E) hT
      have hmono := measureReal_mono (μ := μ) hsub
      linarith
    have hmM : (m : ℝ) ≤ M := by exact_mod_cast (show m ≤ M by omega)
    have hb := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q by linarith) m
    have hy := mul_le_mul_of_nonneg_right hmM (div_nonneg hδ.le hMpos.le)
    have hbound : 1 - δ ≤ q ^ m := by
      rw [show q - 1 = -(δ / (M : ℝ)) by dsimp [q]; ring] at hb
      rw [mul_neg] at hb
      rw [mul_div_cancel₀ δ hMpos.ne'] at hy
      linarith
    exact hreal.trans (mul_le_mul_of_nonneg_right hbound measureReal_nonneg)
  · have hA : A = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun s hs => ?_
      have hh := HasOrderedCrossings.length_le hs
      omega
    simp only [hA, inter_empty, measureReal_empty]
    exact mul_nonneg (pow_nonneg hqpos.le _) measureReal_nonneg

/-- The two possible initial signs have a uniform exponential crossing tail,
on every bounded width range and against every measurable event of the
exterior even spins. -/
theorem exists_exterior_boundedWidth_crossing_tail
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : ProbabilityMeasure PlaneSpinState}
    (hP : Tendsto (e8Sequence ∘ φ) atTop (𝓝 P)) (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (m : ℕ), n ≤ N →
        ∀ (B : Set ({z : Lattice // EvenFace z ∧ z ∉ crossingEvenFaces x n d} → Bool)),
          MeasurableSet B →
          (P : Measure PlaneSpinState).real
              (exteriorEvenSpinField (crossingEvenFaces x n d) ⁻¹' B ∩
                {s | HasOrderedCrossings (planeHeight s) x n d sign (2 * m)}) ≤
            q ^ m * (P : Measure PlaneSpinState).real
              (exteriorEvenSpinField (crossingEvenFaces x n d) ⁻¹' B) := by
  apply exists_exterior_crossing_tail_of_constant_spin hφ hP
  intro s S hS
  refine ⟨1, one_ne_zero, fun z hz => ?_⟩
  rw [evenSpin_eq_if_planeSpin, show planeSpin s z = true from hS z hz, if_pos rfl]


private theorem normalizedSpin_constant_of_planeAllPlus (s : PlaneSpinState)
    (S : Finset Lattice) (hS : s ∈ planeAllPlusEvent S) :
    ∃ k : ℤ, k ≠ 0 ∧ ∀ z ∈ S, evenSpin (normalizedHeight s.1) z = k := by
  obtain ⟨ω, g⟩ := s
  cases g
  · refine ⟨1, one_ne_zero, fun z hz => ?_⟩
    have hh : planeHeight (ω, false) = normalizedHeight ω := by
      funext z
      simp [planeHeight]
    rw [← hh, evenSpin_eq_if_planeSpin,
      show planeSpin (ω, false) z = true from hS z hz, if_pos rfl]
  · refine ⟨-1, by norm_num, fun z hz => ?_⟩
    have hh : planeHeight (ω, true) = (fun z => normalizedHeight ω z + 2) := rfl
    have hp : evenSpin (planeHeight (ω, true)) z = 1 := by
      rw [evenSpin_eq_if_planeSpin, show planeSpin (ω, true) z = true from hS z hz, if_pos rfl]
    rw [hh, evenSpin_add_two] at hp
    change evenSpin (normalizedHeight ω) z = -1
    omega

/-- On the square-ice arrow marginal, every real rectangle of bounded width
and aspect ratio at most 48 has the stated exponential crossing tail,
with prefactor one. -/
theorem exists_rectangularLimit_boundedWidth_crossing_tail
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (d : Fin 4) (a b w ℓ : ℝ), 1 ≤ w → w ≤ N →
      ℓ ≤ 48 * w → ∀ m : ℕ,
        (H.law : Measure Environment)
            {ω | 2 * m ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ} ≤
          ENNReal.ofReal (q ^ m) := by
  let P := planeSpinLaw H.law
  have hP : Tendsto (e8Sequence ∘ id) atTop (𝓝 P) := by
    simpa only [Function.comp_id] using tendsto_e8Sequence_planeSpinLaw H U
  obtain ⟨q, hq, hqone, htail⟩ :=
    exists_exterior_crossing_tail_of_constant_spin tendsto_id hP
      (fun s => normalizedHeight s.1) normalizedSpin_constant_of_planeAllPlus N
  refine ⟨q, hq, hqone, fun d a b w ℓ hw hwN hℓ m => ?_⟩
  let A := {ω : Environment | 2 * m ≤ realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ}
  have hproj : (P : Measure PlaneSpinState) (Prod.fst ⁻¹' A) = (H.law : Measure Environment) A := by
    change (H.law : Measure Environment).prod (uniformGauge : Measure Bool) (Prod.fst ⁻¹' A) = _
    have hprod : Prod.fst ⁻¹' A = A ×ˢ (univ : Set Bool) := by
      ext s
      simp
    rw [hprod, Measure.prod_prod, measure_univ, mul_one]
  change (H.law : Measure Environment) A ≤ _
  rw [← hproj]
  let n := ⌊w⌋₊
  let x := rectangleComparisonCenter d a b w
  have hn : n ≤ N := by
    simpa [n] using Nat.floor_mono hwN
  have hsubset : Prod.fst ⁻¹' A ⊆
      {s : PlaneSpinState | HasOrderedCrossings (normalizedHeight s.1) x n d 1 (2 * m)} := by
    intro s hs
    exact hasOrderedCrossings_of_realRectangle (zero_le_one.trans hw) hℓ
      ((le_realOrderedCrossingCount_iff _ _ (zero_le_one.trans hw) hℓ m).mp hs)
  have hprob : (P : Measure PlaneSpinState).real
      {s | HasOrderedCrossings (normalizedHeight s.1) x n d 1 (2 * m)} ≤ q ^ m := by
    simpa using htail x n d 1 m hn Set.univ MeasurableSet.univ
  have h := (measureReal_mono (μ := (P : Measure PlaneSpinState)) hsubset).trans hprob
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h

end

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
