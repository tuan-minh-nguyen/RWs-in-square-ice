import SquareIce.Analysis.FiniteCell.CellChangedCutoffComparison
import SquareIce.Analysis.FiniteCell.CellCutoffMoment

/-!
# The simultaneous good event for a change of cutoff

Constructs the manuscript's good event on a finite family of aligned
changed-cell fields. The old mean matrix `overline B` stays distinct from the
identity. The global regularized-height cap, trace, residual `e_V`, and finite
field count are retained. Probability uses moment Markov bounds, not a
ready-made probability premise.
-/

open scoped BigOperators Matrix Matrix.Norms.L2Operator InnerProduct ENNReal
open Finset MeasureTheory
open SquareIce SquareIce.FiniteCell SquareIce.FiniteCell.Perturbation
open SquareIce.CellGrid SquareIce.CellGrid.Rect

namespace SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent

open SquareIce.FiniteCell.ShortInterval
open SquareIce.FiniteCell.ShortInterval.ChangedCellTileData

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {Ω ι : Type*} [MeasurableSpace Ω]
variable {N r : ℕ} {hN : 0 < N} {hr : 0 < r}

/-- `overline B = diag((1+d/2)I₂,I₂)` in canonical datum coordinates. -/
noncomputable def celnewMeanMatrix (d : ℝ) : Mat :=
  Matrix.diagonal ![1 + d / 2, 1 + d / 2, 1, 1]

lemma celnewMeanMatrix_sub_one (d : ℝ) :
    celnewMeanMatrix d - 1 = Matrix.diagonal ![d / 2, d / 2, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [celnewMeanMatrix]

lemma celnewMeanMatrix_norm_sub_one_le {d : ℝ} (hd : 0 ≤ d) :
    ‖celnewMeanMatrix d - 1‖ ≤ d / 2 := by
  rw [celnewMeanMatrix_sub_one, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ d / 2)).2
  intro i
  fin_cases i <;> simp [abs_of_nonneg hd] <;> positivity

@[simp] lemma celnewMeanMatrix_trace (d : ℝ) :
    (celnewMeanMatrix d).trace = 4 + d := by
  simp [celnewMeanMatrix, Matrix.trace_diagonal, Fin.sum_univ_four]
  ring

/-- One whole-region height cap and, at every fine cell, the manuscript's
`1/4` caps for `S_V-overline B` and `e_V`. Domination by `H` is supplied
separately in the matrix comparison below. -/
def celnewGoodEvent [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (B : Mat) (Hcap : ℝ) : Set Ω :=
  {ω | H ω ≤ Hcap ∧ ∀ i,
    ‖(Z i ω).oldAverage ν hν t - B‖ ≤ 1 / 4 ∧
      (Z i ω).residualError (s := s) hν t ≤ 1 / 4}

/-- The global height tail and the two per-cell tails used in the union bound. -/
def celnewBadEvents [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (B : Mat) (Hcap : ℝ) : Set Ω :=
  {ω | Hcap < H ω} ∪ ⋃ i,
    ({ω | 1 / 4 < ‖(Z i ω).oldAverage ν hν t - B‖} ∪
      {ω | 1 / 4 < (Z i ω).residualError (s := s) hν t})

omit [MeasurableSpace Ω] in
lemma celnewGoodEvent_compl [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (B : Mat) (Hcap : ℝ) :
    (celnewGoodEvent (s := s) Z H ν hν t B Hcap)ᶜ =
      celnewBadEvents (s := s) Z H ν hν t B Hcap := by
  ext ω
  simp only [celnewGoodEvent, celnewBadEvents, Set.mem_compl_iff,
    Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
  constructor
  · intro h
    by_cases hH : H ω ≤ Hcap
    · have hi : ∃ i, ¬(‖(Z i ω).oldAverage ν hν t - B‖ ≤ 1 / 4 ∧
          (Z i ω).residualError (s := s) hν t ≤ 1 / 4) := by
        by_contra hn
        apply h
        refine ⟨hH, ?_⟩
        intro i
        by_contra hi
        exact hn ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hi
      by_cases hA : ‖(Z i ω).oldAverage ν hν t - B‖ ≤ 1 / 4
      · have hE : 1 / 4 < (Z i ω).residualError (s := s) hν t :=
          lt_of_not_ge (fun hE => hi ⟨hA, hE⟩)
        exact Or.inr ⟨i, Or.inr hE⟩
      · exact Or.inr ⟨i, Or.inl (lt_of_not_ge hA)⟩
    · exact Or.inl (lt_of_not_ge hH)
  · intro h hgood
    rcases h with hH | ⟨i, hi⟩
    · exact (not_le_of_gt hH) hgood.1
    · rcases hi with hi | hi
      · exact (not_le_of_gt hi) (hgood.2 i).1
      · exact (not_le_of_gt hi) (hgood.2 i).2

lemma measurableSet_celnewGoodEvent [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (ν : ℝ) (hν : 0 < ν) (t : ℝ) (B : Mat) (Hcap : ℝ)
    (hH : Measurable H)
    (hA : ∀ i, Measurable (fun ω => ‖(Z i ω).oldAverage ν hν t - B‖))
    (hE : ∀ i, Measurable (fun ω => (Z i ω).residualError (s := s) hν t)) :
    MeasurableSet (celnewGoodEvent (s := s) Z H ν hν t B Hcap) := by
  have hm : MeasurableSet ({ω | H ω ≤ Hcap} ∩ ⋂ i,
      {ω | ‖(Z i ω).oldAverage ν hν t - B‖ ≤ 1 / 4 ∧
        (Z i ω).residualError (s := s) hν t ≤ 1 / 4}) := by
    apply MeasurableSet.inter (measurableSet_le hH measurable_const)
    apply MeasurableSet.iInter
    intro i
    exact (measurableSet_le (hA i) measurable_const).inter
      (measurableSet_le (hE i) measurable_const)
  convert hm using 1
  ext ω
  simp [celnewGoodEvent]

/-- Every diagonal entry is bounded by the genuine L2 operator norm. -/
lemma abs_diagonal_le_l2_norm (A : Mat) (i : Fin 4) : |A i i| ≤ ‖A‖ := by
  let x : Euc4 := EuclideanSpace.single i (1 : ℝ)
  have h := abs_dotProduct_mulVec_le_l2 A x x
  have hx : ‖x‖ = 1 := by simp [x]
  have hdot : star x ⬝ᵥ (A *ᵥ x) = A i i := by
    simp [x, dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [hdot, hx, mul_one, mul_one] at h
  exact h

lemma abs_trace_le_four_mul_l2_norm (A : Mat) : |A.trace| ≤ 4 * ‖A‖ := by
  calc
    |A.trace| = |∑ i : Fin 4, A i i| := rfl
    _ ≤ ∑ i : Fin 4, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4, ‖A‖ := Finset.sum_le_sum (fun i _ => abs_diagonal_le_l2_norm A i)
    _ = 4 * ‖A‖ := by simp

omit [MeasurableSpace Ω] in
/-- On the good event the exact changed-cutoff upper comparison is below
`4 I`. The trace budget is derived from `S_V-overline B`. -/
theorem normalizedCellMatrix4_le_four_of_mem_good [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    {ν : ℝ} (hν : 0 < ν) (hs : 0 < s) {t : ℝ}
    (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹) {d Hcap : ℝ}
    (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hscale : Hcap / s + Hcap ^ 2 / s ^ 2 ≤ 1 / 1000)
    (hHdom : ∀ ω i, (Z i ω).cutoffHeight ≤ H ω)
    {ω : Ω} (hω : ω ∈ celnewGoodEvent (s := s) Z H ν hν t (celnewMeanMatrix d) Hcap)
    (i : ι) :
    ((4 : Mat) - normalizedCellMatrix4 (largeSquare N r hN hr)
      (Z i ω).newField ν hν t).PosSemidef := by
  let D := Z i ω
  let S := D.oldAverage ν hν t
  let B := celnewMeanMatrix d
  have hcap : ‖S - B‖ ≤ 1 / 4 := (hω.2 i).1
  have hres : D.residualError (s := s) hν t ≤ 1 / 4 := (hω.2 i).2
  have hlocal : D.cutoffHeight ≤ Hcap := (hHdom ω i).trans hω.1
  have hH0 : 0 ≤ D.cutoffHeight := D.cutoffHeight_nonneg
  have hcap0 : 0 ≤ Hcap := hH0.trans hlocal
  have hratio : D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2 ≤ 1 / 1000 := by
    calc
      _ ≤ Hcap / s + Hcap ^ 2 / s ^ 2 := by gcongr
      _ ≤ _ := hscale
  have hBnorm : ‖B - 1‖ ≤ d / 2 := celnewMeanMatrix_norm_sub_one_le hd0
  have hSone : ‖S - 1‖ ≤ 3 / 8 := by
    calc
      ‖S - 1‖ = ‖(S - B) + (B - 1)‖ := by congr 1; abel
      _ ≤ ‖S - B‖ + ‖B - 1‖ := norm_add_le _ _
      _ ≤ 1 / 4 + d / 2 := add_le_add hcap hBnorm
      _ ≤ 3 / 8 := by linarith
  have hBtrace : B.trace = 4 + d := celnewMeanMatrix_trace d
  have htraceDiff : S.trace - B.trace ≤ 1 := by
    have ht := abs_trace_le_four_mul_l2_norm (S - B)
    rw [Matrix.trace_sub] at ht
    have habs := (abs_le).mp ht
    have hmul : 4 * ‖S - B‖ ≤ 1 := by linarith
    linarith [habs.1, habs.2]
  have hSnonneg : 0 ≤ S.trace := (D.oldAverage_posSemidef ν hν t).trace_nonneg
  have hStrace : S.trace ≤ 21 / 4 := by rw [hBtrace] at htraceDiff; linarith
  have hgauge : 24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
      S.trace ≤ 1 / 4 := by
    have hcoef0 : 0 ≤ D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2 := by positivity
    calc
      24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) * S.trace ≤
          (24 : ℝ) * (1 / 1000) * (21 / 4) := by gcongr
      _ ≤ (1 : ℝ) / 4 := by norm_num
  have hdef : D.changedCellDefect (s := s) hν t ≤ 1 := by
    unfold ChangedCellTileData.changedCellDefect
    change ‖S - 1‖ + 24 * (D.cutoffHeight / s + D.cutoffHeight ^ 2 / s ^ 2) *
      S.trace + D.residualError (s := s) hν t ≤ 1
    linarith
  apply posSemidef_sub_of_dotProduct_le
    (normalizedCellMatrix4_isSymm _ _ _ _ _) (by
      apply Matrix.IsSymm.ext
      intro i j
      by_cases hij : i = j
      · subst j
        rfl
      · simp [Matrix.ofNat_apply, hij, Ne.symm hij])
  intro x
  have hu := D.changedCell_upper_dot hν hs ht hts x
  change star x ⬝ᵥ (normalizedCellMatrix4 (largeSquare N r hN hr)
    D.newField ν hν t *ᵥ x) ≤ _ at hu
  calc
    _ ≤ (1 + D.changedCellDefect (s := s) hν t) * (star x ⬝ᵥ x) := hu
    _ ≤ 4 * (star x ⬝ᵥ x) := by
      apply mul_le_mul_of_nonneg_right _ (dotProduct_star_self_nonneg _)
      linarith
    _ = star x ⬝ᵥ ((4 : Mat) *ᵥ x) := by simp

private theorem integral_mul_le_sqrt_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G : Ω → ℝ} (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hF₀ : ∀ a, 0 ≤ F a) (hG₀ : ∀ a, 0 ≤ G a) :
    (∫ a, F a * G a ∂μ) ≤ Real.sqrt (∫ a, F a ^ 2 ∂μ) * Real.sqrt (∫ a, G a ^ 2 ∂μ) := by
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using integral_mul_le_Lp_mul_Lq_of_nonneg hp
    (ae_of_all _ hF₀) (ae_of_all _ hG₀)
    (by simpa only [ENNReal.ofReal_ofNat] using hF)
    (by simpa only [ENNReal.ofReal_ofNat] using hG)

private theorem integral_mul_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F G U : Ω → ℝ} (hF : MemLp F 8 μ) (hG : MemLp G 8 μ) (hU : MemLp U 4 μ) :
    Integrable (fun a => (F a * G a * U a) ^ 2) μ ∧
      (∫ a, (F a * G a * U a) ^ 2 ∂μ) ≤
        Real.sqrt (Real.sqrt (∫ a, F a ^ 8 ∂μ) * Real.sqrt (∫ a, G a ^ 8 ∂μ)) *
          Real.sqrt (∫ a, U a ^ 4 ∂μ) := by
  have hnorm₈ (x : ℝ) : ‖x‖ ^ 8 = x ^ 8 := by
    rw [← norm_pow, Real.norm_of_nonneg (by positivity)]
  have hnorm₄ (x : ℝ) : ‖x‖ ^ 4 = x ^ 4 := by
    rw [← norm_pow, Real.norm_of_nonneg (by positivity)]
  have h₄ {X : Ω → ℝ} (hX : MemLp X 8 μ) : MemLp (fun a => X a ^ 4) 2 μ := by
    have hm : AEStronglyMeasurable (fun a => X a ^ 4) μ := hX.aestronglyMeasurable.pow 4
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [← pow_mul, hnorm₈] using hX.integrable_norm_pow (by decide : (8 : ℕ) ≠ 0)
  have hF₄ := h₄ hF
  have hG₄ := h₄ hG
  have hU₂ : MemLp (fun a => U a ^ 2) 2 μ := by
    have hm : AEStronglyMeasurable (fun a => U a ^ 2) μ := hU.aestronglyMeasurable.pow 2
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [← pow_mul, hnorm₄] using hU.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hFG₂ : MemLp (fun a => (F a * G a) ^ 2) 2 μ := by
    have hm : AEStronglyMeasurable (fun a => (F a * G a) ^ 2) μ :=
      (hF.aestronglyMeasurable.mul hG.aestronglyMeasurable).pow 2
    apply (memLp_two_iff_integrable_sq hm).mpr
    have hi : Integrable (fun a => F a ^ 4 * G a ^ 4) μ := hF₄.integrable_mul hG₄
    simpa only [← pow_mul, mul_pow] using hi
  have hi : Integrable (fun a => (F a * G a) ^ 2 * U a ^ 2) μ := hFG₂.integrable_mul hU₂
  refine ⟨by simpa only [mul_pow] using hi, ?_⟩
  have hcs₁ := integral_mul_le_sqrt_moments hF₄ hG₄
    (fun a => by positivity) (fun a => by positivity)
  have hcs₂ := integral_mul_le_sqrt_moments hFG₂ hU₂
    (fun a => sq_nonneg _) (fun a => sq_nonneg _)
  simp only [← pow_mul] at hcs₁ hcs₂
  have hcs₃ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hcs₁) (Real.sqrt_nonneg (∫ a, U a ^ 4 ∂μ))
  exact (by simpa only [mul_pow] using hcs₂.trans (by simpa only [mul_pow] using hcs₃))

/-- The residual second moment is controlled by the tile oscillations, the
maximum centre value and the old matrices. The integration over tiles
uses weights summing to one. -/
theorem integral_residualError_sq_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : Ω → ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν) (t : ℝ)
    {A B C : ℝ} :
    let F (q : Fin N × Fin N) (b : Ω) :=
      (Z b).oscillation q / ν + (Z b).oscillation q ^ 2 / ν ^ 2
    let G (b : Ω) := 1 + (Z b).cutoffHeight ^ 2 / s ^ 2
    let U (q : Fin N × Fin N) (b : Ω) := ‖(Z b).oldMatrix ν hν t q‖
    (∀ q, MemLp (F q) 8 μ) → MemLp G 8 μ → (∀ q, MemLp (U q) 4 μ) →
    (∀ q, (∫ b, F q b ^ 8 ∂μ) ≤ A) → (∫ b, G b ^ 8 ∂μ) ≤ B →
    (∀ q, (∫ b, U q b ^ 4 ∂μ) ≤ C) →
    (∫ b, (Z b).residualError (s := s) hν t ^ 2 ∂μ) ≤
      24 ^ 2 * (Real.sqrt (Real.sqrt A * Real.sqrt B) * Real.sqrt C) := by
  intro F G U hF hG hU hA hB hC
  let V (q : Fin N × Fin N) (b : Ω) := F q b * G b * U q b
  let w := tileMass N r hN hr
  have hw : 0 ≤ w := tileMass_nonneg N r hN hr
  have hs : ∑ _q : Fin N × Fin N, w = 1 := Grid.sum_tileMass N r hN hr
  have hq (q : Fin N × Fin N) := integral_mul_mul_sq_le (hF q) hG (hU q)
  have hpoint (b : Ω) : (Z b).residualError (s := s) hν t ^ 2 ≤
      24 ^ 2 * ∑ q : Fin N × Fin N, w * V q b ^ 2 := by
    have hx : (Z b).residualError (s := s) hν t =
        24 * ∑ q : Fin N × Fin N, w * V q b := by
      simp only [w, V, F, G, U, ChangedCellTileData.residualError, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hx, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa only [smul_eq_mul] using
      (Even.convexOn_pow (𝕜 := ℝ) (show Even (2 : ℕ) by decide)).map_sum_le
        (w := fun _ : Fin N × Fin N => w) (t := Finset.univ) (p := fun q => V q b)
        (fun _ _ => hw) hs (fun _ _ => Set.mem_univ _)
  calc
    _ ≤ ∫ b, 24 ^ 2 * ∑ q : Fin N × Fin N, w * V q b ^ 2 ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        ((integrable_finsetSum _ fun q _ => (hq q).1.const_mul w).const_mul _)
        (ae_of_all _ hpoint)
    _ = 24 ^ 2 * ∑ q : Fin N × Fin N, w * (∫ b, V q b ^ 2 ∂μ) := by
      rw [integral_const_mul, integral_finsetSum _ (fun q _ => (hq q).1.const_mul w)]
      simp only [integral_const_mul, V]
    _ ≤ 24 ^ 2 * ∑ _q : Fin N × Fin N, w *
        (Real.sqrt (Real.sqrt A * Real.sqrt B) * Real.sqrt C) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro q _
      refine mul_le_mul_of_nonneg_left ((hq q).2.trans ?_) hw
      exact mul_le_mul
        (Real.sqrt_le_sqrt (mul_le_mul (Real.sqrt_le_sqrt (hA q)) (Real.sqrt_le_sqrt hB)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (Real.sqrt_le_sqrt (hC q)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]


/-- The eighth moments of the two scalar factors and the fourth moment of
the old matrix give the residual second-moment bound at the short scales. -/
theorem integral_residualError_sq_le_inv_pow_198
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : Ω → ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 0 < ν)
    (hs : 0 < s) (t : ℝ) {A B C : ℝ} (hA₀ : 0 ≤ A) (hC₀ : 0 ≤ C) :
    let F (q : Fin N × Fin N) (b : Ω) :=
      (Z b).oscillation q / ν + (Z b).oscillation q ^ 2 / ν ^ 2
    let G (b : Ω) := 1 + (Z b).cutoffHeight ^ 2 / s ^ 2
    let U (q : Fin N × Fin N) (b : Ω) := ‖(Z b).oldMatrix ν hν t q‖
    (∀ q, MemLp (F q) 8 μ) → MemLp G 8 μ → (∀ q, MemLp (U q) 4 μ) →
    (∀ q, (∫ b, F q b ^ 8 ∂μ) ≤ A * s⁻¹ ^ 800) → (∫ b, G b ^ 8 ∂μ) ≤ B →
    (∀ q, (∫ b, U q b ^ 4 ∂μ) ≤ C * s ^ 4) →
    (∫ b, (Z b).residualError (s := s) hν t ^ 2 ∂μ) ≤
      24 ^ 2 * (Real.sqrt (Real.sqrt A * Real.sqrt B) * Real.sqrt C) * s⁻¹ ^ 198 := by
  intro F G U hF hG hU hA hB hC
  have h := integral_residualError_sq_le (s := s) μ Z hν t hF hG hU hA hB hC
  have hFscale : Real.sqrt (A * s⁻¹ ^ 800) = Real.sqrt A * s⁻¹ ^ 400 := by
    rw [Real.sqrt_mul hA₀, show (800 : ℕ) = 400 * 2 by decide, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hGscale : Real.sqrt (Real.sqrt A * s⁻¹ ^ 400 * Real.sqrt B) =
      Real.sqrt (Real.sqrt A * Real.sqrt B) * s⁻¹ ^ 200 := by
    rw [show Real.sqrt A * s⁻¹ ^ 400 * Real.sqrt B =
        (Real.sqrt A * Real.sqrt B) * s⁻¹ ^ 400 by ring,
      Real.sqrt_mul (by positivity), show (400 : ℕ) = 200 * 2 by decide, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hUscale : Real.sqrt (C * s ^ 4) = Real.sqrt C * s ^ 2 := by
    rw [Real.sqrt_mul hC₀, show (4 : ℕ) = 2 * 2 by decide, pow_mul,
      Real.sqrt_sq (by positivity)]
  have hscale : s⁻¹ ^ 200 * s ^ 2 = s⁻¹ ^ 198 := by
    rw [show (200 : ℕ) = 198 + 2 by decide, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ hs.ne',
      one_pow, mul_one]
  refine h.trans_eq ?_
  rw [hFscale, hGscale, hUscale]
  calc
    _ = 24 ^ 2 * (Real.sqrt (Real.sqrt A * Real.sqrt B) * Real.sqrt C) *
        (s⁻¹ ^ 200 * s ^ 2) := by ring
    _ = _ := by rw [hscale]

/-- The cutoff oscillation and height moments give the residual bound
for the weighted average over the tiles. -/
theorem integral_residualError_sq_le_of_cutoff_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N r : ℕ} {hN : 0 < N} {hr : 0 < r}
    (Z : Ω → ChangedCellTileData N r hN hr) {ν s : ℝ} (hν : 1 ≤ ν) (hs : 1 ≤ s) (t : ℝ)
    {A B C : ℝ} (hA₀ : 0 ≤ A) (hC₀ : 0 ≤ C) :
    let δ (q : Fin N × Fin N) (b : Ω) := (Z b).oscillation q
    let H (b : Ω) := (Z b).cutoffHeight
    let U (q : Fin N × Fin N) (b : Ω) := ‖(Z b).oldMatrix ν (by linarith) t q‖
    (∀ q, MemLp (δ q) 16 μ) → MemLp H 16 μ → (∀ q, MemLp (U q) 4 μ) →
    (∀ q, (∫ b, δ q b ^ 8 ∂μ) ≤ A * s⁻¹ ^ 800) →
    (∀ q, (∫ b, δ q b ^ 16 ∂μ) ≤ A * s⁻¹ ^ 1600) →
    (∫ b, H b ^ 16 ∂μ) ≤ B * s ^ 16 →
    (∀ q, (∫ b, U q b ^ 4 ∂μ) ≤ C * s ^ 4) →
    (∫ b, (Z b).residualError (s := s) (by linarith : 0 < ν) t ^ 2 ∂μ) ≤
      24 ^ 2 * (Real.sqrt (Real.sqrt (256 * A) * Real.sqrt (128 * (1 + B))) *
        Real.sqrt C) * s⁻¹ ^ 198 := by
  intro δ H U hδ hH hU hδ₈ hδ₁₆ hH₁₆ hUmom
  have hν₀ : 0 < ν := zero_lt_one.trans_le hν
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  let F (q : Fin N × Fin N) (b : Ω) := δ q b / ν + δ q b ^ 2 / ν ^ 2
  let G (b : Ω) := 1 + H b ^ 2 / s ^ 2
  have hnonnegδ (q : Fin N × Fin N) (b : Ω) : 0 ≤ δ q b := (Z b).oscillation_nonneg q
  have hnonnegF (q : Fin N × Fin N) (b : Ω) : 0 ≤ F q b := by
    dsimp only [F]
    exact add_nonneg (div_nonneg (hnonnegδ q b) hν₀.le) (by positivity)
  have hnonnegG (b : Ω) : 0 ≤ G b := by dsimp only [G]; positivity
  have hδi₈ (q : Fin N × Fin N) : Integrable (fun b => δ q b ^ 8) μ := by
    have h8 := (hδ q).mono_exponent (by norm_num : (8 : ℝ≥0∞) ≤ 16)
    simpa only [Real.norm_of_nonneg (hnonnegδ q _)] using
      h8.integrable_norm_pow (by decide : (8 : ℕ) ≠ 0)
  have hδi₁₆ (q : Fin N × Fin N) : Integrable (fun b => δ q b ^ 16) μ := by
    simpa only [Real.norm_of_nonneg (hnonnegδ q _)] using
      (hδ q).integrable_norm_pow (by decide : (16 : ℕ) ≠ 0)
  have hHi : Integrable (fun b => H b ^ 16) μ := by
    have hH₀ (b : Ω) : 0 ≤ H b := (Z b).cutoffHeight_nonneg
    simpa only [Real.norm_of_nonneg (hH₀ _)] using hH.integrable_norm_pow (by decide : (16 : ℕ) ≠ 0)
  have hFpoint (q : Fin N × Fin N) (b : Ω) : F q b ^ 8 ≤
      128 * (δ q b ^ 8 + δ q b ^ 16) := by
    have hle : F q b ≤ δ q b + δ q b ^ 2 :=
      add_le_add (div_le_self (hnonnegδ q b) hν) (div_le_self (sq_nonneg _) (one_le_pow₀ hν))
    refine (pow_le_pow_left₀ (hnonnegF q b) hle _).trans ?_
    have h := add_pow_le (hnonnegδ q b) (sq_nonneg (δ q b)) 8
    rw [← pow_mul] at h
    norm_num at h
    exact h
  have hGpoint (b : Ω) : G b ^ 8 ≤ 128 * (1 + H b ^ 16 / s ^ 16) := by
    have h := add_pow_le (zero_le_one (α := ℝ))
      (div_nonneg (sq_nonneg (H b)) (sq_nonneg s)) 8
    rw [div_pow, ← pow_mul (H b), ← pow_mul s] at h
    norm_num at h
    exact h
  have hFmeas (q : Fin N × Fin N) : AEStronglyMeasurable (F q) μ := by
    have hm := (hδ q).aemeasurable
    exact ((hm.div_const ν).add ((hm.pow_const 2).div_const _)).aestronglyMeasurable
  have hGmeas : AEStronglyMeasurable G μ :=
    (aemeasurable_const.add ((hH.aemeasurable.pow_const 2).div_const _)).aestronglyMeasurable
  have hFi (q : Fin N × Fin N) : Integrable (fun b => F q b ^ 8) μ :=
    (((hδi₈ q).add (hδi₁₆ q)).const_mul 128).mono'
      ((hFmeas q).pow 8) (ae_of_all _ fun b => by
        rw [Real.norm_of_nonneg (pow_nonneg (hnonnegF q b) _)]
        exact hFpoint q b)
  have hGi : Integrable (fun b => G b ^ 8) μ :=
    ((integrable_const (1 : ℝ)).add (hHi.div_const (s ^ 16))).const_mul 128 |>.mono'
      (hGmeas.pow 8) (ae_of_all _ fun b => by
        rw [Real.norm_of_nonneg (pow_nonneg (hnonnegG b) _)]
        exact hGpoint b)
  have hFLp (q : Fin N × Fin N) : MemLp (F q) 8 μ := by
    apply (integrable_norm_rpow_iff (hFmeas q) (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hnonnegF q _)] using hFi q
  have hGLp : MemLp G 8 μ := by
    apply (integrable_norm_rpow_iff hGmeas (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (hnonnegG _)] using hGi
  have hdec : s⁻¹ ^ 1600 ≤ s⁻¹ ^ 800 := by
    rw [show (1600 : ℕ) = 800 + 800 by decide, pow_add]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hs))
  have hFbudget (q : Fin N × Fin N) : (∫ b, F q b ^ 8 ∂μ) ≤ (256 * A) * s⁻¹ ^ 800 := by
    calc
      _ ≤ ∫ b, 128 * (δ q b ^ 8 + δ q b ^ 16) ∂μ :=
        integral_mono (hFi q) (((hδi₈ q).add (hδi₁₆ q)).const_mul _) (hFpoint q)
      _ = 128 * ((∫ b, δ q b ^ 8 ∂μ) + (∫ b, δ q b ^ 16 ∂μ)) := by
        rw [integral_const_mul, integral_add (hδi₈ q) (hδi₁₆ q)]
      _ ≤ 128 * (A * s⁻¹ ^ 800 + A * s⁻¹ ^ 800) := mul_le_mul_of_nonneg_left
        (add_le_add (hδ₈ q) ((hδ₁₆ q).trans (mul_le_mul_of_nonneg_left hdec hA₀))) (by norm_num)
      _ = _ := by ring
  have hGbudget : (∫ b, G b ^ 8 ∂μ) ≤ 128 * (1 + B) := by
    calc
      _ ≤ ∫ b, 128 * (1 + H b ^ 16 / s ^ 16) ∂μ :=
        integral_mono hGi (((integrable_const 1).add (hHi.div_const _)).const_mul _) hGpoint
      _ = 128 * (1 + (∫ b, H b ^ 16 ∂μ) / s ^ 16) := by
        rw [integral_const_mul, integral_add (integrable_const 1) (hHi.div_const _), integral_div]
        simp
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ((div_le_iff₀ (pow_pos hs₀ _)).mpr hH₁₆))
          (by norm_num)
  exact integral_residualError_sq_le_inv_pow_198 μ Z hν₀ hs₀ t
    (by positivity) hC₀ hFLp hGLp hU hFbudget hGbudget hUmom

/-- Markov's inequality at a fourth moment, strict-threshold real-measure form. -/
lemma measureReal_gt_le_integral_fourth {f : Ω → ℝ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable (fun ω => f ω ^ 4) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x < f ω} ≤ (∫ ω, f ω ^ 4 ∂μ) / x ^ 4 := by
  have hsubset : {ω | x < f ω} ⊆ {ω | x ^ 4 ≤ f ω ^ 4} := by
    intro ω hω
    exact (pow_le_pow_left₀ hx.le hω.le 4)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => f ω ^ 4)
    (ae_of_all _ fun ω => pow_nonneg (hf0 ω) 4) hf (x ^ 4)
  have hmain : x ^ 4 * μ.real {ω | x < f ω} ≤ ∫ ω, f ω ^ 4 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (pow_nonneg hx.le 4)).trans hmark
  apply (le_div_iff₀ (pow_pos hx 4)).2
  nlinarith

/-- Markov's inequality at a second moment, strict-threshold real-measure form. -/
lemma measureReal_gt_le_integral_sq {f : Ω → ℝ} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hf0 : ∀ ω, 0 ≤ f ω)
    (hf : Integrable (fun ω => f ω ^ 2) μ) {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x < f ω} ≤ (∫ ω, f ω ^ 2 ∂μ) / x ^ 2 := by
  have hsubset : {ω | x < f ω} ⊆ {ω | x ^ 2 ≤ f ω ^ 2} := by
    intro ω hω
    exact (pow_le_pow_left₀ hx.le hω.le 2)
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => f ω ^ 2)
    (ae_of_all _ fun ω => pow_nonneg (hf0 ω) 2) hf (x ^ 2)
  have hmain : x ^ 2 * μ.real {ω | x < f ω} ≤ ∫ ω, f ω ^ 2 ∂μ :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsubset) (pow_nonneg hx.le 2)).trans hmark
  apply (le_div_iff₀ (pow_pos hx 2)).2
  nlinarith

/-- Exact finite-family union bound followed by the two moment estimates. -/
theorem measureReal_good_compl_le_union_budget [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν : 0 < ν) (hs : 0 < s) (t : ℝ) (B : Mat)
    {Hcap c CH CA CE : ℝ}
    (hHtail : μ.real {ω | Hcap < H ω} ≤
      CH * Real.exp (-c * (Real.log s) ^ 2))
    (hAint : ∀ i, Integrable (fun ω => ‖(Z i ω).oldAverage ν hν t - B‖ ^ 4) μ)
    (hAmom : ∀ i, (∫ ω, ‖(Z i ω).oldAverage ν hν t - B‖ ^ 4 ∂μ) ≤
      CA * s⁻¹ ^ 400)
    (hEint : ∀ i, Integrable (fun ω => (Z i ω).residualError (s := s) hν t ^ 2) μ)
    (hEmom : ∀ i, (∫ ω, (Z i ω).residualError (s := s) hν t ^ 2 ∂μ) ≤
      CE * s⁻¹ ^ 198) :
    μ.real (celnewGoodEvent (s := s) Z H ν hν t B Hcap)ᶜ ≤
      CH * Real.exp (-c * (Real.log s) ^ 2) +
        (Fintype.card ι : ℝ) * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) := by
  rw [celnewGoodEvent_compl (s := s) Z H ν hν t B Hcap]
  have hA (i : ι) : μ.real {ω | 1 / 4 < ‖(Z i ω).oldAverage ν hν t - B‖} ≤
      256 * CA * s⁻¹ ^ 400 := by
    have hm := measureReal_gt_le_integral_fourth μ
      (fun ω => norm_nonneg _) (hAint i) (by norm_num : (0 : ℝ) < 1 / 4)
    calc
      _ ≤ (∫ ω, ‖(Z i ω).oldAverage ν hν t - B‖ ^ 4 ∂μ) / (1 / 4) ^ 4 := hm
      _ ≤ (CA * s⁻¹ ^ 400) / (1 / 4) ^ 4 :=
        div_le_div_of_nonneg_right (hAmom i) (by positivity)
      _ = 256 * CA * s⁻¹ ^ 400 := by ring
  have hE (i : ι) : μ.real {ω | 1 / 4 < (Z i ω).residualError (s := s) hν t} ≤
      16 * CE * s⁻¹ ^ 198 := by
    have hm := measureReal_gt_le_integral_sq μ
      (fun ω => (Z i ω).residualError_nonneg hν hs t) (hEint i)
      (by norm_num : (0 : ℝ) < 1 / 4)
    calc
      _ ≤ (∫ ω, (Z i ω).residualError (s := s) hν t ^ 2 ∂μ) / (1 / 4) ^ 2 := hm
      _ ≤ (CE * s⁻¹ ^ 198) / (1 / 4) ^ 2 :=
        div_le_div_of_nonneg_right (hEmom i) (by positivity)
      _ = 16 * CE * s⁻¹ ^ 198 := by ring
  calc
    μ.real (celnewBadEvents (s := s) Z H ν hν t B Hcap) ≤
        μ.real {ω | Hcap < H ω} +
          ∑ i : ι, μ.real
            ({ω | 1 / 4 < ‖(Z i ω).oldAverage ν hν t - B‖} ∪
              {ω | 1 / 4 < (Z i ω).residualError (s := s) hν t}) := by
      exact (measureReal_union_le _ _).trans
        (add_le_add (le_refl _) (measureReal_iUnion_fintype_le _))
    _ ≤ μ.real {ω | Hcap < H ω} +
          ∑ i : ι, (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) := by
      apply add_le_add (le_refl _)
      apply Finset.sum_le_sum
      intro i _hi
      exact (measureReal_union_le _ _).trans (add_le_add (hA i) (hE i))
    _ = μ.real {ω | Hcap < H ω} +
          (Fintype.card ι : ℝ) * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) := by
      simp [mul_add]
    _ ≤ _ := add_le_add hHtail (le_refl _)

/-- The logarithmic exponential tail is absorbed once `58 ≤ c log s`. -/
lemma exp_neg_log_sq_le_inv_pow_fifty_eight {s c : ℝ}
    (hs : 1 ≤ s) (hc : 58 ≤ c * Real.log s) :
    Real.exp (-c * (Real.log s) ^ 2) ≤ s⁻¹ ^ 58 := by
  have hs0 : 0 < s := by linarith
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg hs
  have hexp : Real.exp (-c * (Real.log s) ^ 2) ≤ Real.exp (-58 * Real.log s) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hlog0 (sub_nonneg.mpr hc)]
  have hnat : -58 * Real.log s = (58 : ℕ) * (-Real.log s) := by norm_num
  calc
    _ ≤ Real.exp (-58 * Real.log s) := hexp
    _ = (Real.exp (-Real.log s)) ^ 58 := by rw [hnat, Real.exp_nat_mul]
    _ = s⁻¹ ^ 58 := by rw [Real.exp_neg, Real.exp_log hs0]

/-- Retains `s^46` and exponents 400 and 198 before the final absorption. -/
lemma union_budget_le_const_inv_pow_twelve {s c CH CA CE K : ℝ}
    (hs : 1 ≤ s) (hCH : 0 ≤ CH) (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 0 ≤ K)
    (hc : 58 ≤ c * Real.log s) :
    CH * Real.exp (-c * (Real.log s) ^ 2) +
        K * s ^ 46 * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) ≤
      (CH + K * (256 * CA + 16 * CE)) * s⁻¹ ^ 12 := by
  have hs0 : 0 < s := by linarith
  have hu0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hs0.le
  have hu1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  have h58 : Real.exp (-c * (Real.log s) ^ 2) ≤ s⁻¹ ^ 58 :=
    exp_neg_log_sq_le_inv_pow_fifty_eight hs hc
  have h58_12 : s⁻¹ ^ 58 ≤ s⁻¹ ^ 12 := pow_le_pow_of_le_one hu0 hu1 (by omega)
  have h400 : s⁻¹ ^ 400 ≤ s⁻¹ ^ 58 := pow_le_pow_of_le_one hu0 hu1 (by omega)
  have h198 : s⁻¹ ^ 198 ≤ s⁻¹ ^ 58 := pow_le_pow_of_le_one hu0 hu1 (by omega)
  have hid : s ^ 46 * s⁻¹ ^ 58 = s⁻¹ ^ 12 := by
    field_simp [hs0.ne']
  have htail : CH * Real.exp (-c * (Real.log s) ^ 2) ≤ CH * s⁻¹ ^ 12 :=
    (mul_le_mul_of_nonneg_left h58 hCH).trans
      (mul_le_mul_of_nonneg_left h58_12 hCH)
  have hcells : K * s ^ 46 * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) ≤
      K * (256 * CA + 16 * CE) * s⁻¹ ^ 12 := by
    calc
      _ = K * (256 * CA * (s ^ 46 * s⁻¹ ^ 400) +
          16 * CE * (s ^ 46 * s⁻¹ ^ 198)) := by ring
      _ ≤ K * (256 * CA * (s ^ 46 * s⁻¹ ^ 58) +
          16 * CE * (s ^ 46 * s⁻¹ ^ 58)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h400 (pow_nonneg hs0.le 46)) (by positivity)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h198 (pow_nonneg hs0.le 46)) (by positivity)
      _ = _ := by rw [hid]; ring
  exact (add_le_add htail hcells).trans_eq (by ring)

/-- Simultaneous probability from the matrix fourth moment, residual second
moment, and global regularized-height logarithmic tail. -/
theorem measureReal_good_compl_le_const_inv_pow_twelve [Fintype ι] [Nonempty ι]
    {s : ℝ} (Z : ι → Ω → ChangedCellTileData N r hN hr) (H : Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν : ℝ} (hν : 0 < ν) (hs : 1 ≤ s) (t : ℝ) (B : Mat)
    {Hcap c CH CA CE K : ℝ}
    (hCH : 0 ≤ CH) (hCA : 0 ≤ CA) (hCE : 0 ≤ CE) (hK : 0 ≤ K)
    (hcard : (Fintype.card ι : ℝ) ≤ K * s ^ 46)
    (hc : 58 ≤ c * Real.log s)
    (hHtail : μ.real {ω | Hcap < H ω} ≤
      CH * Real.exp (-c * (Real.log s) ^ 2))
    (hAint : ∀ i, Integrable (fun ω => ‖(Z i ω).oldAverage ν hν t - B‖ ^ 4) μ)
    (hAmom : ∀ i, (∫ ω, ‖(Z i ω).oldAverage ν hν t - B‖ ^ 4 ∂μ) ≤
      CA * s⁻¹ ^ 400)
    (hEint : ∀ i, Integrable (fun ω => (Z i ω).residualError (s := s) hν t ^ 2) μ)
    (hEmom : ∀ i, (∫ ω, (Z i ω).residualError (s := s) hν t ^ 2 ∂μ) ≤
      CE * s⁻¹ ^ 198) :
    μ.real (celnewGoodEvent (s := s) Z H ν hν t B Hcap)ᶜ ≤
      (CH + K * (256 * CA + 16 * CE)) * s⁻¹ ^ 12 := by
  have hs0 : 0 < s := by linarith
  have hbudget := measureReal_good_compl_le_union_budget Z H μ hν hs0 t B
    hHtail hAint hAmom hEint hEmom
  have hreplace : (Fintype.card ι : ℝ) * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) ≤
      K * s ^ 46 * (256 * CA * s⁻¹ ^ 400 + 16 * CE * s⁻¹ ^ 198) := by
    apply mul_le_mul_of_nonneg_right hcard
    positivity
  have htotal := hbudget.trans (add_le_add (le_refl _) hreplace)
  exact htotal.trans (union_budget_le_const_inv_pow_twelve hs hCH hCA hCE hK hc)

/-- The normalized second-moment bound for the new finite-cell matrix.
The old average, the shear centres and the residual error use the same
partition of the cell. -/
theorem lpNorm_newMatrix_sub_one_le
    (Z : Ω → ChangedCellTileData N r hN hr) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ν s t d A B C D₀ : ℝ} (hν : 0 < ν) (hs : Real.exp 1 ≤ s) (ht : t ≠ 0)
    (hts : t ^ 2 = s⁻¹) (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD₀ : 0 ≤ D₀) :
    let D ω := ‖(Z ω).oldAverage ν hν t - celnewMeanMatrix d‖
    let H ω := (Z ω).cutoffHeight
    let T ω := ((Z ω).oldAverage ν hν t).trace
    let R ω := (Z ω).residualError (s := s) hν t
    MemLp D 4 μ → MemLp H 8 μ → MemLp T 4 μ → MemLp R 2 μ →
    lpNorm D 4 μ ≤ A / s → lpNorm H 8 μ ≤ B * (Real.log s) ^ 2 →
    lpNorm T 4 μ ≤ C → lpNorm R 2 μ ≤ D₀ / s →
    lpNorm (fun ω => normalizedCellMatrix4 (largeSquare N r hN hr)
      (Z ω).newField ν hν t - 1) 2 μ ≤
      d / 2 + (A + D₀ + 24 * (B + 4 * B ^ 2) * C) * ((Real.log s) ^ 2 / s) := by
  intro D H T R hD hH hT hR hDnorm hHnorm hTnorm hRnorm
  have hs₀ := (Real.exp_pos 1).trans_le hs
  apply lpNorm_changedCutoff_le_logarithmic _ D H T R hs hd hA hB hD₀
    hD hH hT hR hDnorm hHnorm hTnorm hRnorm
  intro ω
  have hold : ‖(Z ω).oldAverage ν hν t - 1‖ ≤ D ω + d / 2 := by
    let S := (Z ω).oldAverage ν hν t
    let M := celnewMeanMatrix d
    calc
      ‖S - 1‖ = ‖(S - M) + (M - 1)‖ := by congr 1; abel
      _ ≤ ‖S - M‖ + ‖M - 1‖ := norm_add_le _ _
      _ ≤ D ω + d / 2 := add_le_add (le_refl _) (celnewMeanMatrix_norm_sub_one_le hd)
  refine ((Z ω).changedCell_normalized_operator_norm_le hν hs₀ ht hts).trans ?_
  unfold changedCellDefect
  exact add_le_add (add_le_add hold (le_refl _)) (le_refl _)

end
end SquareIce.FiniteCell.ShortInterval.CelnewGoodEvent
