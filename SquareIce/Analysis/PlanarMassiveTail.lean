import SquareIce.Analysis.PlanarLongBlockFlux
import SquareIce.Analysis.RealPlanarBandRegularization

/-! # Oscillation of the omitted dyadic intervals in Proposition 6.7

We sum the oscillations in $L^p$ on one fixed cell. At each doubling of the
cutoff we increase the parameter in the one-interval estimate by a factor
$2^{1/a}$. Thus the constant is uniform in the upper cutoff.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

open MeasureTheory Set
open scoped ENNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) (q : Fin N × Fin N)

private theorem planarOscillation_subadditive (D : StationaryModel) (p : ℕ) (hp : 1 ≤ p) {R L T : ℝ}
    (hRL : R ≤ L) (hLT : L ≤ T) {M : ℕ} (hM : T - 2 ≤ (M : ℝ) + 1) :
    let hL := (sub_le_sub_right hLT 2).trans hM
    let A := planarChangedCellTileData hN hr z hRL hL
    let B := planarChangedCellTileData hN hr z hLT hM
    let C := planarChangedCellTileData hN hr z (hRL.trans hLT) hM
    lpNorm (fun b => (C b).oscillation q) (p : ℝ≥0∞) (law D) ≤
      lpNorm (fun b => (A b).oscillation q) (p : ℝ≥0∞) (law D) +
      lpNorm (fun b => (B b).oscillation q) (p : ℝ≥0∞) (law D) := by
  intro hL A B C
  have hA := memLp_planarChangedCell_oscillation hN hr D z q hRL hL p
  have hB := memLp_planarChangedCell_oscillation hN hr D z q hLT hM p
  refine le_trans (lpNorm_mono_real (hA.add hB) ?_) (lpNorm_add_le hA (by exact_mod_cast hp))
  intro b
  rw [Real.norm_eq_abs, abs_of_nonneg ((C b).oscillation_nonneg q)]
  apply Finset.sup'_le
  intro f _
  have he : (C b).increment q f - (C b).shearCentre q =
      ((A b).increment q f - (A b).shearCentre q) +
      ((B b).increment q f - (B b).shearCentre q) := by
    simp only [A, B, C, ChangedCellTileData.increment, ChangedCellTileData.newTile,
      ChangedCellTileData.oldTile, planarChangedCellTileData]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((A b).abs_increment_sub_centre_le_oscillation q f)
    ((B b).abs_increment_sub_centre_le_oscillation q f))

private theorem planarOscillation_same (D : StationaryModel) (p : ℕ) (R : ℝ)
    {M : ℕ} (hM : R - 2 ≤ (M : ℝ) + 1) :
    lpNorm (fun b => (planarChangedCellTileData hN hr z (le_refl R) hM b).oscillation q)
      (p : ℝ≥0∞) (law D) = 0 := by
  have he : (fun b => (planarChangedCellTileData hN hr z (le_refl R) hM b).oscillation q) = 0 := by
    funext b
    refine le_antisymm ?_ (ChangedCellTileData.oscillation_nonneg _ _)
    apply Finset.sup'_le
    intro f _
    simp only [ChangedCellTileData.increment, ChangedCellTileData.newTile,
      ChangedCellTileData.oldTile, planarChangedCellTileData, sub_self, abs_zero, Pi.zero_apply,
      le_refl]
  rw [he, lpNorm_zero]

theorem lpNorm_fourth_pow {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 4 μ) :
    lpNorm f 4 μ ^ 4 = ∫ ω, ‖f ω‖ ^ 4 ∂μ := by
  rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← Lp.norm_toLp f hf,
    SquareIce.Analysis.norm_Lp_pow_eq_integral (by decide : 0 < 4)]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun x => ‖x‖ ^ 4))

/-- We control the omitted stream up to any higher dyadic cutoff by a
single bound on its oscillation, with no condition on the number of levels. -/
theorem exists_lpNorm_planar_massive_tail
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    (p : ℕ) (hp : 1 ≤ p) {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 206 * (p : ℝ) ≤ a * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) (q : Fin N × Fin N)
      {n m : ℕ} (hnm : n ≤ m) {M : ℕ} (hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1) {s : ℝ},
      1 ≤ s → 4 ≤ (r : ℝ) → (r : ℝ) ≤ 2 ^ n / 16 →
      (p : ℝ) + 1 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      (r : ℝ) / 2 ^ n ≤ 10 * s ^ (-a) →
      let hRL := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm
      lpNorm (fun b => (planarChangedCellTileData hN hr z hRL hM b).oscillation q) (p : ℝ≥0∞) (law D) ≤
        C * s⁻¹ ^ 100 := by
  obtain ⟨A, _, h⟩ := exists_integral_planarChangedCell_oscillation_pow_le_of_quadratic_scales
    S E hcross hS hf p hp (by norm_num : (0 : ℝ) < 3) hK
  let B := max 1 A
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ := zero_lt_one.trans_le hB
  let u := (2 : ℝ) ^ a⁻¹
  have hu : 1 < u := Real.one_lt_rpow (by norm_num) (by positivity)
  have hu₀ := zero_lt_one.trans hu
  have hua : u ^ a = 2 := by
    rw [show u = (2 : ℝ) ^ a⁻¹ from rfl, ← Real.rpow_mul (by norm_num),
      inv_mul_cancel₀ ha.ne', Real.rpow_one]
  have ht : 0 < 1 - u⁻¹ ^ 100 :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hu) (by decide))
  let C := B / (1 - u⁻¹ ^ 100)
  have hC : 0 < C := div_pos hB₀ ht
  refine ⟨C, hC, ?_⟩
  intro N r hN hr z q n m hnm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction k generalizing n with
  | zero =>
    intro M hM s hs _ _ _ _ hRL
    rw [planarOscillation_same hN hr z q D p _ hM]
    positivity
  | succ k ih =>
    intro M hM s hs hr₄ hrR hlog hratio hRL
    have hs₀ := zero_lt_one.trans_le hs
    have hn := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ n)
    have hn' := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show n + 1 ≤ n + k.succ by omega)
    have hM' := (sub_le_sub_right hn' 2).trans hM
    refine (planarOscillation_subadditive hN hr z q D p hp hn hn' hM).trans ?_
    have hfirst : lpNorm (fun b =>
        (planarChangedCellTileData hN hr z hn hM' b).oscillation q) (p : ℝ≥0∞) (law D) ≤
        B * s⁻¹ ^ 100 := by
      have hJ : (BandMoments.bandJ ((2 : ℝ) ^ n) (2 ^ (n + 1)) : ℝ) ≤ 3 * s ^ 2 := by
        rw [SquareIce.Analysis.RealPlanarRadiusSpectral.bandJ_two_pow (Nat.le_succ n)]
        norm_num
        exact hs.trans (le_abs_self _)
      have hp' : 0 < p := hp
      apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) hp'.ne').mp
      have hm := memLp_planarChangedCell_oscillation hN hr D z q hn hM' p
      rw [← toReal_eLpNorm hm.aestronglyMeasurable, ← Lp.norm_toLp _ hm,
        SquareIce.Analysis.norm_Lp_pow_eq_integral hp']
      refine le_trans (le_of_eq (integral_congr_ae ?_))
        ((h hN hr z q (one_le_pow₀ (by norm_num)) hn hM' hs hr₄ hrR hJ
          hlog hratio hβ).trans ?_)
      · filter_upwards [hm.coeFn_toLp] with b hb
        rw [hb, Real.norm_of_nonneg (ChangedCellTileData.oscillation_nonneg _ _)]
      · rw [mul_pow, ← pow_mul]
        exact mul_le_mul_of_nonneg_right ((le_max_right 1 A).trans
          (le_self_pow₀ hB hp'.ne')) (by positivity)
    have hs' := le_mul_of_one_le_right hs₀.le hu.le
    have hratio' : (r : ℝ) / 2 ^ (n + 1) ≤ 10 * (s * u) ^ (-a) := by
      rw [pow_succ, ← div_div, Real.mul_rpow hs₀.le hu₀.le, Real.rpow_neg hu₀.le, hua,
        ← mul_assoc, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hratio (by norm_num)
    have hrest : lpNorm (fun b =>
        (planarChangedCellTileData hN hr z hn' hM b).oscillation q) (p : ℝ≥0∞) (law D) ≤
        C * (s * u)⁻¹ ^ 100 := by
      have hidx : n + k.succ = n + 1 + k := by omega
      have hM₂ : (2 : ℝ) ^ (n + 1 + k) - 2 ≤ (M : ℝ) + 1 := by
        rw [← hidx]
        exact hM
      have hnext := ih (n := n + 1) (by omega) hM₂ (hs.trans hs') hr₄
        (hrR.trans (div_le_div_of_nonneg_right hn (by norm_num)))
        (hlog.trans (by gcongr)) hratio'
      simpa only [← hidx] using hnext
    refine (add_le_add hfirst hrest).trans_eq ?_
    have he : C * (1 - u⁻¹ ^ 100) = B := div_mul_cancel₀ _ ht.ne'
    rw [mul_inv, mul_pow, ← he]
    ring

/-- We control the omitted stream up to any higher dyadic cutoff by a
single bound on its oscillation, with no condition on the number of levels. -/
theorem exists_lpNorm_planar_massive_tail_four
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {D : StationaryModel} {μ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput D μ arrows height)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hcross : O1AECount.AEInterface D E) (hS : CoherentE3Input D)
    (hf : ∀ i : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt i.1 ω)
    {K a : ℝ} (hK : 0 < K) (ha : 0 < a) (hβ : 824 ≤ a * S.beta) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ} (hN : 0 < N) (hr : 0 < r) (z : Lattice) (q : Fin N × Fin N)
      {n m : ℕ} (hnm : n ≤ m) {M : ℕ} (hM : (2 : ℝ) ^ m - 2 ≤ (M : ℝ) + 1) {s : ℝ},
      1 ≤ s → 4 ≤ (r : ℝ) → (r : ℝ) ≤ 2 ^ n / 16 →
      5 + Real.logb 2 (2 + (r : ℝ) ^ 2) ≤ K * s ^ 2 →
      (r : ℝ) / 2 ^ n ≤ 10 * s ^ (-a) →
      let hRL := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm
      lpNorm (fun b => (planarChangedCellTileData hN hr z hRL hM b).oscillation q) 4 (law D) ≤
        C * s⁻¹ ^ 100 := by
  simpa only [Nat.cast_ofNat, show (4 : ℝ) + 1 = 5 by norm_num] using
    exists_lpNorm_planar_massive_tail S E hcross hS hf 4 (by decide) hK ha
      (by norm_num; exact hβ)

end
end SquareIce.FiniteCell.ShortInterval
