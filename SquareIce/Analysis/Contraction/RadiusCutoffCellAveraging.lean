import SquareIce.Analysis.Contraction.RadiusCutoffCellMixing
import SquareIce.Analysis.Contraction.CellMixingAverage
import Mathlib.Probability.Moments.Variance

/-! # Spatial averaging of radius-cutoff cells -/

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped ENNReal BigOperators
open Set MeasureTheory ProbabilityTheory
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.CellAveraging
open SquareIce.RaySpinka NativeCellCovariance NativeColoringCoupling

namespace SquareIce.ComponentBandBridge.RealRadiusCutoff

noncomputable section

/-- The lower-left face of a tile in the square grid with origin zero. -/
def tilePosition {N : ℕ} (r : ℕ) (k : Fin N × Fin N) : Lattice :=
  (((k.1.val : ℤ) * r), ((k.2.val : ℤ) * r))

private theorem cellBox_subset_exterior {N r d L : ℕ} (hr : 0 < r)
    {k l : Fin N × Fin N} (hfar : l ∉ nearbyCells k d) (hL : L ≤ r * d) :
    (↑(colorCube (tilePosition r l) L) : Set Lattice) ⊆
      outsideColorCube (tilePosition r k) (r * d - L) := by
  have hsep : (↑(r * d) : ℤ) < |(tilePosition r l).1 - (tilePosition r k).1| ∨
      (↑(r * d) : ℤ) < |(tilePosition r l).2 - (tilePosition r k).2| := by
    by_contra! h
    have hr' : (0 : ℤ) < r := by exact_mod_cast hr
    have refine_bound (x y : Fin N)
        (hxy : |(x.val : ℤ) * r - (y.val : ℤ) * r| ≤ (↑(r * d) : ℤ)) :
        |(x.val : ℤ) - y.val| ≤ (d : ℤ) := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hr'.le, Nat.cast_mul, mul_comm (r : ℤ)] at hxy
      exact (mul_le_mul_iff_left₀ hr').mp hxy
    obtain ⟨h₁, h₂⟩ := h
    have hx := refine_bound l.1 k.1 h₁
    have hy := refine_bound l.2 k.2 h₂
    rw [abs_le] at hx hy
    apply hfar
    simp only [nearbyCells, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  intro x hx
  change x ∉ colorCube (tilePosition r k) (r * d - L)
  intro hxk
  obtain ⟨hx₁, hx₂⟩ := mem_colorCube.mp hx
  obtain ⟨hk₁, hk₂⟩ := mem_colorCube.mp hxk
  have bound (a b c : ℤ) (h₁ : |a - b| ≤ (L : ℤ))
      (h₂ : |a - c| ≤ (↑(r * d - L) : ℤ)) :
      |b - c| ≤ (↑(r * d) : ℤ) := by
    calc
      _ ≤ |b - a| + |a - c| := by
        rw [show b - c = (b - a) + (a - c) by ring]
        exact abs_add_le _ _
      _ ≤ (L : ℤ) + ↑(r * d - L) := by rw [abs_sub_comm b a]; exact add_le_add h₁ h₂
      _ = _ := by rw [Nat.cast_sub hL]; ring
  exact hsep.elim (not_lt_of_ge (bound _ _ _ hx₁ hk₁)) (not_lt_of_ge (bound _ _ _ hx₂ hk₂))

private theorem secondMoment_le_fourth {D : StationaryModel}
    {X : Environment → ℝ} (hX : MemLp X 2 D.π) (hX₄ : Integrable (fun ω => X ω ^ 4) D.π)
    {M : ℝ} (hfour : (∫ ω, X ω ^ 4 ∂D.π) ≤ M ^ 4) :
    (∫ ω, X ω ^ 2 ∂D.π) ≤ M ^ 2 := by
  have hm : AEStronglyMeasurable (fun ω => X ω ^ 2) D.π := hX.aestronglyMeasurable.pow 2
  have hi : MemLp (fun ω => X ω ^ 2) 2 D.π :=
    (memLp_two_iff_integrable_sq hm).mpr (by
      simpa only [← pow_mul] using hX₄)
  have hp : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := D.π) hp
    (f := fun ω => X ω ^ 2) (g := fun _ => (1 : ℝ))
    (ae_of_all _ fun ω => sq_nonneg (X ω)) (ae_of_all _ fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hi)
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp _ 2 D.π))
  have hs : (∫ ω, X ω ^ 2 ∂D.π) ≤ √(∫ ω, X ω ^ 4 ∂D.π) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, one_smul,
      ← pow_mul, ← Real.sqrt_eq_rpow, Real.sqrt_one] using hcs
  exact hs.trans ((Real.sqrt_le_sqrt hfour).trans_eq (by
    rw [show M ^ 4 = (M ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]))

private theorem centered_secondMoment_le {D : StationaryModel}
    {X : Environment → ℝ} (hX : MemLp X 2 D.π) (hX₄ : Integrable (fun ω => X ω ^ 4) D.π)
    {M : ℝ} (hfour : (∫ ω, X ω ^ 4 ∂D.π) ≤ M ^ 4) :
    (∫ ω, (X ω - ∫ v, X v ∂D.π) ^ 2 ∂D.π) ≤ M ^ 2 := by
  rw [← variance_eq_integral hX.aemeasurable]
  exact (variance_le_expectation_sq hX.aestronglyMeasurable).trans
    (secondMoment_le_fourth hX hX₄ hfour)

/-- At a fixed checkerboard phase, the average centred by the individual
cell means obeys the spatial variance bound of the manuscript. -/
theorem exists_integral_radiusCutoff_centeredAverage_sq_le
    (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {I : Set ℝ} {K : ℕ}
      (hI : I ⊆ Iic ((K : ℝ) + 1)) (N r : ℕ) (hN : 0 < N) (hr : 0 < r)
      (σ : Phase) (F : (Face (smallSquare r hr) → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      let L := r + K + 3
      4 * L ≤ N * r →
      let f (k : Fin N × Fin N) (ω : Environment) :=
        F ((cellData I K hI (smallSquare r hr) (tilePosition r k)).toFun (ω, σ))
      (∀ k, (∫ ω, f k ω ^ 4 ∂D.π) ≤ M ^ 4) →
      (∫ ω, (((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N × Fin N,
         (f k ω - ∫ v, f k v ∂D.π)) ^ 2 ∂D.π) ≤
        C * M ^ 2 * ((L : ℝ) / (N * (r : ℝ))) ^ η := by
  obtain ⟨α, C₀, hα, hC₀, hcov⟩ := exists_abs_covariance_cellData_le D hmix
  let η := min 1 (α / 2)
  let A := max 1 C₀
  have hη : 0 < η := lt_min (by norm_num) (half_pos hα)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨η, 104 * A, hη, by positivity, ?_⟩
  intro I K hI N r hN hr σ F M hM L hscale f hf
  let U := smallSquare r hr
  have hUL : max U.m U.n + K + 3 = L := by simp [U, partitionSquare, L]
  let T := 4 * (L : ℝ) / r
  let d := ⌈Real.sqrt ((N : ℝ) * T)⌉₊
  have hr₀ : 0 < (r : ℝ) := by exact_mod_cast hr
  have hN₀ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hN₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hT : 1 ≤ T := by
    apply (le_div_iff₀ hr₀).mpr
    dsimp only [L]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) K]
  have hTN : T ≤ (N : ℝ) := by
    apply (div_le_iff₀ hr₀).mpr
    exact_mod_cast hscale
  have hT₀ : 0 < T := by linarith
  have hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ) := Nat.le_ceil _
  have hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1 :=
    (Nat.ceil_lt_add_one (Real.sqrt_nonneg _)).le
  have hTd : T ≤ (d : ℝ) := by
    apply le_trans _ hd
    apply (Real.le_sqrt hT₀.le (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hTN hT₀.le]
  have hd₀ : 0 < (d : ℝ) := hT₀.trans_le hTd
  have hLd : 4 * L ≤ r * d := by
    have h := (div_le_iff₀ hr₀).mp hTd
    exact_mod_cast (by simpa only [mul_comm (d : ℝ)] using h :
      (4 : ℝ) * (L : ℝ) ≤ (r : ℝ) * d)
  let t := r * d - L
  have hLt : 2 * L ≤ t := by dsimp only [t]; omega
  have ht₀ : 0 < (t : ℝ) := by
    exact_mod_cast (show 0 < t by dsimp only [L, t] at *; omega)
  have hratio : (L : ℝ) / t ≤ T / d := by
    apply (div_le_div_iff₀ ht₀ hd₀).mpr
    have ht : ((t : ℕ) : ℝ) = (r : ℝ) * d - L := by
      dsimp only [t]
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
    have htd : (r : ℝ) * d ≤ 4 * (t : ℝ) := by
      rw [ht]
      linarith [show (4 : ℝ) * L ≤ (r : ℝ) * d by exact_mod_cast hLd,
        Nat.cast_nonneg (α := ℝ) L]
    dsimp only [T]
    rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
    nlinarith only [mul_le_mul_of_nonneg_left htd (Nat.cast_nonneg (α := ℝ) L)]
  let X (k : Fin N × Fin N) (ω : Environment) := f k ω - ∫ v, f k v ∂D.π
  have h₂ (k : Fin N × Fin N) : MemLp (f k) 2 D.π :=
    memLp_phase_section D ((cellData I K hI U (tilePosition r k)).memLp_comp 2 F) σ
  have h₄ (k : Fin N × Fin N) : Integrable (fun ω => f k ω ^ 4) D.π :=
    (memLp_phase_section D
      ((cellData I K hI U (tilePosition r k)).memLp_comp 1 (fun g => F g ^ 4)) σ).integrable
        (by norm_num)
  have hX (k : Fin N × Fin N) : MemLp (X k) 2 D.π := (h₂ k).sub (memLp_const _)
  have hprod (k l : Fin N × Fin N) : Integrable (fun ω => X k ω * X l ω) D.π :=
    (hX k).integrable_mul (hX l)
  have hvar (k : Fin N × Fin N) : (∫ ω, X k ω ^ 2 ∂D.π) ≤ M ^ 2 :=
    centered_secondMoment_le (h₂ k) (h₄ k) (hf k)
  have hnear (k l : Fin N × Fin N) : (∫ ω, X k ω * X l ω ∂D.π) ≤ M ^ 2 := by
    have hi := (hX k).integrable_sq
    have hj := (hX l).integrable_sq
    calc
      _ ≤ ∫ ω, (X k ω ^ 2 + X l ω ^ 2) / 2 ∂D.π :=
        integral_mono (hprod k l) ((hi.add hj).div_const _) fun ω => by
          nlinarith [sq_nonneg (X k ω - X l ω)]
      _ = ((∫ ω, X k ω ^ 2 ∂D.π) + (∫ ω, X l ω ^ 2 ∂D.π)) / 2 := by
        rw [integral_div, integral_add hi hj]
      _ ≤ _ := by linarith [hvar k, hvar l]
  have hrpow (k : Fin N × Fin N) : (∫ ω, f k ω ^ 4 ∂D.π) ^ (1 / 4 : ℝ) ≤ M := by
    refine (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (hf k) (by norm_num)).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM]
    norm_num
  have hfar (k l : Fin N × Fin N) (hkl : l ∉ nearbyCells k d) :
      (∫ ω, X k ω * X l ω ∂D.π) ≤ C₀ * M ^ 2 * (T / d) ^ α := by
    have hb := hcov hI U (tilePosition r k) (tilePosition r l) t σ
      (by simpa only [hUL] using hLt)
      (by simpa only [hUL] using cellBox_subset_exterior hr hkl (by omega : L ≤ r * d))
      F F
    rw [hUL] at hb
    change ProbabilityTheory.covariance (f k) (f l) D.π ≤ _
    rw [covariance_eq_sub (h₂ k) (h₂ l)]
    refine (le_abs_self _).trans (hb.trans ?_)
    have hh := Real.rpow_le_rpow (by positivity) hratio hα.le
    have hprod : C₀ * (∫ ω, f k ω ^ 4 ∂D.π) ^ (1 / 4 : ℝ) *
        (∫ ω, f l ω ^ 4 ∂D.π) ^ (1 / 4 : ℝ) ≤ C₀ * M ^ 2 := by
      rw [pow_two, ← mul_assoc]
      gcongr
      · exact hrpow k
      · exact hrpow l
    exact mul_le_mul hprod hh (by positivity) (by positivity)
  have hsum := integral_gridAverage_sq_le_of_covariance D.π hN X hprod d
    (sq_nonneg M) (show 0 ≤ C₀ * M ^ 2 * (T / d) ^ α by positivity)
    (fun k l _ => hnear k l) hfar
  have hrate := near_far_scale_bound hN₁ hT hTN hα.le hd hd'
  change ((2 * (d : ℝ) + 1) / N) ^ 2 + (T / d) ^ α ≤ 26 * (T / N) ^ η at hrate
  refine hsum.trans ?_
  calc
    _ ≤ A * M ^ 2 * (((2 * (d : ℝ) + 1) / N) ^ 2 + (T / d) ^ α) := by
      rw [mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg M) hA) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg M)) (by positivity))
    _ ≤ A * M ^ 2 * (26 * (T / N) ^ η) := mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = 26 * A * M ^ 2 * ((4 : ℝ) ^ η * ((L : ℝ) / (N * (r : ℝ))) ^ η) := by
      have he : T / N = 4 * ((L : ℝ) / (N * (r : ℝ))) := by dsimp [T]; ring
      rw [he, Real.mul_rpow (by norm_num) (by positivity)]
      ring
    _ ≤ _ := by
      have h' : (4 : ℝ) ^ η ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (min_le_left _ _)
      calc
        _ ≤ 26 * A * M ^ 2 * (4 * ((L : ℝ) / (N * (r : ℝ))) ^ η) := by gcongr
        _ = _ := by ring

private theorem integral_cellData_comp_eq_at_phase (D : StationaryModel) {I : Set ℝ} {K : ℕ}
    (hI : I ⊆ Iic ((K : ℝ) + 1)) (U : Rect) (z : Lattice) (σ : Phase)
    (F : (Face U → ℝ) → ℝ) :
    (∫ ω, F ((cellData I K hI U z).toFun (ω, σ)) ∂D.π) =
      ∫ ω, F ((cellData I K hI U 0).toFun (ω, σ + phaseIncrement z)) ∂D.π := by
  have h (ω : Environment) : (cellData I K hI U z).toFun (ω, σ) =
      (cellData I K hI U 0).toFun (translate z ω, σ + phaseIncrement z) := by
    funext y
    let x : Lattice := (y.1.val, y.2.val)
    let G := phaseField I K hI
    change G.toFun σ ω (z + x) = G.toFun (σ + phaseIncrement z) (translate z ω) (0 + x)
    rw [zero_add, add_comm z x]
    exact (G.covariant σ z ω x).symm
  simp_rw [h]
  exact MeasurePreserving.integral_comp' (f := translateEquiv z) (D.stationary z)
    (fun ω => F ((cellData I K hI U 0).toFun (ω, σ + phaseIncrement z)))

private theorem phaseIncrement_tilePosition {N r : ℕ} (hr : Odd r) (k : Fin N × Fin N) :
    phaseIncrement (tilePosition r k) = ((k.1.val + k.2.val : ℕ) : Phase) := by
  have hr₁ : (r : Phase) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hr
  simp only [PhaseAugmented.phaseIncrement, tilePosition, Int.cast_mul, Int.cast_natCast, hr₁, mul_one,
    Nat.cast_add]

/-- We include the imbalance of the two checkerboard phases for odd cell
side and odd grid size. The centering is the unconditional one-cell mean. -/
theorem exists_integral_radiusCutoff_average_sub_mean_sq_le
    (D : StationaryModel) (hmix : ConditionalLocalMixing D) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ {I : Set ℝ} {K : ℕ}
      (hI : I ⊆ Iic ((K : ℝ) + 1)) (N r : ℕ) (hN : 0 < N) (hr : 0 < r),
      Odd N → Odd r →
      ∀ (F : (Face (smallSquare r hr) → ℝ) → ℝ) (M : ℝ), 0 ≤ M →
      let L := r + K + 3
      4 * L ≤ N * r →
      let f₀ (a : Ω) := F ((cellData I K hI (smallSquare r hr) 0).toFun a)
      (∀ σ : Phase, (∫ ω, f₀ (ω, σ) ^ 4 ∂D.π) ≤ M ^ 4) →
      let f (k : Fin N × Fin N) (a : Ω) :=
        F ((cellData I K hI (smallSquare r hr) (tilePosition r k)).toFun a)
      (∫ a, (((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N × Fin N, f k a -
        ∫ b, f₀ b ∂law D) ^ 2 ∂law D) ≤
        C * M ^ 2 * (((L : ℝ) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹) := by
  obtain ⟨η, C, hη, hC, hbound⟩ := exists_integral_radiusCutoff_centeredAverage_sq_le D hmix
  refine ⟨η, 2 * (1 + C), hη, by positivity, ?_⟩
  intro I K hI N r hN hr hNodd hrodd F M hM L hL f₀ hfour f
  let _ : NeZero N := ⟨hN.ne'⟩
  let U := smallSquare r hr
  let m (σ : Phase) := ∫ ω, f₀ (ω, σ) ∂D.π
  let mbar := ∫ b, f₀ b ∂law D
  let w := ((N : ℝ) ^ 2)⁻¹
  have hf₀ : Integrable f₀ (law D) := (cellData I K hI U 0).integrable_comp F
  have hmbar : mbar = phaseBase (m 0) (m 1) := by
    rw [show mbar = ∫ b, f₀ b ∂law D from rfl, integral_prod_symm _ hf₀]
    change (∫ σ, m σ ∂phaseLaw) = _
    rw [phaseLaw, PMF.integral_eq_sum]
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
    simp [PMF.uniformOfFintype_apply, Finset.sum_insert, Finset.mem_singleton, phaseBase]
    <;> ring
  have hm (σ : Phase) : |m σ| ≤ M := by
    let X : Environment → ℝ := fun ω => f₀ (ω, σ)
    have h₂ : MemLp X 2 D.π := memLp_phase_section D ((cellData I K hI U 0).memLp_comp 2 F) σ
    have h₄ : Integrable (fun ω => X ω ^ 4) D.π :=
      (memLp_phase_section D ((cellData I K hI U 0).memLp_comp 1 (fun g => F g ^ 4)) σ).integrable
        (by norm_num)
    have hv := variance_nonneg X D.π
    rw [variance_eq_sub h₂] at hv
    change 0 ≤ (∫ ω, X ω ^ 2 ∂D.π) - (m σ) ^ 2 at hv
    have hs := secondMoment_le_fourth h₂ h₄ (hfour σ)
    apply (sq_le_sq₀ (abs_nonneg _) hM).mp
    rw [sq_abs]
    linarith only [hv, hs]
  have hphase (σ : Phase) :
      (w * ∑ k : Fin N × Fin N, (∫ ω, f k (ω, σ) ∂D.π) - mbar) ^ 2 ≤
        M ^ 2 * ((N : ℝ) ^ 4)⁻¹ := by
    let g : ℝ := if σ = 0 then 1 else -1
    have hg : g = 1 ∨ g = -1 := by
      by_cases h : σ = 0
      · exact Or.inl (if_pos h)
      · exact Or.inr (if_neg h)
    have hsel (k : Fin N × Fin N) : (∫ ω, f k (ω, σ) ∂D.π) =
        if g * checkerSign k = 1 then m 0 else m 1 := by
      rw [integral_cellData_comp_eq_at_phase D hI U (tilePosition r k) σ F]
      change m (σ + phaseIncrement (tilePosition r k)) = _
      rw [phaseIncrement_tilePosition hrodd]
      rcases Nat.even_or_odd (k.1.val + k.2.val) with he | ho
      · have hz : ((k.1.val + k.2.val : ℕ) : Phase) = 0 :=
          ZMod.natCast_eq_zero_iff_even.mpr he
        have hs : (-1 : ℝ) ^ (k.1.val + k.2.val) = 1 := he.neg_one_pow
        rcases phase_anchor_eq_zero_or_one σ with h | h <;> norm_num [h, hz, g, checkerSign, hs]
      · have ho' : ((k.1.val + k.2.val : ℕ) : Phase) = 1 :=
          ZMod.natCast_eq_one_iff_odd.mpr ho
        have hs : (-1 : ℝ) ^ (k.1.val + k.2.val) = -1 := ho.neg_one_pow
        rcases phase_anchor_eq_zero_or_one σ with h | h <;>
          norm_num [h, ho', g, checkerSign, hs, show (1 : Phase) + 1 = 0 by decide]
    have hcorr := average_checker_select_scaled_sub_base_norm_sq hNodd g hg (m 0) (m 1)
    simp only [Real.norm_eq_abs, sq_abs] at hcorr
    simp_rw [hsel, hmbar]
    rw [show (w * ∑ k : Fin N × Fin N, if g * checkerSign k = 1 then m 0 else m 1) =
        CellAveraging.average (fun k : Fin N × Fin N => if g * checkerSign k = 1 then m 0 else m 1) by
      unfold CellAveraging.average
      rw [Finset.expect_eq_sum_div_card]
      simp [w, Fintype.card_prod, div_eq_mul_inv, pow_two, mul_comm]]
    rw [hcorr]
    have hd : |m 0 - m 1| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hm 0, hm 1])
    have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs, mul_pow] at hd'
    calc
      _ ≤ (4 * (N : ℝ) ^ 4)⁻¹ * (2 ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hd' (by positivity)
      _ = _ := by field_simp; ring
  have hstat (k : Fin N × Fin N) (σ : Phase) : (∫ ω, f k (ω, σ) ^ 4 ∂D.π) ≤ M ^ 4 := by
    rw [integral_cellData_comp_eq_at_phase D hI U (tilePosition r k) σ (fun v => F v ^ 4)]
    exact hfour _
  let Z (a : Ω) := w * (∑ k : Fin N × Fin N, f k a) - mbar
  have hz : MemLp Z 2 (law D) := by
    apply MemLp.sub _ (memLp_const _)
    exact (memLp_finsetSum _ (fun k _ => (cellData I K hI U (tilePosition r k)).memLp_comp
      (μ := law D) 2 F)).const_mul w
  change (∫ a, Z a ^ 2 ∂law D) ≤ _
  rw [integral_prod_symm _ hz.integrable_sq]
  calc
    _ ≤ ∫ _ : Phase, 2 * (1 + C) * M ^ 2 *
        (((L : ℝ) / (N * (r : ℝ))) ^ η + ((N : ℝ) ^ 4)⁻¹) ∂phaseLaw := by
      apply integral_mono hz.integrable_sq.integral_prod_right (integrable_const _)
      intro σ
      let X (ω : Environment) := w * ∑ k : Fin N × Fin N,
        (f k (ω, σ) - ∫ v, f k (v, σ) ∂D.π)
      let Y := w * ∑ k : Fin N × Fin N, (∫ ω, f k (ω, σ) ∂D.π) - mbar
      have hZ (ω : Environment) : Z (ω, σ) = X ω + Y := by
        dsimp only [Z, X, Y]
        rw [Finset.sum_sub_distrib]
        ring
      have hiX : MemLp X 2 D.π := by
        apply MemLp.const_mul
        apply memLp_finsetSum
        intro k _
        exact (memLp_phase_section D
          ((cellData I K hI U (tilePosition r k)).memLp_comp (μ := law D) 2 F) σ).sub (memLp_const _)
      calc
        _ ≤ ∫ ω, 2 * X ω ^ 2 + 2 * Y ^ 2 ∂D.π :=
          integral_mono (memLp_phase_section D hz σ).integrable_sq
            ((hiX.integrable_sq.const_mul _).add (integrable_const _)) (fun ω => by
              rw [hZ]
              nlinarith [sq_nonneg (X ω - Y)])
        _ = 2 * (∫ ω, X ω ^ 2 ∂D.π) + 2 * Y ^ 2 := by
          rw [integral_add (hiX.integrable_sq.const_mul _) (integrable_const _), integral_const_mul]
          simp
        _ ≤ 2 * (C * M ^ 2 * ((L : ℝ) / (N * (r : ℝ))) ^ η) +
            2 * (M ^ 2 * ((N : ℝ) ^ 4)⁻¹) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hbound hI N r hN hr σ F M hM hL (fun k => hstat k σ))
              (by norm_num)) (mul_le_mul_of_nonneg_left (hphase σ) (by norm_num))
        _ ≤ _ := by
          have hR : 0 ≤ ((L : ℝ) / (N * (r : ℝ))) ^ η := by positivity
          nlinarith only [sq_nonneg M, mul_nonneg (sq_nonneg M) hR,
            mul_nonneg (mul_nonneg hC.le (sq_nonneg M)) (inv_nonneg.mpr (by positivity :
              0 ≤ (N : ℝ) ^ 4))]
    _ = _ := by simp

end
end SquareIce.ComponentBandBridge.RealRadiusCutoff
