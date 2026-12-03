import SquareIce.Analysis.O3CeldecParameters

/-!
# Exact triadic fixed-cutoff contraction on the cumulative field

The outer factor is `3^(n-m)`, with `m+b₀ ≤ n`.  Increasing that factor from
its selected lower bound only improves the normalized denominator.  The
fixed `θ,C` therefore dominate their one-scale counterparts.  The preceding
mean is discharged by the proved stationary energy monotonicity.
-/

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3TriadicCeldec

open SquareIce Components InfiniteVolume
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge.O3ActualCellContractionStatistics
open SquareIce.ComponentBandBridge.O3ActualFineCellContraction
open SquareIce.ComponentBandBridge.O3ActualCeldecEnergy
open SquareIce.ComponentBandBridge.O3ActualCeldec
open SquareIce.O3CeldecParameters
open CumulativeFairResidual
open CellGrid FiniteCell FiniteCell.Grid
open CellGrid.Rect

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 4000000

private theorem rect_eq_of_sides (U V : Rect)
    (hm : U.m = V.m) (hn : U.n = V.n) : U = V := by
  cases U with
  | mk Um Un Uhm Uhn =>
    cases V with
    | mk Vm Vn Vhm Vhn =>
      dsimp only at hm hn
      cases hm
      cases hn
      rfl

/-- Exact triadic `celdec` on the literal cumulative finite-cutoff stream.
All scalar integrability, stationarity, centered gauge, intermediate coarse
and predecessor conditions have been discharged. -/
theorem actualCumulative_triadic_celdec
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (Ncut n₀ a m n : ℕ) (hn₀a : n₀ ≤ a) (ham : a ≤ m) (hmn : m + b0 C₀ ≤ n)
    (ν : ℝ) (hν : 0 < ν) {s ε : ℝ} (hs : ν ≤ s)
    {t : ℝ} (ht : t ≠ 0) (hts : t ^ 2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    (good : Set Ω) (hgood : MeasurableSet good)
    (hAfine : ∀ ω ∈ good, ∀
      (q : Fin (3 ^ (n - m)) × Fin (3 ^ (n - m)))
      (j : Fin (3 ^ (m - a)) × Fin (3 ^ (m - a))) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a))
          (restrictTileFace (3 ^ (m - a)) (3 ^ a)
            (pow_pos (by norm_num : 0 < 3) (m - a))
            (pow_pos (by norm_num : 0 < 3) a) j
            (restrictTileFace (3 ^ (n - m)) (3 ^ (m - a) * 3 ^ a)
              (pow_pos (by norm_num : 0 < 3) (n - m))
              (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
                (pow_pos (by norm_num : 0 < 3) a)) q
              (actualCumulativeFineCell D hfinite Ncut
                (3 ^ (n - m)) (3 ^ (m - a)) (3 ^ a)
                (pow_pos (by norm_num : 0 < 3) (n - m))
                (pow_pos (by norm_num : 0 < 3) (m - a))
                (pow_pos (by norm_num : 0 < 3) a) ω))))
        (datumConstant (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a)))
        (potZero (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a)))
        (solZero (smallSquare (3 ^ a) (pow_pos (by norm_num : 0 < 3) a))) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2))
    (hscale : C C₀ * (s / ν) ≤ ((3 ^ (m - a) : ℕ) : ℝ))
    (herror : (∫ ω, ∑ q : Fin (3 ^ (n - m)) × Fin (3 ^ (n - m)),
      tileMass (3 ^ (n - m)) (3 ^ (m - a) * 3 ^ a)
        (pow_pos (by norm_num : 0 < 3) (n - m))
        (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
          (pow_pos (by norm_num : 0 < 3) a)) *
        ‖normalizedCellCoarse (smallSquare (3 ^ (m - a) * 3 ^ a)
          (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
            (pow_pos (by norm_num : 0 < 3) a)))
          (restrictTileFace (3 ^ (n - m)) (3 ^ (m - a) * 3 ^ a)
            (pow_pos (by norm_num : 0 < 3) (n - m))
            (Nat.mul_pos (pow_pos (by norm_num : 0 < 3) (m - a))
              (pow_pos (by norm_num : 0 < 3) a)) q
            (actualCumulativeFineCell D hfinite Ncut
              (3 ^ (n - m)) (3 ^ (m - a)) (3 ^ a)
              (pow_pos (by norm_num : 0 < 3) (n - m))
              (pow_pos (by norm_num : 0 < 3) (m - a))
              (pow_pos (by norm_num : 0 < 3) a) ω))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2) :
    let N := 3 ^ (n - m)
    let M := 3 ^ (m - a)
    let k := 3 ^ a
    let hN : 0 < N := pow_pos (by norm_num : 0 < 3) _
    let hM : 0 < M := pow_pos (by norm_num : 0 < 3) _
    let hk : 0 < k := pow_pos (by norm_num : 0 < 3) _
    let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
    let δ := (((N : ℕ) : ℝ))⁻¹
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U
      (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ν hν t‖ ^ 2 ∂law D)
    let Hn := Real.sqrt (∫ ω, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
      (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ∂law D)
    actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p ≤
      theta C₀ * actualCumulativeExpectedDualEnergy D hfinite Ncut
        (smallSquare (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) n₀)) ν hν t p +
      C C₀ * (ε ^ 2 * ‖p‖ ^ 2) +
      C C₀ * (1 + Mn) * ‖p‖ ^ 2 *
        (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
  dsimp only
  let N := 3 ^ (n - m)
  let M := 3 ^ (m - a)
  let k := 3 ^ a
  have hN : 0 < N := pow_pos (by norm_num : 0 < 3) _
  have hM : 0 < M := pow_pos (by norm_num : 0 < 3) _
  have hk : 0 < k := pow_pos (by norm_num : 0 < 3) _
  let U := largeSquare N (M * k) hN (Nat.mul_pos hM hk)
  let Q := smallSquare (M * k) (Nat.mul_pos hM hk)
  let Qm := smallSquare (3 ^ m) (pow_pos (by norm_num : 0 < 3) m)
  let Q0 := smallSquare (3 ^ n₀) (pow_pos (by norm_num : 0 < 3) n₀)
  let gn := actualCumulativeExpectedDualEnergy D hfinite Ncut U ν hν t p
  let gm := actualCumulativeExpectedDualEnergy D hfinite Ncut Q ν hν t p
  let gmm := actualCumulativeExpectedDualEnergy D hfinite Ncut Qm ν hν t p
  let g0 := actualCumulativeExpectedDualEnergy D hfinite Ncut Q0 ν hν t p
  let A₀ := A C₀
  let a₀ := O3CeldecParameters.a C₀
  let K₀ := K C₀
  let δ := (((N : ℕ) : ℝ))⁻¹
  let denN := K₀ + 1 / 2 - 4 * A₀ / ((N : ℕ) : ℝ)
  let den₀ := K₀ + 1 / 2 - 4 * A₀ / ((3 ^ b0 C₀ : ℕ) : ℝ)
  let θN := K₀ / denN
  let θ₀ := K₀ / den₀
  let baseN := (a₀ ^ 2 / 2 + 16 * A₀ + 32) / denN
  let base₀ := (a₀ ^ 2 / 2 + 16 * A₀ + 32) / den₀
  let C₀' := base₀ + (Real.sqrt (2 * C₀))⁻¹
  let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U
    (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ν hν t‖ ^ 2 ∂law D)
  let Hn := Real.sqrt (∫ ω, SquareIce.InfiniteVolume.NativeO3MaximumMoments.cellFaceMaxSq U
    (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω) ∂law D)
  have hmn' : m ≤ n := by omega
  have hna : n₀ ≤ m := hn₀a.trans ham
  have hbexp : b0 C₀ ≤ n - m := by omega
  have hNlowerNat : 3 ^ b0 C₀ ≤ N := by
    dsimp only [N]
    exact Nat.pow_le_pow_right (by norm_num : 0 < 3) hbexp
  have hNlower : (((3 ^ b0 C₀ : ℕ) : ℝ)) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast hNlowerNat
  have hNp : 0 < ((N : ℕ) : ℝ) := by exact_mod_cast hN
  have hN0p : 0 < (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
    exact_mod_cast pow_pos (by norm_num : 0 < 3) (b0 C₀)
  obtain ⟨_hb, h128pow, hNpow⟩ := b0_bounds C₀
  have h128 : (128 : ℝ) ≤ ((N : ℕ) : ℝ) := by
    have hpow : (128 : ℝ) ≤ (((3 ^ b0 C₀ : ℕ) : ℝ)) := by exact_mod_cast h128pow
    exact hpow.trans hNlower
  have hNbound : 32 * A₀ ≤ ((N : ℕ) : ℝ) := by
    have hpow : 32 * A₀ ≤ (((3 ^ b0 C₀ : ℕ) : ℝ)) := by exact_mod_cast hNpow
    exact hpow.trans hNlower
  have hratio : ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) = δ := by
    dsimp only [δ]
    have hR : 0 < ((M * k : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hk
    push_cast
    field_simp
  have hsmall : 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) ≤ 1 / 4 := by
    rw [show 32 * ((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ) =
      32 * (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) by ring, hratio]
    dsimp only [δ]
    rw [show 32 * ((N : ℕ) : ℝ)⁻¹ = 32 / ((N : ℕ) : ℝ) by ring]
    apply (div_le_iff₀ hNp).2
    nlinarith
  have hd : 4 * (200 * Real.sqrt (8 * C₀) + 64) *
      (((M * k : ℕ) : ℝ) / ((N * (M * k) : ℕ) : ℝ)) < 1 / 2 := by
    rw [hratio]
    have hfrac : 4 * A₀ / ((N : ℕ) : ℝ) ≤ 1 / 8 := by
      apply (div_le_iff₀ hNp).2
      nlinarith
    change 4 * A₀ * ((N : ℕ) : ℝ)⁻¹ < 1 / 2
    rw [show 4 * A₀ * ((N : ℕ) : ℝ)⁻¹ = 4 * A₀ / ((N : ℕ) : ℝ) by ring]
    linarith
  have hlocal := nested_local_scale_of_ratio M k hν hs hC₀
    (one_le_C_mul_sqrt hC₀) hscale
  have hmk : M * k = 3 ^ m := by
    dsimp only [M, k]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hQ : Q = Qm := by
    apply rect_eq_of_sides <;> exact hmk
  have hpre : gm ≤ g0 := by
    have hmono := actualCumulativeExpectedDualEnergy_pow_le_pow
      D hfinite Ncut n₀ m hna ν hν t p
    have he := congrArg
      (fun V : Rect => actualCumulativeExpectedDualEnergy D hfinite Ncut V ν hν t p) hQ
    have hgm : gm = gmm := he
    exact hgm.le.trans hmono
  have hAfine' : ∀ ω ∈ good, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare k hk)
          (restrictTileFace M k hM hk j
            (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
              (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω))))
        (datumConstant (smallSquare k hk)) (potZero (smallSquare k hk))
        (solZero (smallSquare k hk)) X) ≤
      C₀ * (s * ‖WithLp.fst X‖ ^ 2 + s⁻¹ * ‖WithLp.snd X‖ ^ 2) := hAfine
  have herror' : (∫ ω, ∑ q : Fin N × Fin N,
      tileMass N (M * k) hN (Nat.mul_pos hM hk) *
        ‖normalizedCellCoarse (smallSquare (M * k) (Nat.mul_pos hM hk))
          (restrictTileFace N (M * k) hN (Nat.mul_pos hM hk) q
            (actualCumulativeFineCell D hfinite Ncut N M k hN hM hk ω))
          ν hν t - ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂law D) ≤ ε ^ 2 := herror
  have hL : 2 ≤ N * (M * k) := by
    have hb : 1 ≤ b0 C₀ := (b0_bounds C₀).1
    have hbN : 1 ≤ n - m := by omega
    have hN2 : 2 ≤ N := by
      have hn : 3 ^ 1 ≤ N := by
        dsimp only [N]
        exact Nat.pow_le_pow_right (by norm_num : 0 < 3) hbN
      norm_num at hn ⊢
      omega
    exact hN2.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos hM hk))
  have hbase := actualCumulative_fineCell_celdecay D hfinite Ncut N M k hN hM hk
    hL hsmall ν hν hs hC₀.le ht hts p g0 good hgood hAfine' hlocal hpre herror' hd
  dsimp only at hbase
  rw [hratio] at hbase
  have hdenN : 0 < denN := by
    have hfrac : 4 * A₀ / ((N : ℕ) : ℝ) ≤ 1 / 8 := by
      apply (div_le_iff₀ hNp).2
      nlinarith
    have hK0 : 0 < K₀ := by
      have hquad : 0 ≤ (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2 := by positivity
      dsimp only [K₀, O3CeldecParameters.K, a₀, O3CeldecParameters.a]
      linarith
    dsimp only [denN]
    linarith
  have hden0 : 0 < den₀ := by
    have hfrac : 4 * A₀ / (((3 ^ b0 C₀ : ℕ) : ℝ)) ≤ 1 / 8 := by
      apply (div_le_iff₀ hN0p).2
      change 32 * A₀ ≤ (3 : ℝ) ^ b0 C₀ at hNpow
      have hNpowNat : 32 * A₀ ≤ (((3 ^ b0 C₀ : ℕ) : ℝ)) := by exact_mod_cast hNpow
      nlinarith [hNpowNat]
    have hK0 : 0 < K₀ := by
      have hquad : 0 ≤ (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2 := by positivity
      dsimp only [K₀, O3CeldecParameters.K, a₀, O3CeldecParameters.a]
      linarith
    dsimp only [den₀]
    linarith
  have hden : den₀ ≤ denN := by
    have hfrac : 4 * A₀ / ((N : ℕ) : ℝ) ≤
        4 * A₀ / (((3 ^ b0 C₀ : ℕ) : ℝ)) := by
      apply (div_le_div_iff₀ hNp hN0p).2
      have hA0 : 0 ≤ A₀ := by dsimp only [A₀, A]; positivity
      nlinarith [mul_le_mul_of_nonneg_left hNlower hA0]
    dsimp only [den₀, denN]
    linarith
  have hθ : θN ≤ θ₀ := by
    have hKnon : 0 ≤ K₀ := by
      have hquad : 0 ≤ (1600 * Real.sqrt (8 * C₀)) ^ 2 * C₀ / 2 := by positivity
      dsimp only [K₀, O3CeldecParameters.K, a₀, O3CeldecParameters.a]
      linarith
    dsimp only [θN, θ₀]
    apply (div_le_div_iff₀ hdenN hden0).2
    exact mul_le_mul_of_nonneg_left hden hKnon
  have hbaseLe : baseN ≤ base₀ := by
    dsimp only [baseN, base₀]
    apply (div_le_div_iff₀ hdenN hden0).2
    have hnum : 0 ≤ a₀ ^ 2 / 2 + 16 * A₀ + 32 := by
      have hs : 0 ≤ a₀ ^ 2 := sq_nonneg _
      have hA0 : 0 ≤ A₀ := by dsimp only [A₀, A]; positivity
      linarith
    exact mul_le_mul_of_nonneg_left hden hnum
  have hg0 : 0 ≤ g0 := by
    dsimp only [g0, actualCumulativeExpectedDualEnergy]
    exact integral_nonneg fun ω => dualCellEnergy_nonneg Q0 _ ν hν _
  have htail : 0 ≤ (1 + Mn) * ‖p‖ ^ 2 *
      (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
    have hδ0 : 0 ≤ δ := by dsimp only [δ]; positivity
    positivity
  have hθnamed : theta C₀ = θ₀ := by
    dsimp only [theta, θ₀, den, den₀, K₀, A₀]
    norm_num [Nat.cast_pow]
  have hCNamed : C C₀ = C₀' := by
    dsimp only [C, C₀', baseC, base₀, den, den₀, K₀, A₀, a₀]
    norm_num [Nat.cast_pow]
  rw [hθnamed, hCNamed]
  change gn ≤ θ₀ * g0 + C₀' * (ε ^ 2 * ‖p‖ ^ 2) +
    C₀' * (1 + Mn) * ‖p‖ ^ 2 * (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ))
  change gn ≤ θN * g0 + baseN * (ε ^ 2 * ‖p‖ ^ 2) +
    baseN * (1 + Mn) * ‖p‖ ^ 2 * (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) at hbase
  calc
    gn ≤ θN * g0 + baseN * (ε ^ 2 * ‖p‖ ^ 2) +
        baseN * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := hbase
    _ ≤ θ₀ * g0 + base₀ * (ε ^ 2 * ‖p‖ ^ 2) +
        base₀ * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
      have hθmul := mul_le_mul_of_nonneg_right hθ hg0
      have hEmul := mul_le_mul_of_nonneg_right hbaseLe (by positivity : 0 ≤ ε ^ 2 * ‖p‖ ^ 2)
      have htailmul := mul_le_mul_of_nonneg_right hbaseLe htail
      have htailmul' : baseN * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) ≤
        base₀ * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
        simpa only [mul_assoc] using htailmul
      exact add_le_add (add_le_add hθmul hEmul) htailmul'
    _ ≤ θ₀ * g0 + C₀' * (ε ^ 2 * ‖p‖ ^ 2) +
        C₀' * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
      have hCC : base₀ ≤ C₀' := by
        have hnon : 0 ≤ (Real.sqrt (2 * C₀))⁻¹ := by positivity
        dsimp only [C₀']
        linarith
      have hEmul := mul_le_mul_of_nonneg_right hCC (by positivity : 0 ≤ ε ^ 2 * ‖p‖ ^ 2)
      have htailmul := mul_le_mul_of_nonneg_right hCC htail
      have htailmul' : base₀ * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) ≤
        C₀' * (1 + Mn) * ‖p‖ ^ 2 *
          (δ * (1 + ν⁻¹ * Hn) + Real.sqrt ((law D).real goodᶜ)) := by
        simpa only [mul_assoc] using htailmul
      exact add_le_add (add_le_add le_rfl hEmul) htailmul'

end

end SquareIce.ComponentBandBridge.O3TriadicCeldec
