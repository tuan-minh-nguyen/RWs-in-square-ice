import SquareIce.Analysis.Contraction.FixedCutoffUniform
import SquareIce.Analysis.Contraction.MeasurableFixedCutoff

/-!
# Uniform fixed-cutoff contraction for stationary height data

The scale separation and the contraction constants are uniform under the
moment assumptions of Section 5.3.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect

noncomputable section

universe u

/-- The fixed-cutoff estimate for measurable heights with constants depending only on
`C₀`. The outer, middle, and fine squares have side lengths `N*M*k`, `M*k`,
and `k`. We can take `N = 3^(n-m)`, `M = 3^(m-a)`, and `k = 3^a`. -/
theorem exists_measurable_fixedCutoff_uniform_contraction {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (b₀ : ℕ) (C θ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
      (ν : ℝ) (hν : 0 < ν) (s : ℝ) (hs : ν ≤ s)
      (hNlarge : 3 ^ b₀ ≤ N) (hMlarge : C * s / ν ≤ (M : ℝ))
      (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ),
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
    let V := smallSquare k hk
    let restrict := restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
    let t := (Real.sqrt s)⁻¹
    ∀ (g : Ω → Face U → ℝ), AEMeasurable g μ → ∀ (G : Set Ω), MeasurableSet G →
    MemLp (fun a => cellHeightMaximum U (g a)) 2 μ →
    MemLp (fun a => ‖normalizedCellCoarse U (g a) ν hν t‖) 2 μ →
    (∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator V (restrictTileFace M k hM hk j (restrict q (g ω))))
        (datumConstant V) (potZero V) (solZero V) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2)) →
    (∀ q : Fin N × Fin N, (∫ ω, dualCellEnergy Q (restrict q (g ω)) ν hν
      (datumDiagonalScale t (pair p p)) ∂μ) = gm) →
    (∀ q : Fin N × Fin N, MemLp (fun ω =>
      ‖normalizedCellCoarse Q (restrict q (g ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖) 2 μ) →
    (∀ q : Fin N × Fin N,
      (∫ ω, ‖normalizedCellCoarse Q (restrict q (g ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂μ) ≤ ε ^ 2) →
    let gn := ∫ ω, dualCellEnergy U (g ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g ω) ν hν t‖ ^ 2 ∂μ)
    let Hn := Real.sqrt (∫ ω, (cellHeightMaximum U (g ω)) ^ 2 ∂μ)
    gn ≤ θ*gm + C*ε^2*‖p‖^2 + C*(1+Mn)*‖p‖^2*
      (((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)*(1+ν⁻¹*Hn)+Real.sqrt (μ.real Gᶜ)) := by
  obtain ⟨δ₀, A, θ, hδ₀, hA, hθ, hθ₁, hconstants⟩ := exists_fixedCutoff_uniform_constants hC₀.le
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (max (2 : ℝ) δ₀⁻¹) (by norm_num : 1 < (3 : ℝ))
  let C := max A (Real.sqrt (2*C₀))⁻¹
  refine ⟨b+1, C, θ, Nat.succ_pos b, hA.trans_le (le_max_left _ _), hθ, hθ₁, ?_⟩
  intro Ω _ μ _ N M k hN hM hk ν hν s hs hNlarge hMlarge ε p gm
  dsimp only
  intro g hg G hG hH hM₂ hAfine hstat hErr₂ herror
  let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
  let t := (Real.sqrt s)⁻¹
  let δ := ((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)
  let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g ω) ν hν t‖ ^ 2 ∂μ)
  let Hn := Real.sqrt (∫ ω, (cellHeightMaximum U (g ω)) ^ 2 ∂μ)
  let gn := ∫ ω, dualCellEnergy U (g ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ
  let bad := Real.sqrt (μ.real Gᶜ)
  have hs₀ : 0 < s := hν.trans_le hs
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hM₀ : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hk₀ : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow : (3 : ℝ)^b ≤ (N : ℝ) := by
    have hcast : (3 : ℝ)^(b+1) ≤ (N : ℝ) := by exact_mod_cast hNlarge
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.le_succ b)).trans hcast
  have hNbound := hb.le.trans hpow
  have hN₂ : 2 ≤ N := by exact_mod_cast (le_max_left _ _).trans hNbound
  have hL : 2 ≤ N*(M*k) := hN₂.trans (Nat.le_mul_of_pos_right N (Nat.mul_pos hM hk))
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hδle : δ ≤ δ₀ := by
    have heq : δ = (N : ℝ)⁻¹ := by
      dsimp only [δ]
      push_cast
      field_simp [hN₀.ne', hM₀.ne', hk₀.ne']
    rw [heq, ← one_div, div_le_iff₀ hN₀]
    have hrecip : δ₀⁻¹ ≤ (N : ℝ) := (le_max_right _ _).trans hNbound
    rw [mul_comm]
    exact (div_le_iff₀ hδ₀).mp (by simpa only [one_div] using hrecip)
  have hCs : (Real.sqrt (2*C₀))⁻¹ ≤ (M : ℝ) * (ν/s) := by
    calc
      _ ≤ C := le_max_right _ _
      _ = (C*s/ν)*(ν/s) := by field_simp [hν.ne', hs₀.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right hMlarge (by positivity)
  have hratio : 0 ≤ ν/s := by positivity
  have hratio' : ν/s ≤ 1 := (div_le_one hs₀).mpr hs
  have hsqrt : ν/s ≤ Real.sqrt (ν/s) := (Real.le_sqrt hratio hratio).2 (by
    nlinarith only [mul_nonneg hratio (sub_nonneg.mpr hratio')])
  have hCpos : 0 < Real.sqrt (2*C₀) := Real.sqrt_pos.2 (by positivity)
  have hscale₀ : 1 ≤ Real.sqrt (2*C₀*ν/s)*(M : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hCs hCpos.le
    rw [inv_mul_cancel₀ hCpos.ne'] at h
    calc
      _ ≤ (M : ℝ)*(ν/s)*Real.sqrt (2*C₀) := h
      _ ≤ (M : ℝ)*Real.sqrt (ν/s)*Real.sqrt (2*C₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt hM₀.le) hCpos.le
      _ = _ := by
        rw [show 2*C₀*ν/s = (2*C₀)*(ν/s) by ring,
          Real.sqrt_mul (show 0 ≤ 2*C₀ by positivity) (ν/s)]
        ring
  have hscale : (k : ℝ) ≤ Real.sqrt (2*C₀*ν/s)*((M*k : ℕ) : ℝ) := by
    simpa only [one_mul, mul_assoc, Nat.cast_mul] using mul_le_mul_of_nonneg_right hscale₀ hk₀.le
  have ht : t ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hs₀).ne'
  have hts : t^2 = s⁻¹ := by dsimp only [t]; rw [inv_pow, Real.sq_sqrt hs₀.le]
  have hgm : 0 ≤ gm := by
    rw [← hstat (⟨0, hN⟩, ⟨0, hN⟩)]
    exact integral_nonneg (fun ω => dualCellEnergy_nonneg _ _ _ hν _)
  obtain ⟨hsmall, hd, hbound⟩ := hconstants δ ε Mn (ν⁻¹*Hn) bad (‖p‖^2) gn gm hδ hδle
    (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_nonneg _) (sq_nonneg _) hgm
  have hsmall' : 32*((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ) ≤ 1/4 := by
    simpa only [δ, div_eq_mul_inv, mul_assoc] using hsmall
  have h := integral_fixedCutoff_contraction N M k hN hM hk μ hL hsmall'
    ν hν hs hC₀.le ht hts p gm g hg G hG hH hM₂ hAfine hscale hstat hErr₂ herror (hd.trans_lt (by norm_num))
  have hh := hbound (by simpa only [gn, δ, Mn, Hn, bad, mul_assoc, add_assoc] using h)
  change _ ≤ θ*gm + C*ε^2*‖p‖^2 + C*(1+Mn)*‖p‖^2*(δ*(1+ν⁻¹*Hn)+bad)
  exact hh.trans (by
    have hc : A ≤ C := le_max_left _ _
    have h₁ : A*ε^2*‖p‖^2 ≤ C*ε^2*‖p‖^2 := by gcongr
    have h₂ : A*(1+Mn)*‖p‖^2*(δ*(1+ν⁻¹*Hn)+bad) ≤
        C*(1+Mn)*‖p‖^2*(δ*(1+ν⁻¹*Hn)+bad) := by gcongr
    linarith only [h₁, h₂])

end
end SquareIce.FiniteCell.Grid
