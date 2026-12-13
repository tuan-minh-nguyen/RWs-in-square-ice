import SquareIce.Analysis.Contraction.MeasurableFixedCutoff

/-!
# Uniform constants for the fixed-cutoff contraction

The scale assumptions use the ratios of side lengths. We can therefore
specialize the estimate to the triadic squares of Section 5.3.
-/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace SquareIce.FiniteCell.Grid

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.InfiniteVolume.StationaryCellTrial

noncomputable section

universe u

/-- The fixed-cutoff contraction constants can be chosen uniformly over all
sufficiently small ratios of the middle side length to the outer side length. -/
theorem exists_fixedCutoff_uniform_constants {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ δ₀ C θ : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (δ ε M H b q E E₀ : ℝ), 0 ≤ δ → δ ≤ δ₀ → 0 ≤ M → 0 ≤ H →
        0 ≤ b → 0 ≤ q → 0 ≤ E₀ →
      let u := 200 * Real.sqrt (8*C₀) + 64
      let a := 1600 * Real.sqrt (8*C₀)
      let K := 16 + a ^ 2 * C₀ / 2
      let D := K + 1/2 - 4*u*δ
      32*δ ≤ 1/4 ∧ 4*u*δ ≤ 1/4 ∧
      (E ≤ (K/D)*E₀ + (a^2/2*(ε^2*q) + 16*u*δ*H*M*q + 32*M*q*b)/D →
        E ≤ θ*E₀ + C*ε^2*q + C*(1+M)*q*(δ*(1+H)+b)) := by
  let u := 200 * Real.sqrt (8*C₀) + 64
  let a := 1600 * Real.sqrt (8*C₀)
  let K := 16 + a ^ 2 * C₀ / 2
  let C := max (2*a^2) (max (64*u) 128)
  let δ₀ := min (1/128) (1/(16*u))
  let θ := K/(K+1/4)
  have hu : 0 < u := by dsimp only [u]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 128)
    ((le_max_right _ _).trans (le_max_right _ _))
  have hθ : 0 < θ := div_pos hK (by positivity)
  have hθ₁ : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨δ₀, C, θ, lt_min (by norm_num) (one_div_pos.mpr (by positivity)), hC, hθ, hθ₁, ?_⟩
  intro δ ε M H b q E E₀ hδ hδ₀ hM hH hb hq hE₀
  dsimp only
  have hsmall := hδ₀.trans (min_le_left _ _)
  have hsize := (le_div_iff₀ (show 0 < 16*u by positivity)).mp (hδ₀.trans (min_le_right _ _))
  have hd : 4*u*δ ≤ 1/4 := by nlinarith only [hsize]
  refine ⟨by linarith only [hsmall], hd, ?_⟩
  intro hp
  let d := K + 1/2 - 4*u*δ
  let R := a^2/2*(ε^2*q) + 16*u*δ*H*M*q + 32*M*q*b
  have hd₀ : K+1/4 ≤ d := by dsimp only [d]; linarith only [hd]
  have hdpos : 0 < d := (by positivity : 0 < K+1/4).trans_le hd₀
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hfirst : (K/d)*E₀ ≤ θ*E₀ :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK.le (by positivity) hd₀) hE₀
  have hsecond : R/d ≤ 4*R := by
    apply (div_le_iff₀ hdpos).2
    have hd₁ : (1/4 : ℝ) ≤ d := (by linarith only [hK] : (1/4 : ℝ) ≤ K+1/4).trans hd₀
    have hm := mul_le_mul_of_nonneg_left hd₁ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hR)
    nlinarith only [hm]
  have hc₁ : 2*a^2 ≤ C := le_max_left _ _
  have hc₂ : 64*u ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₃ : 128 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hmix : δ*H*M*q ≤ (1+M)*q*(δ*(1+H)) := by
    calc
      _ = M*(δ*H)*q := by ring
      _ ≤ (1+M)*(δ*(1+H))*q := by
        gcongr <;> linarith
      _ = _ := by ring
  have hb' : M*q*b ≤ (1+M)*q*b := by gcongr; linarith
  have hR' : 4*R ≤ C*ε^2*q + C*(1+M)*q*(δ*(1+H)+b) := by
    calc
      _ = (2*a^2)*(ε^2*q) + (64*u)*(δ*H*M*q) + 128*(M*q*b) := by dsimp only [R]; ring
      _ ≤ C*(ε^2*q) + C*((1+M)*q*(δ*(1+H))) + C*((1+M)*q*b) := by
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right hc₁ (by positivity))
          (mul_le_mul hc₂ hmix (by positivity) hC.le))
          (mul_le_mul hc₃ hb' (by positivity) hC.le)
      _ = _ := by ring
  exact hp.trans (by linarith only [hfirst, hsecond, hR'])

/-- The fixed-cutoff estimate for measurable heights with constants depending only on
`C₀`. The outer, middle, and fine squares have side lengths `N*M*k`, `M*k`,
and `k`. We can take `N = 3^(n-m)`, `M = 3^(m-a)`, and `k = 3^a`. -/
theorem exists_measurable_fixedCutoff_uniform_contraction {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (b₀ : ℕ) (C θ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
      (ν : ℝ) (hν : 0 < ν) (s : ℝ),
    (hs : ν ≤ s) → (hNlarge : 3 ^ b₀ ≤ N) → (hMlarge : C * s / ν ≤ (M : ℝ)) →
    ∀ (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ),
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

/-- The finite-range fixed-cutoff estimate with constants depending only on
`C₀`. The outer, middle, and fine squares have side lengths `N*M*k`, `M*k`,
and `k`. We can take `N = 3^(n-m)`, `M = 3^(m-a)`, and `k = 3^a`. -/
theorem exists_finiteRange_fixedCutoff_uniform_contraction {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ (b₀ : ℕ) (C θ : ℝ), 1 ≤ b₀ ∧ 0 < C ∧ 0 < θ ∧ θ < 1 ∧
    ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (N M k : ℕ) (hN : 0 < N) (hM : 0 < M) (hk : 0 < k)
      (ν : ℝ) (hν : 0 < ν) (s : ℝ),
    (hs : ν ≤ s) → (hNlarge : 3 ^ b₀ ≤ N) → (hMlarge : C * s / ν ≤ (M : ℝ)) →
    ∀ (ε : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ),
    let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
    let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
    let V := smallSquare k hk
    let restrict := restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
    let t := (Real.sqrt s)⁻¹
    ∀ (g : FiniteRangeMap Ω (Face U → ℝ)) (G : Set Ω), MeasurableSet G →
    (∀ ω ∈ G, ∀ (q : Fin N × Fin N) (j : Fin M × Fin M) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator V (restrictTileFace M k hM hk j (restrict q (g.toFun ω))))
        (datumConstant V) (potZero V) (solZero V) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2)) →
    (∀ q : Fin N × Fin N, (∫ ω, dualCellEnergy Q (restrict q (g.toFun ω)) ν hν
      (datumDiagonalScale t (pair p p)) ∂μ) = gm) →
    (∀ q : Fin N × Fin N,
      (∫ ω, ‖normalizedCellCoarse Q (restrict q (g.toFun ω)) ν hν t -
        ContinuousLinearMap.id ℝ Datum2‖ ^ 2 ∂μ) ≤ ε ^ 2) →
    let gn := ∫ ω, dualCellEnergy U (g.toFun ω) ν hν (datumDiagonalScale t (pair p p)) ∂μ
    let Mn := Real.sqrt (∫ ω, ‖normalizedCellCoarse U (g.toFun ω) ν hν t‖ ^ 2 ∂μ)
    let Hn := Real.sqrt (∫ ω, (cellHeightMaximum U (g.toFun ω)) ^ 2 ∂μ)
    gn ≤ θ*gm + C*ε^2*‖p‖^2 + C*(1+Mn)*‖p‖^2*
      (((M*k : ℕ) : ℝ)/((N*(M*k) : ℕ) : ℝ)*(1+ν⁻¹*Hn)+Real.sqrt (μ.real Gᶜ)) := by
  obtain ⟨b, C, θ, hb, hC, hθ, hθ₁, h⟩ :=
    exists_measurable_fixedCutoff_uniform_contraction.{u} hC₀
  refine ⟨b, C, θ, hb, hC, hθ, hθ₁, ?_⟩
  intro Ω _ μ _ N M k hN hM hk ν hν s hs hNlarge hMlarge ε p gm
  dsimp only
  intro g G hG hAfine hstat herror
  let U := largeSquare N (M*k) hN (Nat.mul_pos hM hk)
  let Q := smallSquare (M*k) (Nat.mul_pos hM hk)
  let restrict := restrictTileFace N (M*k) hN (Nat.mul_pos hM hk)
  let t := (Real.sqrt s)⁻¹
  exact h μ N M k hN hM hk ν hν s hs hNlarge hMlarge ε p gm
    g.toFun g.measurable_toFun.aemeasurable G hG
    (g.memLp_comp 2 (cellHeightMaximum U))
    (g.memLp_comp 2 (fun v => ‖normalizedCellCoarse U v ν hν t‖))
    hAfine hstat (fun q => g.memLp_comp 2 (fun v =>
      ‖normalizedCellCoarse Q (restrict q v) ν hν t - ContinuousLinearMap.id ℝ Datum2‖))
    herror

end
end SquareIce.FiniteCell.Grid
