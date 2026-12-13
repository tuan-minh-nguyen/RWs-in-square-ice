import SquareIce.Analysis.Contraction.LocalizedExpectation

/-!
# Common-measure expectation assembly for the one-scale contraction

The good event carries the two actual Poincare estimates and the local
coarse-operator bound. The complementary event is controlled only by the
polynomial-cutoff energy bound. All probability estimates below use the
original measure; no product law or conditional independence is introduced.
-/

namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal
noncomputable section

private theorem integral_sqrt_mul_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Ω → ℝ}
    (hAi : Integrable A μ) (hBi : Integrable B μ)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) :
    (∫ ω, Real.sqrt (A ω) * Real.sqrt (B ω) ∂μ) ≤
      Real.sqrt (∫ ω, A ω ∂μ) * Real.sqrt (∫ ω, B ω ∂μ) := by
  let X : Ω → ℝ := fun ω => Real.sqrt (A ω)
  let Y : Ω → ℝ := fun ω => Real.sqrt (B ω)
  have hXmeas : AEStronglyMeasurable X μ :=
    hAi.aemeasurable.sqrt.aestronglyMeasurable
  have hYmeas : AEStronglyMeasurable Y μ :=
    hBi.aemeasurable.sqrt.aestronglyMeasurable
  have hXsq : (fun ω => X ω ^ 2) = A := by
    funext ω
    exact Real.sq_sqrt (hA0 ω)
  have hYsq : (fun ω => Y ω ^ 2) = B := by
    funext ω
    exact Real.sq_sqrt (hB0 ω)
  have hX : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq hXmeas).2 (hXsq ▸ hAi)
  have hY : MemLp Y 2 μ :=
    (memLp_two_iff_integrable_sq hYmeas).2 (hYsq ▸ hBi)
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := X) (g := Y)
    (ae_of_all _ (fun ω => Real.sqrt_nonneg _))
    (ae_of_all _ (fun ω => Real.sqrt_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hX)
    (by simpa only [ENNReal.ofReal_ofNat] using hY)
  have hXpow : (fun ω => X ω ^ (2 : ℝ)) = A := by
    funext ω
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hA0 ω)
  have hYpow : (fun ω => Y ω ^ (2 : ℝ)) = B := by
    funext ω
    rw [Real.rpow_two]
    exact Real.sq_sqrt (hB0 ω)
  rw [hXpow, hYpow, show (1 / (2 : ℝ)) = 1 / 2 by rfl,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  exact hcs

private theorem integrable_indicator_sqrt_mul_and_integral_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Set Ω) (hG : MeasurableSet G) {A B : Ω → ℝ}
    (hAi : Integrable A μ) (hBi : Integrable (G.indicator B) μ)
    (hA0 : ∀ ω, 0 ≤ A ω) (hB0 : ∀ ω, 0 ≤ B ω) :
    Integrable (G.indicator (fun ω => Real.sqrt (A ω) * Real.sqrt (B ω))) μ ∧
    (∫ ω, G.indicator (fun ω => Real.sqrt (A ω) * Real.sqrt (B ω)) ω ∂μ) ≤
      Real.sqrt (∫ ω, G.indicator A ω ∂μ) *
        Real.sqrt (∫ ω, G.indicator B ω ∂μ) := by
  have hAi' : Integrable (G.indicator A) μ := hAi.indicator hG
  have hA0' : ∀ ω, 0 ≤ G.indicator A ω := by
    intro ω
    by_cases hω : ω ∈ G <;> simp [hω, hA0]
  have hB0' : ∀ ω, 0 ≤ G.indicator B ω := by
    intro ω
    by_cases hω : ω ∈ G <;> simp [hω, hB0]
  have hX2 : MemLp (fun ω => Real.sqrt (G.indicator A ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      hAi'.aemeasurable.sqrt.aestronglyMeasurable).2
    apply hAi'.congr
    filter_upwards [] with ω
    exact (Real.sq_sqrt (hA0' ω)).symm
  have hY2 : MemLp (fun ω => Real.sqrt (G.indicator B ω)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      hBi.aemeasurable.sqrt.aestronglyMeasurable).2
    apply hBi.congr
    filter_upwards [] with ω
    exact (Real.sq_sqrt (hB0' ω)).symm
  have hprod : Integrable (fun ω => Real.sqrt (G.indicator A ω) *
      Real.sqrt (G.indicator B ω)) μ := hX2.integrable_mul hY2
  have h := integral_sqrt_mul_le hAi' hBi hA0' hB0'
  have hleft : (fun ω => Real.sqrt (G.indicator A ω) *
      Real.sqrt (G.indicator B ω)) =
      G.indicator (fun ω => Real.sqrt (A ω) * Real.sqrt (B ω)) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [hω]
  rw [hleft] at hprod h
  exact ⟨hprod,h⟩

private theorem integral_indicator_mul_le_sqrt_sq
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (G : Set Ω) (hG : MeasurableSet G) {X Y : Ω → ℝ}
    (hX2 : MemLp X 2 μ) (hY2 : MemLp Y 2 μ)
    (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) :
    (∫ ω, G.indicator (fun ω => X ω * Y ω) ω ∂μ) ≤
      Real.sqrt (∫ ω, G.indicator (fun ω => X ω ^ 2) ω ∂μ) *
        Real.sqrt (∫ ω, G.indicator (fun ω => Y ω ^ 2) ω ∂μ) := by
  let W : Ω → ℝ := G.indicator X
  let Z : Ω → ℝ := G.indicator Y
  have hW0 : 0 ≤ᵐ[μ] W := ae_of_all _ (fun ω => by
    by_cases hω : ω ∈ G <;> simp [W, hω, hX0])
  have hZ0 : 0 ≤ᵐ[μ] Z := ae_of_all _ (fun ω => by
    by_cases hω : ω ∈ G <;> simp [Z, hω, hY0])
  have hW2 : MemLp W 2 μ := hX2.indicator hG
  have hZ2 : MemLp Z 2 μ := hY2.indicator hG
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := W) (g := Z) hW0 hZ0
    (by simpa only [ENNReal.ofReal_ofNat] using hW2)
    (by simpa only [ENNReal.ofReal_ofNat] using hZ2)
  have hleft : (fun ω => W ω * Z ω) =
      G.indicator (fun ω => X ω * Y ω) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [W, Z, hω]
  have hWpow : (fun ω => W ω ^ (2 : ℝ)) =
      G.indicator (fun ω => X ω ^ 2) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [W, hω]
  have hZpow : (fun ω => Z ω ^ (2 : ℝ)) =
      G.indicator (fun ω => Y ω ^ 2) := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [Z, hω]
  rw [hleft, hWpow, hZpow, show (1 / (2 : ℝ)) = 1 / 2 by rfl,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  exact hcs

variable (N r : ℕ) (hN : 0 < N) (hr : 0 < r)

/-- The polynomial-cutoff dual energy has exactly the two bounds used on
the complementary event. -/
theorem polynomial_cutoff_localized_dualEnergy_bounds
    (hL : 2 ≤ N*r) (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    let U := largeSquare N r hN hr
    let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
    let W := cellDualGradient U g ν hν P
    0 ≤ ν*localizedEdgeEnergy U χ W ∧
      ν*localizedEdgeEnergy U χ W ≤ 4*dualCellEnergy U g ν hν P := by
  dsimp only
  let U := largeSquare N r hN hr
  let χ := squareCutoff (N*r) (Nat.mul_pos hN hr)
  let W := cellDualGradient U g ν hν P
  have hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 4 :=
    squareCutoff_bounds (N*r) (Nat.mul_pos hN hr) hL
  constructor
  · exact mul_nonneg hν.le (localizedEdgeEnergy_nonneg U χ W hχ)
  · have h := mul_le_mul_of_nonneg_left
      (localizedEdgeEnergy_le U χ W hχ) hν.le
    change ν*localizedEdgeEnergy U χ W ≤ 4*(ν*‖W‖^2)
    nlinarith only [h]

private theorem tileActualFluxEnergy_eq_normalized
    (g : Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) {t s : ℝ} (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) :
    tileActualFluxEnergy N r hN hr g ν hν t p =
      s⁻¹*(∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖datumMean (smallSquare r hr)
          (adjointFlux ν (streamOperator (smallSquare r hr)
            (restrictTileFace N r hN hr q g))
          (restrictTileEdge N r hN hr q
            (cellDualGradient (largeSquare N r hN hr) g ν hν
              (datumDiagonalScale t (pair p p)))))‖^2) := by
  unfold tileActualFluxEnergy
  simp_rw [hts]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  ring

/-- The deterministic localized-adjoint estimate written entirely in the
actual normalized dual-energy and normalized-flux random variables. -/
theorem polynomial_cutoff_localized_adjoint_dualEnergy_le
    (hL : 2 ≤ N*r) (ν : ℝ) (hν : 0 < ν) {s H C : ℝ}
    (hs : ν ≤ s) (hC : 0 ≤ C) (hH : 0 ≤ H)
    {t : ℝ} (hts : t^2 = s⁻¹) (p : EuclideanSpace ℝ (Fin 2))
    (g : Face (largeSquare N r hN hr) → ℝ)
    (hg : ∀ x, |g x| ≤ H)
    (z : Vertex (largeSquare N r hN hr) → ℝ)
    (hz : gradient (largeSquare N r hN hr) z =
      cellDualGradient (largeSquare N r hN hr) g ν hν
        (datumDiagonalScale t (pair p p)))
    (hglobal : vertexInner (largeSquare N r hN hr) z z ≤
      C^2*((N*r : ℕ) : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2)
    (hlocal : (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))
        (fun x => restrictTileVertex N r hN hr q z x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q z))) ≤
      C^2*(r : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) z‖^2) :
    ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) g ν hν
        (datumDiagonalScale t (pair p p))) ≤
    200*C*Real.sqrt (dualCellEnergy (largeSquare N r hN hr) g ν hν
      (datumDiagonalScale t (pair p p)))*
      Real.sqrt (tileActualFluxEnergy N r hN hr g ν hν t p)+
    (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*(1+2*H/ν)*
      dualCellEnergy (largeSquare N r hN hr) g ν hν
        (datumDiagonalScale t (pair p p)) := by
  have hw : gradient (largeSquare N r hN hr) z ∈
      adjointHarmonic ν (streamOperator (largeSquare N r hN hr) g)
        (pot (largeSquare N r hN hr)) (potZero (largeSquare N r hN hr)) := by
    rw [hz]
    exact cellDualGradient_harmonic _ _ _ _ _
  have h := polynomial_cutoff_localized_adjoint_le N r hN hr hL ν hν
    hs hC hH g hg z hw hglobal hlocal
  dsimp only at h
  rw [hz] at h
  rw [tileActualFluxEnergy_eq_normalized N r hN hr g ν hν hts p]
  simpa only [dualCellEnergy,mul_assoc] using h

/-- Expected one-scale localization on the original common measure.  The
first square-root factor is supported on the good event, and the last term
is the exact complementary-event second-moment tail. -/
theorem integral_polynomial_cutoff_localized_adjoint_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*r) (ν : ℝ) (hν : 0 < ν) {s C C₀ ε : ℝ}
    (hs : ν ≤ s) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2))
    (g : Ω → Face (largeSquare N r hN hr) → ℝ) (H : Ω → ℝ)
    (z : Ω → Vertex (largeSquare N r hN hr) → ℝ)
    (G : Set Ω) (hG : MeasurableSet G)
    (hg : ∀ ω x, |g ω x| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hz : ∀ ω, gradient (largeSquare N r hN hr) (z ω) =
      cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    (hglobal : ∀ ω ∈ G, vertexInner (largeSquare N r hN hr) (z ω) (z ω) ≤
      C^2*((N*r : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hlocal : ∀ ω ∈ G, (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))) ≤
      C^2*(r : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hE2 : MemLp (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) 2 μ)
    (hH2 : MemLp H 2 μ)
    (hFInt : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N r hN hr (g ω) ν hν t p)) μ)
    (hLInt : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))) μ)
    (hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (hgapInt : Integrable (fun ω => tileCoarseGap N r hN hr (g ω) ν hν
      (datumDiagonalScale t (pair p p))) μ)
    (herrInt : Integrable (fun ω =>
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) μ)
    (herror : (∫ ω,∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
        ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ) ≤ ε^2) :
    let E := fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let L := fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    let D := fun ω => tileCoarseGap N r hN hr (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let gn := ∫ ω,E ω ∂μ
    (∫ ω,L ω ∂μ) ≤
      200*C*Real.sqrt gn*Real.sqrt
        (4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2)+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*
        (gn+2*ν⁻¹*Real.sqrt (∫ ω,H ω^2 ∂μ)*
          Real.sqrt (∫ ω,E ω^2 ∂μ))+
      4*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ) := by
  dsimp only
  let U := largeSquare N r hN hr
  let P := datumDiagonalScale t (pair p p)
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let F := fun ω => tileActualFluxEnergy N r hN hr (g ω) ν hν t p
  let L := fun ω => ν*localizedEdgeEnergy U
    (squareCutoff (N*r) (Nat.mul_pos hN hr))
    (cellDualGradient U (g ω) ν hν P)
  let D := fun ω => tileCoarseGap N r hN hr (g ω) ν hν P
  let gn := ∫ ω,E ω ∂μ
  change MemLp E 2 μ at hE2
  change Integrable (G.indicator F) μ at hFInt
  change Integrable L μ at hLInt
  change Integrable D μ at hgapInt
  change (∫ ω,L ω ∂μ) ≤ _
  have hs0 : 0 < s := hν.trans_le hs
  have hE0 : ∀ ω, 0 ≤ E ω := fun ω => dualCellEnergy_nonneg U (g ω) ν hν P
  have hF0 : ∀ ω, 0 ≤ F ω := by
    intro ω
    unfold F tileActualFluxEnergy
    exact Finset.sum_nonneg fun q _ =>
      mul_nonneg (tileMass_nonneg N r hN hr) (by positivity)
  have hL0 : ∀ ω, 0 ≤ L ω := by
    intro ω
    exact (polynomial_cutoff_localized_dualEnergy_bounds N r hN hr hL
      (g ω) ν hν P).1
  have hL4 : ∀ ω, L ω ≤ 4*E ω := by
    intro ω
    exact (polynomial_cutoff_localized_dualEnergy_bounds N r hN hr hL
      (g ω) ν hν P).2
  have hEInt : Integrable E μ := hE2.integrable (by norm_num)
  have hE2Int : Integrable (fun ω => E ω^2) μ :=
    (memLp_two_iff_integrable_sq hE2.aestronglyMeasurable).1 hE2
  have hH2Int : Integrable (fun ω => H ω^2) μ :=
    (memLp_two_iff_integrable_sq hH2.aestronglyMeasurable).1 hH2
  have hFlux : (∫ ω,G.indicator F ω ∂μ) ≤
      4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2 :=
    integral_tileActualFluxEnergy_indicator_le N r hN hr μ g ν hν ht hs0 hts
      hC₀ p G hA hgapInt herrInt herror
  have hprod := integrable_indicator_sqrt_mul_and_integral_le G hG hEInt hFInt hE0 hF0
  have hGEInt : Integrable (G.indicator E) μ := hEInt.indicator hG
  have hHEInt : Integrable (G.indicator (fun ω => H ω*E ω)) μ := by
    have hi := hH2.integrable_mul (hE2.indicator hG)
    apply hi.congr
    filter_upwards [] with ω
    by_cases hω : ω ∈ G <;> simp [hω]
  have hgood (ω : Ω) : G.indicator L ω ≤
      200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω+
      (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
        G.indicator (fun ω => H ω*E ω) ω := by
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have hd := polynomial_cutoff_localized_adjoint_dualEnergy_le N r hN hr
        hL ν hν hs hC (hH0 ω) hts p (g ω) (hg ω) (z ω) (hz ω)
        (hglobal ω hω) (hlocal ω hω)
      change L ω ≤ 200*C*Real.sqrt (E ω)*Real.sqrt (F ω)+
        (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*(1+2*H ω/ν)*E ω at hd
      convert hd using 1
      ring
    · simp [Set.indicator_of_notMem hω]
  have hgoodRInt : Integrable (fun ω =>
      200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω+
      (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
        G.indicator (fun ω => H ω*E ω) ω) μ :=
    ((hprod.1.const_mul _).add (hGEInt.const_mul _)).add (hHEInt.const_mul _)
  have hiGood := integral_mono (hLInt.indicator hG) hgoodRInt hgood
  have hgoodMean : (∫ ω,
      200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω+
      (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
        G.indicator (fun ω => H ω*E ω) ω ∂μ) =
      200*C*(∫ ω,G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω ∂μ)+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*(∫ ω,G.indicator E ω ∂μ)+
      (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
        (∫ ω,G.indicator (fun ω => H ω*E ω) ω ∂μ) := by
    have haddOuter : (∫ ω,
        (200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
        (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω)+
        (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
          G.indicator (fun ω => H ω*E ω) ω ∂μ) =
        (∫ ω,200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
          (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω ∂μ)+
        (∫ ω,(2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
          G.indicator (fun ω => H ω*E ω) ω ∂μ) :=
      integral_add ((hprod.1.const_mul _).add (hGEInt.const_mul _)) (hHEInt.const_mul _)
    have haddInner : (∫ ω,200*C*G.indicator
          (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω+
        (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω ∂μ) =
        (∫ ω,200*C*G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω ∂μ)+
        (∫ ω,(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*G.indicator E ω ∂μ) :=
      integral_add (hprod.1.const_mul _) (hGEInt.const_mul _)
    rw [haddOuter,haddInner,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [hgoodMean] at hiGood
  have hGEmean : (∫ ω,G.indicator E ω ∂μ) ≤ gn := by
    apply integral_mono hGEInt hEInt
    intro ω
    by_cases hω : ω ∈ G <;> simp [hω, hE0]
  have hE0Int : 0 ≤ gn := integral_nonneg hE0
  have hprodBound : (∫ ω,G.indicator (fun ω => Real.sqrt (E ω)*Real.sqrt (F ω)) ω ∂μ) ≤
      Real.sqrt gn*Real.sqrt (4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2) := by
    calc
      _ ≤ Real.sqrt (∫ ω,G.indicator E ω ∂μ)*
          Real.sqrt (∫ ω,G.indicator F ω ∂μ) := hprod.2
      _ ≤ Real.sqrt gn*Real.sqrt (∫ ω,G.indicator F ω ∂μ) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hGEmean) (Real.sqrt_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hFlux) (Real.sqrt_nonneg _)
  have hHEbound : (∫ ω,G.indicator (fun ω => H ω*E ω) ω ∂μ) ≤
      Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ) := by
    have hh := integral_indicator_mul_le_sqrt_sq G hG hH2 hE2 hH0 hE0
    have hHle : (∫ ω,G.indicator (fun ω => H ω^2) ω ∂μ) ≤ ∫ ω,H ω^2 ∂μ := by
      apply integral_mono (hH2Int.indicator hG) hH2Int
      intro ω
      by_cases hω : ω ∈ G <;> simp [hω, sq_nonneg]
    have hEle : (∫ ω,G.indicator (fun ω => E ω^2) ω ∂μ) ≤ ∫ ω,E ω^2 ∂μ := by
      apply integral_mono (hE2Int.indicator hG) hE2Int
      intro ω
      by_cases hω : ω ∈ G <;> simp [hω, sq_nonneg]
    exact hh.trans (mul_le_mul (Real.sqrt_le_sqrt hHle) (Real.sqrt_le_sqrt hEle)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hgoodFinal : (∫ ω,G.indicator L ω ∂μ) ≤
      200*C*(Real.sqrt gn*Real.sqrt (4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2))+
      (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*gn+
      (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
        (Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)) := by
    have h1 := mul_le_mul_of_nonneg_left hprodBound (by positivity : 0 ≤ 200*C)
    have h2 := mul_le_mul_of_nonneg_left hGEmean
      (by positivity : 0 ≤ (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ)))
    have h3 := mul_le_mul_of_nonneg_left hHEbound
      (by positivity : 0 ≤ 2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)
    linarith only [hiGood,h1,h2,h3]
  have hbadPoint (ω : Ω) : Gᶜ.indicator L ω ≤ Gᶜ.indicator (fun ω => 4*E ω) ω := by
    by_cases hω : ω ∈ G
    · simp [hω]
    · simp [hω, hL4]
  have hbadInt : Integrable (Gᶜ.indicator (fun ω => 4*E ω)) μ :=
    (hEInt.const_mul 4).indicator hG.compl
  have hiBad := integral_mono (hLInt.indicator hG.compl) hbadInt hbadPoint
  have hbadMean : (∫ ω,Gᶜ.indicator (fun ω => 4*E ω) ω ∂μ) =
      4*(∫ ω,Gᶜ.indicator E ω ∂μ) := by
    rw [show Gᶜ.indicator (fun ω => 4*E ω) =
      (fun ω => 4*Gᶜ.indicator E ω) by
      funext ω
      by_cases hω : ω ∈ Gᶜ <;> simp [hω]]
    exact integral_const_mul _ _
  rw [hbadMean] at hiBad
  have hEB := integral_indicator_mul_le_sqrt_sq Gᶜ hG.compl hE2 (memLp_const 1)
    hE0 (fun _ => zero_le_one)
  have hone : (∫ ω,Gᶜ.indicator (fun ω => (1 : ℝ)^2) ω ∂μ) = μ.real Gᶜ := by
    rw [show (fun _ : Ω => (1 : ℝ)^2) = (1 : Ω → ℝ) by funext ω; simp]
    exact integral_indicator_one hG.compl
  simp only [mul_one] at hEB
  rw [hone] at hEB
  have hEleC : (∫ ω,Gᶜ.indicator (fun ω => E ω^2) ω ∂μ) ≤ ∫ ω,E ω^2 ∂μ := by
    apply integral_mono (hE2Int.indicator hG.compl) hE2Int
    intro ω
    by_cases hω : ω ∈ Gᶜ <;> simp [hω, sq_nonneg]
  have hEB' : (∫ ω,Gᶜ.indicator E ω ∂μ) ≤
      Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ) :=
    hEB.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hEleC) (Real.sqrt_nonneg _))
  have hbadFinal : (∫ ω,Gᶜ.indicator L ω ∂μ) ≤
      4*(Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)) := by
    have hh := mul_le_mul_of_nonneg_left hEB' (by norm_num : (0 : ℝ) ≤ 4)
    linarith only [hiBad,hh]
  have hsplit : L = G.indicator L + Gᶜ.indicator L := by
    funext ω
    by_cases hω : ω ∈ G <;> simp [hω]
  calc
    (∫ ω,L ω ∂μ) = (∫ ω,(G.indicator L+Gᶜ.indicator L) ω ∂μ) :=
      congrArg (fun X : Ω → ℝ => ∫ ω,X ω ∂μ) hsplit
    _ = (∫ ω,G.indicator L ω ∂μ)+(∫ ω,Gᶜ.indicator L ω ∂μ) :=
      integral_add (hLInt.indicator hG) (hLInt.indicator hG.compl)
    _ ≤ 200*C*(Real.sqrt gn*Real.sqrt
          (4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2))+
        (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*gn+
        (2*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))/ν)*
          (Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ))+
        4*(Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)) :=
      add_le_add hgoodFinal hbadFinal
    _ = _ := by ring

/-- Stationarity identifies the expectation of the exact coarse gap with
`gm-gn`; no monotonicity or replacement law is assumed. -/
theorem integral_tileCoarseGap_eq_of_stationary
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (gm : ℝ)
    (hE : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P ∂μ)=gm)
    (hglobal : Integrable (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P) μ) :
    (∫ ω,tileCoarseGap N r hN hr (g ω) ν hν P ∂μ) =
      gm-(∫ ω,dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P ∂μ) := by
  let S := fun ω => ∑ q : Fin N × Fin N,tileMass N r hN hr*
    dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P
  have hSInt : Integrable S μ :=
    integrable_finsetSum _ (fun q _ => (hE q).const_mul (tileMass N r hN hr))
  have hSmean : (∫ ω,S ω ∂μ) = gm := by
    dsimp only [S]
    rw [integral_finsetSum Finset.univ]
    · simp_rw [integral_const_mul,hstat]
      rw [← Finset.sum_mul,sum_tileMass N r hN hr,one_mul]
    · intro q _
      exact (hE q).const_mul (tileMass N r hN hr)
  have he : (fun ω => tileCoarseGap N r hN hr (g ω) ν hν P) =
      fun ω => S ω-dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν P := by
    funext ω
    exact tileCoarseGap_eq_dualEnergy_sub N r hN hr (g ω) ν hν P
  rw [he,integral_sub hSInt hglobal,hSmean]

private theorem scalar_contraction_with_linear_term
    {g g0 e R a k B d : ℝ}
    (hg : 0 ≤ g) (hgg : g ≤ g0) (he : 0 ≤ e)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hd : d < 1/2)
    (h : g ≤ a*Real.sqrt g*Real.sqrt (k*(g0-g)+e)+B*(g0-g)+d*g+R) :
    let K := B+a^2*k/2
    g ≤ (K/(K+1/2-d))*g0+(a^2/2*e+R)/(K+1/2-d) := by
  dsimp only
  let K := B+a^2*k/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hden : 0 < K+1/2-d := by dsimp [K]; nlinarith
  have hge : 0 ≤ k*(g0-g)+e := by positivity
  have hs := sq_nonneg (Real.sqrt g-a*Real.sqrt (k*(g0-g)+e))
  have hy : a*Real.sqrt g*Real.sqrt (k*(g0-g)+e) ≤
      g/2+a^2*(k*(g0-g)+e)/2 := by
    have h1 := Real.sq_sqrt hg
    have h2 := Real.sq_sqrt hge
    calc
      _ ≤ ((Real.sqrt g)^2+(a*Real.sqrt (k*(g0-g)+e))^2)/2 := by
        nlinarith only [hs]
      _ = _ := by rw [mul_pow,h1,h2]; ring
  have hlin : (K+1/2-d)*g ≤ K*g0+(a^2/2*e+R) := by
    dsimp only [K]
    nlinarith only [h,hy]
  rw [div_mul_eq_mul_div,← add_div]
  apply (le_div_iff₀ hden).mpr
  change g*(K+1/2-d) ≤ K*g0+(a^2/2*e+R)
  simpa only [mul_comm g] using hlin

/-- The complete fixed-cell, common-measure contraction step.  All inputs are
on one probability measure and one nested partition.  This is deliberately a
one-scale statement, not a changing-cell induction or a rate theorem. -/
theorem integral_polynomial_cutoff_dualEnergy_contraction
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hL : 2 ≤ N*r) (hsmall : 32*(r : ℝ)/((N*r : ℕ) : ℝ) ≤ 1/4)
    (ν : ℝ) (hν : 0 < ν) {s C C₀ ε : ℝ}
    (hs : ν ≤ s) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    {t : ℝ} (ht : t ≠ 0) (hts : t^2 = s⁻¹)
    (p : EuclideanSpace ℝ (Fin 2)) (gm : ℝ)
    (g : Ω → Face (largeSquare N r hN hr) → ℝ) (H : Ω → ℝ)
    (z : Ω → Vertex (largeSquare N r hN hr) → ℝ)
    (G : Set Ω) (hG : MeasurableSet G)
    (hg : ∀ ω x, |g ω x| ≤ H ω) (hH0 : ∀ ω, 0 ≤ H ω)
    (hz : ∀ ω, gradient (largeSquare N r hN hr) (z ω) =
      cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))
    (hglobal : ∀ ω ∈ G, vertexInner (largeSquare N r hN hr) (z ω) (z ω) ≤
      C^2*((N*r : ℕ) : ℝ)^2*(ν/s)*
        ‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hlocal : ∀ ω ∈ G, (∑ q : Fin N × Fin N,tileMass N r hN hr*
      vertexInner (smallSquare r hr)
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))
        (fun x => restrictTileVertex N r hN hr q (z ω) x-
          vertexMean (smallSquare r hr) (restrictTileVertex N r hN hr q (z ω)))) ≤
      C^2*(r : ℝ)^2*(ν/s)*‖gradient (largeSquare N r hN hr) (z ω)‖^2)
    (hElocal : ∀ q : Fin N × Fin N, Integrable
      (fun ω => dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν
        (datumDiagonalScale t (pair p p))) μ)
    (hstat : ∀ q : Fin N × Fin N,
      (∫ ω,dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν
        (datumDiagonalScale t (pair p p)) ∂μ)=gm)
    (hglobalInt : Integrable (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) μ)
    (hE2 : MemLp (fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))) 2 μ)
    (hH2 : MemLp H 2 μ)
    (hFInt : Integrable (G.indicator (fun ω =>
      tileActualFluxEnergy N r hN hr (g ω) ν hν t p)) μ)
    (hLInt : Integrable (fun ω => ν*localizedEdgeEnergy (largeSquare N r hN hr)
      (squareCutoff (N*r) (Nat.mul_pos hN hr))
      (cellDualGradient (largeSquare N r hN hr) (g ω) ν hν
        (datumDiagonalScale t (pair p p)))) μ)
    (hA : ∀ ω ∈ G, ∀ (q : Fin N × Fin N) (X : Datum2),
      inner ℝ X (coarseOperator ν hν
        (streamOperator (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)))
        (datumConstant (smallSquare r hr)) (potZero (smallSquare r hr))
        (solZero (smallSquare r hr)) X) ≤
      C₀*(s*‖WithLp.fst X‖^2+s⁻¹*‖WithLp.snd X‖^2))
    (herrInt : Integrable (fun ω =>
      ∑ q : Fin N × Fin N,tileMass N r hN hr*
        ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
          ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2) μ)
    (herror : (∫ ω,∑ q : Fin N × Fin N,tileMass N r hN hr*
      ‖normalizedCellCoarse (smallSquare r hr) (restrictTileFace N r hN hr q (g ω))
        ν hν t-ContinuousLinearMap.id ℝ Datum2‖^2 ∂μ) ≤ ε^2)
    (hd : 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ)) < 1/2) :
    let E := fun ω => dualCellEnergy (largeSquare N r hN hr) (g ω) ν hν
      (datumDiagonalScale t (pair p p))
    let gn := ∫ ω,E ω ∂μ
    let a := 1600*C
    let d := 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))
    let R := 8*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
      Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)+
      16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)
    let K := 16+a^2*C₀/2
    gn ≤ (K/(K+1/2-d))*gm+
      (a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d) := by
  dsimp only
  let U := largeSquare N r hN hr
  let P := datumDiagonalScale t (pair p p)
  let E := fun ω => dualCellEnergy U (g ω) ν hν P
  let L := fun ω => ν*localizedEdgeEnergy U
    (squareCutoff (N*r) (Nat.mul_pos hN hr)) (cellDualGradient U (g ω) ν hν P)
  let D := fun ω => tileCoarseGap N r hN hr (g ω) ν hν P
  let gn := ∫ ω,E ω ∂μ
  let a := 1600*C
  let d := 4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))
  let R := 8*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*ν⁻¹*
    Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ)+
    16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)
  let K := 16+a^2*C₀/2
  change gn ≤ (K/(K+1/2-d))*gm+(a^2/2*(ε^2*‖p‖^2)+R)/(K+1/2-d)
  change MemLp E 2 μ at hE2
  change Integrable E μ at hglobalInt
  change Integrable L μ at hLInt
  have hSInt : Integrable (fun ω => ∑ q : Fin N × Fin N,tileMass N r hN hr*
      dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P) μ :=
    integrable_finsetSum _ (fun q _ => (hElocal q).const_mul (tileMass N r hN hr))
  have hDInt : Integrable D μ := by
    have he : D = fun ω => (∑ q : Fin N × Fin N,tileMass N r hN hr*
        dualCellEnergy (smallSquare r hr) (restrictTileFace N r hN hr q (g ω)) ν hν P)-E ω := by
      funext ω
      exact tileCoarseGap_eq_dualEnergy_sub N r hN hr (g ω) ν hν P
    rw [he]
    exact hSInt.sub hglobalInt
  have hDmean := integral_tileCoarseGap_eq_of_stationary N r hN hr μ g ν hν P gm
    hElocal hstat hglobalInt
  change (∫ ω,D ω ∂μ) = gm-gn at hDmean
  have hLbound := integral_polynomial_cutoff_localized_adjoint_le N r hN hr μ hL ν hν
    hs hC hC₀ ht hts p g H z G hG hg hH0 hz hglobal hlocal hE2 hH2 hFInt hLInt hA
    hDInt herrInt herror
  change (∫ ω,L ω ∂μ) ≤
    200*C*Real.sqrt gn*Real.sqrt (4*C₀*(∫ ω,D ω ∂μ)+4*ε^2*‖p‖^2)+
    (200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*
      (gn+2*ν⁻¹*Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ))+
    4*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ) at hLbound
  rw [hDmean] at hLbound
  have henergy := integral_polynomial_cutoff_dualEnergy_compare N r hN hr μ hL hsmall
    g ν hν P gm hElocal hstat hglobalInt hLInt
  change gn ≤ 4*(∫ ω,L ω ∂μ)+16*(gm-gn) at henergy
  have hgn : 0 ≤ gn := integral_nonneg (fun ω => dualCellEnergy_nonneg U (g ω) ν hν P)
  have hgap : 0 ≤ gm-gn := by
    rw [← hDmean]
    exact integral_nonneg (fun ω => tileCoarseGap_nonneg N r hN hr (g ω) ν hν P)
  have hgg : gn ≤ gm := by linarith
  have h4 := mul_le_mul_of_nonneg_left hLbound (by norm_num : (0 : ℝ) ≤ 4)
  have hrec0 : gn ≤
      800*C*Real.sqrt gn*Real.sqrt (4*C₀*(gm-gn)+4*ε^2*‖p‖^2)+
      4*(200*C+64)*((r : ℝ)/((N*r : ℕ) : ℝ))*
        (gn+2*ν⁻¹*Real.sqrt (∫ ω,H ω^2 ∂μ)*Real.sqrt (∫ ω,E ω^2 ∂μ))+
      16*Real.sqrt (∫ ω,E ω^2 ∂μ)*Real.sqrt (μ.real Gᶜ)+16*(gm-gn) := by
    linarith only [henergy,h4]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hsqrt : Real.sqrt (4*C₀*(gm-gn)+4*ε^2*‖p‖^2) =
      2*Real.sqrt (C₀*(gm-gn)+ε^2*‖p‖^2) := by
    rw [show 4*C₀*(gm-gn)+4*ε^2*‖p‖^2 = 4*(C₀*(gm-gn)+ε^2*‖p‖^2) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),hsqrt4]
  rw [hsqrt] at hrec0
  have hrec : gn ≤ a*Real.sqrt gn*Real.sqrt (C₀*(gm-gn)+ε^2*‖p‖^2)+
      16*(gm-gn)+d*gn+R := by
    dsimp only [a,d,R]
    convert hrec0 using 1
    ring
  exact scalar_contraction_with_linear_term hgn hgg (by positivity : 0 ≤ ε^2*‖p‖^2)
    hC₀ (by norm_num : (0 : ℝ) ≤ 16) hd hrec

end
end SquareIce.FiniteCell.Grid
