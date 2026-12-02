/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.O3ActualInitialEnergy
import SquareIce.InfiniteVolume.NativeO3QmomFourth
import SquareIce.Components.O3FiniteSetMaximum

/-!
# A fixed-offset `celstart` client of the actual initial-energy bound

The old cumulative fixed-phase mean matrix determines the aligned scale.  Its
unnormalized aligned datum is rescaled by the inverse square root of that
scale, giving exactly the datum in `celstart`.  We prove the resulting old
response evaluation and the two exact datum norm identities.  The changing-
cutoff comparison below retains the strict-circuit term and replaces only the
band count by its proved logarithmic-width estimate.  The new response is at
one fixed phase, cell offset and anchor; no offset interchange is hidden.
-/

open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory
open MeasureTheory Filter Set Classical

namespace SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.CompatibleO1
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.ComponentBandBridge.CumulativeFixedPhaseCeliso
open SquareIce.ComponentBandBridge.CumulativeSameField
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CumulativeChangingCellGauge
open SquareIce.ComponentBandBridge.CumulativeChangingCellCircuitTransport
open SquareIce.ComponentBandBridge.O3ActualInitialEnergy
open SquareIce.ComponentBandBridge.O3FiniteSetMaximum
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.RawCumulativeMeanCellCorrection
open SquareIce.CelisoReflection SquareIce.CelisoReflection.GridTranspose
open SquareIce.CelisoReflection.AEObservableResponse
open CellGrid CellGrid.Rect FiniteCell FiniteCell.Grid FiniteCell.Response
open InfiniteVolume.NativeO3QmomFourth

set_option maxHeartbeats 800000
set_option warningAsError true
set_option autoImplicit false

noncomputable section

/-- The datum `(s^(-1/2)p,s^(1/2)p)` in the old aligned normalization. -/
def celstartDatum (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : Datum2 :=
  (Real.sqrt s)⁻¹ • FiniteCell.pair p (s • p)

/-- The inverse-flux scale of the actual old cumulative fixed-phase matrix. -/
def cumulativeCelstartScale
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) : ℝ :=
  meanCellInverseFlux (cumulativeNormalizedMeanCellMatrix D hfinite M σ hNcell ν hν)

/-- The actual old-scale aligned datum used by `celstart`. -/
def cumulativeCelstartDatum
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) : Datum2 :=
  celstartDatum (cumulativeCelstartScale D hfinite M σ hNcell ν hν) p

@[simp] lemma celstartDatum_fst (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    WithLp.fst (celstartDatum s p) = (Real.sqrt s)⁻¹ • p := by
  simp [celstartDatum]

lemma celstartDatum_snd {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2)) :
    WithLp.snd (celstartDatum s p) = Real.sqrt s • p := by
  have hsqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  change (Real.sqrt s)⁻¹ • (s • p) = Real.sqrt s • p
  rw [smul_smul]
  congr 1
  calc
    (Real.sqrt s)⁻¹ * s = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) := by
      rw [Real.mul_self_sqrt hs.le]
    _ = Real.sqrt s := by field_simp

lemma celstartDatum_fst_norm_sq {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) :
    ‖WithLp.fst (celstartDatum s p)‖ ^ 2 = s⁻¹ := by
  rw [celstartDatum_fst, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s)), mul_pow, inv_pow,
    Real.sq_sqrt hs.le, hp, mul_one]

lemma celstartDatum_snd_norm_sq {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ ^ 2 = 1) :
    ‖WithLp.snd (celstartDatum s p)‖ ^ 2 = s := by
  rw [celstartDatum_snd hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg s), mul_pow, Real.sq_sqrt hs.le, hp, mul_one]

/-- The old fixed-phase response at the actual `celstart` datum. -/
theorem integral_cumulativeNormalized_celstartDatum_oldResponse
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (M : ℕ) (σ : Phase) {Ncell : ℕ} (hNcell : 0 < Ncell)
    (ν : ℝ) (hν : 0 < ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1) :
    let U := squareRect Ncell hNcell
    let G := cumulativeAugmentedFaceField D hfinite M
    let mat := cumulativeNormalizedMeanCellMatrix D hfinite M σ hNcell ν hν
    let s := meanCellInverseFlux mat
    let d := meanCellDefect mat
    (∫ a : Environment × GridOffset U,
      inner ℝ (celstartDatum s p)
        (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν
          (celstartDatum s p)) ∂D.π.prod (offsetLaw U)) = 2 + d / 2 := by
  classical
  dsimp only
  let U := squareRect Ncell hNcell
  let G := cumulativeAugmentedFaceField D hfinite M
  let mat := cumulativeNormalizedMeanCellMatrix D hfinite M σ hNcell ν hν
  let s := meanCellInverseFlux mat
  let d := meanCellDefect mat
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν hν
  have hνs : ν ≤ s := hmat.2.2.1
  have hs : 0 < s := hν.trans_le hνs
  have hceliso : (∫ a : Environment × GridOffset U,
      inner ℝ (FiniteCell.pair p (s • p))
        (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν
          (FiniteCell.pair p (s • p))) ∂D.π.prod (offsetLaw U)) =
      2 * s + s * d / 2 := by
    apply joint_fixedPhaseCellCoarse_pair_of_celiso G σ hNcell ν hν
    · intro θ i j
      exact integrable_cumulativeNormalized_observableCoarse_entry
        D hfinite M σ U θ 0 ν hν i j
    · exact hs
    · exact hmat.2.2.2
    · exact hp
  have hsqrt : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  calc
    (∫ a : Environment × GridOffset U,
      inner ℝ (celstartDatum s p)
        (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν
          (celstartDatum s p)) ∂D.π.prod (offsetLaw U)) =
        ((Real.sqrt s)⁻¹) ^ 2 *
          (∫ a : Environment × GridOffset U,
            inner ℝ (FiniteCell.pair p (s • p))
              (CelisoDuality.cellCoarse U (fixedPhaseCellFaceData G σ U a 0) ν hν
                (FiniteCell.pair p (s • p))) ∂D.π.prod (offsetLaw U)) := by
      simp only [celstartDatum, map_smul, real_inner_smul_left,
        real_inner_smul_right, integral_const_mul]
      ring
    _ = ((Real.sqrt s)⁻¹) ^ 2 * (2 * s + s * d / 2) := by rw [hceliso]
    _ = 2 + d / 2 := by
      rw [inv_pow, Real.sq_sqrt hs.le]
      field_simp

/-- **Fixed-offset `celstart` increment with a logarithmic band budget.**
The scale and datum are those of the actual old fixed-phase matrix.  The band
is nonempty (`M < N`), its logarithmic width is admissible with constant `κ`,
and the strict-circuit error is retained verbatim. -/
theorem exists_celstart_fixedOffset_logWidth
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) {M N : ℕ} (hMN : M < N) (σ : Phase)
    {Ncell : ℕ} (hNcell : 0 < Ncell)
    (θ : GridOffset (squareRect Ncell hNcell)) (x : Lattice)
    (ν : ℝ) (hν : 1 ≤ ν) (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (M + 1 : ℝ) ≤ L * (cumulativeCelstartScale D
      (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 2)
    (hcutN : (N + 1 : ℝ) ≤ L * (cumulativeCelstartScale D
      (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 2)
    (κ : ℝ) (hκ : 0 ≤ κ)
    (hwidth : Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log
      (cumulativeCelstartScale D (actualOddFiniteField D E hradius) M σ
        hNcell ν (by linarith)))
    (Cs : ℝ) (hCs : 0 ≤ Cs)
    (hsource : ∀ (y : Lattice) (j : ℕ),
      (∫ ω, sourceDyadicEnergy (normalizedHeight ω) y j ∂D.π) ≤ Cs)
    {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (hmr : Ncell ≤ ⌊r⌋₊) (hnr : Ncell ≤ ⌊r⌋₊)
    (hmR : Ncell ≤ ⌊R⌋₊) (hnR : Ncell ≤ ⌊R⌋₊)
    (hcircuit : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ dyadicScale (M + 1)) :
    ∃ C : ℝ, 0 < C ∧
      (∫ ω, cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          N σ (squareRect Ncell hNcell) θ x ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) ω -
        cumulativeNativeCoarseResponse D (actualOddFiniteField D E hradius)
          M σ (squareRect Ncell hNcell) θ x ν (by linarith)
          (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
            hNcell ν (by linarith) p) ω ∂D.π) ≤
        4 * ν⁻¹ * (cumulativeCelstartScale D (actualOddFiniteField D E hradius)
          M σ hNcell ν (by linarith))⁻¹ *
          ((ComponentSigns.oddDF 1 : ℝ) * Cs * (3 + (Real.log 2)⁻¹) *
            (1 + κ * Real.log (cumulativeCelstartScale D
              (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)))) +
        Real.sqrt (4 * C) * (cumulativeCelstartScale D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) *
          Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  let P := cumulativeCelstartDatum D hfinite M σ hNcell ν (by linarith) p
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν (by linarith)
  have hνs : ν ≤ s := hmat.2.2.1
  have hs : 0 < s := (by linarith : 0 < ν).trans_le hνs
  have hs1 : 1 ≤ s := hν.trans hνs
  have hPfst : ‖WithLp.fst P‖ ^ 2 = s⁻¹ := by
    exact celstartDatum_fst_norm_sq hs p hp
  have hPsnd : ‖WithLp.snd P‖ ^ 2 = s := by
    exact celstartDatum_snd_norm_sq hs p hp
  obtain ⟨C, hC, h⟩ := exists_integral_cumulativeNativeCoarseResponse_sub_le
    D E hradius hK hcross S L hL hMN.le σ U θ x ν s hν hνs P
      (by simpa only [s] using hcutM) (by simpa only [s] using hcutN)
      hPfst.le hPsnd.le Cs hCs hsource hr hrR
      (by simpa only [U, squareRect] using hmr)
      (by simpa only [U, squareRect] using hnr)
      (by simpa only [U, squareRect] using hmR)
      (by simpa only [U, squareRect] using hnR) hcircuit
  rw [show ‖WithLp.fst P‖ ^ 2 = s⁻¹ from hPfst] at h
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  have h2MN : (2 : ℝ) ^ M ≤ (2 : ℝ) ^ N :=
    pow_le_pow_right₀ (by norm_num) hMN.le
  have hband₀ := bandJ_le_natural_log_width h2M h2MN
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hκlog : 0 ≤ κ * Real.log s := mul_nonneg hκ hlogs
  have hw : Real.log ((2 : ℝ) ^ N / (2 : ℝ) ^ M) ≤ κ * Real.log s := by
    simpa only [s] using hwidth
  have hband : (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) : ℝ) ≤
      (3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s) := by
    apply hband₀.trans
    exact mul_le_mul_of_nonneg_left (by linarith [hκlog] : 1 + Real.log ((2 : ℝ) ^ N /
      (2 : ℝ) ^ M) ≤ 1 + κ * Real.log s)
      (by positivity : 0 ≤ 3 + (Real.log 2)⁻¹)
  have hfirst :
      4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
        (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) : ℝ)) ≤
      4 * ν⁻¹ * s⁻¹ * ((ComponentSigns.oddDF 1 : ℝ) * Cs *
        (3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s)) := by
    have hsourceFactor : 0 ≤ (ComponentSigns.oddDF 1 : ℝ) * Cs :=
      mul_nonneg (by positivity) hCs
    have hmul := mul_le_mul_of_nonneg_left hband hsourceFactor
    have houter := mul_le_mul_of_nonneg_left hmul
      (by positivity : 0 ≤ 4 * ν⁻¹ * s⁻¹)
    calc
      _ = 4 * ν⁻¹ * s⁻¹ * (((ComponentSigns.oddDF 1 : ℝ) * Cs) *
        (BandMoments.bandJ ((2 : ℝ) ^ M) ((2 : ℝ) ^ N) : ℝ)) := by ring
      _ ≤ 4 * ν⁻¹ * s⁻¹ * (((ComponentSigns.oddDF 1 : ℝ) * Cs) *
        ((3 + (Real.log 2)⁻¹) * (1 + κ * Real.log s))) := houter
      _ = _ := by ring
  refine ⟨C, hC, ?_⟩
  exact h.trans (add_le_add_left hfirst _)

/-- The corrected coherent fourth-energy moment at the same actual old scale
and `celstart` datum.  This is the full fair phase/offset carrier of
`NativeO3QmomFourth`, deliberately distinct from the fixed-phase old-response
carrier above. -/
theorem exists_nativeQmomCellFourth_celstartDatum
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (hreflect : MeasurePreserving reflectEnvironment D.π D.π)
    (htrans : MeasurePreserving transposeEnvironment D.π D.π)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (L : ℝ) (hL : 0 ≤ L) (M : ℕ) (σ : Phase)
    {Ncell : ℕ} (hNcell : 0 < Ncell) (ν : ℝ) (hν : 1 ≤ ν)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hcutM : (M + 1 : ℝ) ≤ L * (cumulativeCelstartScale D
      (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧
      (∫ a : Ω × GridOffset (squareRect Ncell hNcell),
        let g := augmentedCellFaceData
          (cumulativeAugmentedFaceField D (actualOddFiniteField D E hradius) M)
          (squareRect Ncell hNcell) a 0
        fourthEnergy (squareRect Ncell hNcell)
          (nativePrimalField (squareRect Ncell hNcell) g
            (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
              hNcell ν (by linarith) p)) +
        fourthEnergy (squareRect Ncell hNcell)
          (nativeResidualField (squareRect Ncell hNcell) g
            (cumulativeCelstartDatum D (actualOddFiniteField D E hradius) M σ
              hNcell ν (by linarith) p))
        ∂(law D).prod (offsetLaw (squareRect Ncell hNcell))) ≤
        C * (Ncell : ℝ) ^ 2 * (cumulativeCelstartScale D
          (actualOddFiniteField D E hradius) M σ hNcell ν (by linarith)) ^ 8 := by
  classical
  let hfinite := actualOddFiniteField D E hradius
  let U := squareRect Ncell hNcell
  let s := cumulativeCelstartScale D hfinite M σ hNcell ν (by linarith)
  let P := cumulativeCelstartDatum D hfinite M σ hNcell ν (by linarith) p
  have hmat := cumulativeNormalizedMeanCellMatrix_celiso_fixedPhase
    D hfinite hreflect htrans hrev M σ hNcell ν (by linarith)
  have hνs : ν ≤ s := hmat.2.2.1
  have hs : 0 < s := (by linarith : 0 < ν).trans_le hνs
  have hs1 : 1 ≤ s := hν.trans hνs
  have hPfst : ‖WithLp.fst P‖ ^ 2 = s⁻¹ := celstartDatum_fst_norm_sq hs p hp
  have hPsnd : ‖WithLp.snd P‖ ^ 2 = s := celstartDatum_snd_norm_sq hs p hp
  have hPfst1 : ‖WithLp.fst P‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [hPfst, one_pow]
    exact inv_le_one_of_one_le₀ hs1
  have hPsnd1 : ‖WithLp.snd P‖ ≤ s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [hPsnd]
    nlinarith
  obtain ⟨C, hC, hbound⟩ := exists_nativeQmomCellFourth_bound
    D E hradius hcross S L hL
  refine ⟨C, hC, ?_⟩
  have h := hbound M U P s (by rfl) hs1 (by simpa only [s] using hcutM)
    (by linarith) (by linarith)
  change (∫ a : Ω × GridOffset U,
    let g := augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite M) U a 0
    fourthEnergy U (nativePrimalField U g P) +
      fourthEnergy U (nativeResidualField U g P) ∂(law D).prod (offsetLaw U)) ≤
    C * (U.m : ℝ) ^ 2 * s ^ 8 at h
  simpa only [U, squareRect] using h

end

end SquareIce.ComponentBandBridge.O3ActualInitialEnergyCelstart
