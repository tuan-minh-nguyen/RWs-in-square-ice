/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.O3ChangingCellOuterMoment
import SquareIce.Analysis.O3ActualCellCanonicalMean

/-!
# Scale-small mixing for normalized actual-cell errors

The near contribution on the explicit cell-period grid is controlled by the
base cell variance, not by the sum of all `N²` cell variances.  This retains
one inverse-grid factor.  A power decay hypothesis only for genuinely distant
pairs then gives the optimized mixed-scale rate `26*(T/N)^min(1,p/2)`.

The normalized native theorem uses the corrected coherent sign input and the
literal diagonal datum scaling.  It bounds the fluctuation about the actual
cell mean; it does not bound the mean defect, the changed-cutoff gauge terms,
or the full matrix `celnewl2` error.
-/

open scoped BigOperators InnerProductSpace
open MeasureTheory

namespace SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing

open SquareIce Components InfiniteVolume TorusLimit
open InfiniteVolume.StationaryCellTrial InfiniteVolume.PhaseAugmented
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O3ActualCellCentering
open SquareIce.ComponentBandBridge.O3ActualCellMixingAverage
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentNear
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentTranslation
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentFarCS
open SquareIce.ComponentBandBridge.O3ActualCellSecondMomentBase
open SquareIce.ComponentBandBridge.O3ActualCellCoherentSecondMoment
open SquareIce.ComponentBandBridge.O3ActualCellCanonicalMean
open SquareIce.ComponentBandBridge.O3ChangingCellOuterMoment
open SquareIce.ComponentBandBridge.CumulativeFairResidual
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open CellGrid FiniteCell FiniteCell.Grid CellGrid.Rect
open InfiniteVolume.NativeO3LocalMoments
open SquareIce.Analysis.CumulativeNonperiodicSpectral
open SquareIce.CellAveraging

noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- On the explicit cell-period grid, every near pair has the base cell's
variance as an upper bound.  Unlike the older budget argument, this does not
insert the total `N²`-cell second-moment budget before summing. -/
theorem integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance_sharp
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (m₀ : ℝ) (d : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀) ∂D.π) ≤ B) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
        ∂D.π) * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + B := by
  have hbase : 0 ≤ ∫ ω,
      (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π :=
    integral_nonneg fun ω => sq_nonneg _
  apply integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance
    D hfinite Ncut σ U θ hN (cumulativeCellPeriodicGrid U (N := N) x₀)
    F (fun _ => m₀) d hbase hB _ hfar
  intro q q' _hnear
  exact integral_cumulativeCellObservable_centered_mul_periodicGrid_le_base
    D hfinite Ncut σ U θ x₀ F m₀ q q'

private theorem integrable_cumulativeCellObservable_aux
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    (F : (Rect.Face U → ℝ) → ℝ) (x : Lattice) :
    Integrable (cumulativeCellObservable D hfinite Ncut σ U θ F x) D.π := by
  let A := phaseCellDataFixedMapOfFiniteRange
    (cumulativeAugmentedFaceField D hfinite Ncut)
    (cumulativeNormalized_finiteRange D hfinite Ncut) σ U θ x
  have h := A.integrable_comp (μ := D.π) F
  change Integrable (fun ω => F (augmentedCellFaceData
    (cumulativeAugmentedFaceField D hfinite Ncut) U ((ω, σ), θ) x)) D.π
  exact h

/-- Optimized near/far mixing rate on the actual periodic cell grid.  The only
statistical decay premise is for pairs outside the explicit near neighbourhood.
The base variance multiplies both the near and far terms. -/
theorem integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_power_far
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    (m₀ : ℝ) (d : ℕ) {T p K : ℝ}
    (hbase : (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2
      ∂D.π) ≤ K)
    (hN₁ : 1 ≤ (N : ℝ)) (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (hfar : ∀ q q', q' ∉ nearbyCells q d →
      (∫ ω, (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀) *
        (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω - m₀) ∂D.π) ≤
        K * (T / (d : ℝ)) ^ p) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
      26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) := by
  let V : ℝ := ∫ ω,
    (cumulativeCellObservable D hfinite Ncut σ U θ F x₀ ω - m₀) ^ 2 ∂D.π
  have hV : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hbase' : V ≤ K := by simpa only [V] using hbase
  have hK : 0 ≤ K := hV.trans hbase'
  have hd0 : 0 ≤ T / (d : ℝ) := by
    have hdpos : 0 < (d : ℝ) := by
      have hprod : 1 ≤ (N : ℝ) * T := one_le_mul_of_one_le_of_one_le hN₁ hT
      have hs : 1 ≤ Real.sqrt ((N : ℝ) * T) := by
        have h := Real.sqrt_le_sqrt hprod
        simpa using h
      linarith
    exact div_nonneg (by linarith) hdpos.le
  have hsharp :=
    integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_far_covariance_sharp
      D hfinite Ncut σ U θ hN x₀ F m₀ d
      (B := K * (T / (d : ℝ)) ^ p)
      (mul_nonneg hK (Real.rpow_nonneg hd0 p)) hfar
  have hrate := near_far_scale_bound hN₁ hT hTN hp hd hd'
  change (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
      ∑ q : Fin N × Fin N,
        (cumulativeCellObservable D hfinite Ncut σ U θ F
          (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - m₀)) ^ 2 ∂D.π) ≤
    26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2))
  calc
    _ ≤ V * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + K * (T / (d : ℝ)) ^ p := hsharp
    _ ≤ K * ((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + K * (T / (d : ℝ)) ^ p :=
      add_le_add (mul_le_mul_of_nonneg_right hbase' (sq_nonneg _)) (le_refl _)
    _ = K * (((2 * (d : ℝ) + 1) / (N : ℝ)) ^ 2 + (T / (d : ℝ)) ^ p) := by ring
    _ ≤ K * (26 * (T / (N : ℝ)) ^ (min 1 (p / 2))) :=
      mul_le_mul_of_nonneg_left hrate hK
    _ = 26 * K * (T / (N : ℝ)) ^ (min 1 (p / 2)) := by ring

/-- Convert a centered mixing estimate and a bound on the actual base-cell
mean defect into the literal second moment of the average normalized error.
The mean is not set to zero or to a conveniently chosen centre. -/
theorem integral_cumulativeCellObservable_periodicGridAverage_error_sq_of_centered
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (x₀ : Lattice) (F : (Rect.Face U → ℝ) → ℝ)
    {ε η : ℝ} (hη : 0 ≤ η)
    (hcenter : (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀)) ^ 2 ∂D.π) ≤ ε)
    (hmean : |cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀ - 1| ≤ η) :
    (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1)) ^ 2 ∂D.π) ≤
      ε + η ^ 2 := by
  let M : ℝ := cumulativeCellObservableMean D hfinite Ncut σ U θ F x₀
  let X : Fin N × Fin N → Environment → ℝ := fun q ω =>
    cumulativeCellObservable D hfinite Ncut σ U θ F
      (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1
  let f : Environment → ℝ := fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ q, X q ω
  have hrawInt (q : Fin N × Fin N) := integrable_cumulativeCellObservable_aux
    D hfinite Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q)
  have hXint (q : Fin N × Fin N) : Integrable (X q) D.π := by
    exact (hrawInt q).sub (integrable_const 1)
  have hXprod (q q' : Fin N × Fin N) :
      Integrable (fun ω => X q ω * X q' ω) D.π := by
    exact integrable_cumulativeCellObservable_centered_mul
      D hfinite Ncut σ U θ F _ _ 1 1
  have hf : Integrable f D.π := by
    exact Integrable.const_mul (integrable_finsetSum _ fun q _ => hXint q) _
  have hf2 : Integrable (fun ω => f ω ^ 2) D.π := by
    have heq : (fun ω => f ω ^ 2) = fun ω => (((N : ℝ) ^ 2)⁻¹) ^ 2 *
        ∑ q : Fin N × Fin N, ∑ q' : Fin N × Fin N, X q ω * X q' ω := by
      funext ω
      dsimp only [f]
      rw [mul_pow, pow_two (∑ q, X q ω), Finset.sum_mul_sum]
    rw [heq]
    exact Integrable.const_mul (integrable_finsetSum _ fun q _ =>
      integrable_finsetSum _ fun q' _ => hXprod q q') _
  have hqmean (q : Fin N × Fin N) :
      (∫ ω, cumulativeCellObservable D hfinite Ncut σ U θ F
        (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω ∂D.π) = M := by
    exact cumulativeCellObservableMean_periodicGrid
      D hfinite Ncut σ U θ x₀ F q
  have hmeanVal : (∫ ω, f ω ∂D.π) = M - 1 := by
    dsimp only [f]
    rw [integral_const_mul, integral_finsetSum Finset.univ]
    · calc
        ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ∫ ω, X q ω ∂D.π =
            ((N : ℝ) ^ 2)⁻¹ * ∑ _q : Fin N × Fin N, (M - 1) := by
          congr 1
          apply Finset.sum_congr rfl
          intro q _hq
          dsimp only [X]
          rw [integral_sub (hrawInt q) (integrable_const 1), hqmean q]
          simp
        _ = M - 1 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Fintype.card_prod, Fintype.card_fin]
          have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          field_simp [hn]
          push_cast
          ring
    · intro q _hq
      exact hXint q
  have hcenterF : (∫ ω, (f ω - ∫ a, f a ∂D.π) ^ 2 ∂D.π) ≤ ε := by
    rw [hmeanVal]
    have hid (ω : Environment) : f ω - (M - 1) = ((N : ℝ) ^ 2)⁻¹ *
        ∑ q : Fin N × Fin N,
          (cumulativeCellObservable D hfinite Ncut σ U θ F
            (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - M) := by
      dsimp only [f, X]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_prod, Fintype.card_fin]
      have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hn]
      push_cast
      ring
    simp_rw [hid]
    exact hcenter
  have hout := integral_sq_le_of_centered_mean D.π hη hf hf2 hcenterF (by
    simpa only [hmeanVal, M] using hmean)
  exact hout

/-- The literal normalized quadratic response at a datum.  Centering this
random variable at its actual mean is identical to centering the normalized
unit-datum outer error, since the latter differs from it only by subtracting
one. -/
noncomputable def normalizedUnitCellQuadratic (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (t : ℝ) (Q : Datum2) (g : Face U → ℝ) : ℝ :=
  inner ℝ Q (normalizedCellCoarse U g ν hν t Q)

/-- Exact relation to the quadratic form of the normalized error operator. -/
theorem normalizedUnitCellQuadratic_eq_error_add_one (U : Rect) (ν : ℝ)
    (hν : 0 < ν) (t : ℝ) {Q : Datum2} (hQ : ‖Q‖ = 1) (g : Face U → ℝ) :
    normalizedUnitCellQuadratic U ν hν t Q g =
      inner ℝ Q ((normalizedCellCoarse U g ν hν t -
        ContinuousLinearMap.id ℝ Datum2) Q) + 1 := by
  simp only [normalizedUnitCellQuadratic, sub_apply, ContinuousLinearMap.id_apply,
    inner_sub_right, real_inner_self_eq_norm_sq, hQ, one_pow]
  ring

/-- Corrected-coherent normalized small-mixing estimate.  The far premise is a
power decay of the signed covariance of the actual normalized cell quadratic,
centered at its common canonical mean.  No independence, fixed-cell scalar
substitution, mean cancellation or unconditional covariance decay is assumed.
The conclusions cover both the fluctuation of the spatial average and, with
an explicit mean-defect bound `η`, the literal scalar outer-error moment. -/
theorem coherent_native_normalizedCellQuadratic_periodicGridAverage_smallMixing
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : CoherentE3Input D)
    (L : ℝ) (hL : 0 ≤ L) (Ncut : ℕ) (σ : Phase) (U : Rect) (θ : GridOffset U)
    {N : ℕ} (hN : 0 < N) (hN₁ : 1 ≤ (N : ℝ)) (x₀ : Lattice) (d : ℕ)
    (T p : ℝ) (hT : 1 ≤ T) (hTN : T ≤ (N : ℝ)) (hp : 0 ≤ p)
    (hd : Real.sqrt ((N : ℝ) * T) ≤ (d : ℝ))
    (hd' : (d : ℝ) ≤ Real.sqrt ((N : ℝ) * T) + 1)
    (ν s : ℝ) (hν : 1 ≤ ν) (hνs : ν ≤ s) (Q : Datum2) (hQ : ‖Q‖ = 1)
    (t : ℝ) (hts : t ^ 2 = s⁻¹) (hscale : (Ncut + 1 : ℝ) ≤ L * s ^ 2)
    (η : ℝ) (hη : 0 ≤ η) :
    let hν0 : 0 < ν := by linarith
    let F : (Face U → ℝ) → ℝ := normalizedUnitCellQuadratic U ν hν0 t Q
    ∃ C : ℝ, 0 < C ∧
      (|cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
        Ncut σ U θ F x₀ - 1| ≤ η →
      ((∀ q q', q' ∉ nearbyCells q d →
        (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ U θ F x₀) *
          (cumulativeCellObservable D (actualOddFiniteField D E hradius)
            Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω -
            cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
              Ncut σ U θ F x₀) ∂D.π) ≤
          ((18 + 128 * C * L ^ 2) * s ^ 2) * (T / (d : ℝ)) ^ p) →
        ((∫ ω, (((N : ℝ) ^ 2)⁻¹ *
          ∑ q : Fin N × Fin N,
            (cumulativeCellObservable D (actualOddFiniteField D E hradius)
              Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
              cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
                Ncut σ U θ F x₀)) ^ 2 ∂D.π) ≤
          26 * ((18 + 128 * C * L ^ 2) * s ^ 2) *
            (T / (N : ℝ)) ^ (min 1 (p / 2))) ∧
        (∫ ω, (((N : ℝ) ^ 2)⁻¹ *
          ∑ q : Fin N × Fin N,
            (cumulativeCellObservable D (actualOddFiniteField D E hradius)
              Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω - 1)) ^ 2
          ∂D.π) ≤
          26 * ((18 + 128 * C * L ^ 2) * s ^ 2) *
            (T / (N : ℝ)) ^ (min 1 (p / 2)) + η ^ 2)) := by
  dsimp only
  let hν0 : 0 < ν := by linarith
  let F : (Face U → ℝ) → ℝ := normalizedUnitCellQuadratic U ν hν0 t Q
  let P : Datum2 := datumDiagonalScale t Q
  have hs0 : 0 < s := by linarith
  have ht : t ≠ 0 := by
    intro ht0
    subst t
    have hz : (0 : ℝ) = s⁻¹ := by simpa using hts
    exact (inv_ne_zero hs0.ne') hz.symm
  have htinv : (t⁻¹) ^ 2 = s := by simp [inv_pow, hts]
  have hpiece : ‖WithLp.fst Q‖ ^ 2 ≤ 1 ∧ ‖WithLp.snd Q‖ ^ 2 ≤ 1 := by
    have hf := WithLp.norm_fst_le (EuclideanSpace ℝ (Fin 2)) Q
    have hq := WithLp.norm_snd_le (EuclideanSpace ℝ (Fin 2)) Q
    rw [hQ] at hf hq
    exact ⟨by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hf,
      by simpa using (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hq⟩
  have hpP : ‖WithLp.fst P‖ ^ 2 ≤ s⁻¹ := by
    change ‖t • WithLp.fst Q‖ ^ 2 ≤ s⁻¹
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hts]
    calc
      s⁻¹ * ‖WithLp.fst Q‖ ^ 2 ≤ s⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hpiece.1 (inv_nonneg.mpr hs0.le)
      _ = s⁻¹ := mul_one _
  have hqP : ‖WithLp.snd P‖ ^ 2 ≤ s := by
    change ‖t⁻¹ • WithLp.snd Q‖ ^ 2 ≤ s
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, htinv]
    calc
      s * ‖WithLp.snd Q‖ ^ 2 ≤ s * 1 :=
        mul_le_mul_of_nonneg_left hpiece.2 hs0.le
      _ = s := mul_one _
  obtain ⟨C, hC, hbase⟩ := coherent_native_actualCoarse_centeredAtMean_explicit_bound
    D E hradius hcross S L hL Ncut σ U θ x₀ ν s hν hνs P hscale hpP hqP
  refine ⟨C, hC, ?_⟩
  intro hmeanF hfar
  let K : ℝ := (18 + 128 * C * L ^ 2) * s ^ 2
  have hbaseF :
      (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
          Ncut σ U θ F x₀ ω -
          cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
            Ncut σ U θ F x₀) ^ 2 ∂D.π) ≤ K := by
    simpa only [F, cumulativeCellObservableMean, cumulativeCellObservable,
      normalizedUnitCellQuadratic, normalizedCellCoarse_quadratic, P, K] using hbase
  have hfarF := hfar
  change ∀ q q', q' ∉ nearbyCells q d →
    (∫ ω, (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q) ω -
        cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ F x₀) *
      (cumulativeCellObservable D (actualOddFiniteField D E hradius)
        Ncut σ U θ F (cumulativeCellPeriodicGrid U (N := N) x₀ q') ω -
        cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
          Ncut σ U θ F x₀) ∂D.π) ≤ K * (T / (d : ℝ)) ^ p at hfarF
  have hmain := integral_cumulativeCellObservable_centered_periodicGridAverage_sq_le_of_power_far
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀ F
    (cumulativeCellObservableMean D (actualOddFiniteField D E hradius)
      Ncut σ U θ F x₀) d hbaseF hN₁ hT hTN hp hd hd' (by
        intro q q' hq
        exact hfarF q q' hq)
  refine ⟨hmain, ?_⟩
  exact integral_cumulativeCellObservable_periodicGridAverage_error_sq_of_centered
    D (actualOddFiniteField D E hradius) Ncut σ U θ hN x₀ F hη hmain hmeanF

end
end SquareIce.ComponentBandBridge.O3ChangingCellSmallMixing
