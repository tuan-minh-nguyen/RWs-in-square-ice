import SquareIce.Analysis.Martingale.CompensatedAdd
import SquareIce.Analysis.Martingale.Covariation
import SquareIce.Analysis.Martingale.Martingale

/-! # The scaled martingale and its products

We accelerate the filtration by the same factor as the walk. Applying the
square martingale identity to the linear combination of the two coordinate
data, we identify the compensator of the product by polarization.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000

open MeasureTheory ProbabilityTheory
open scoped NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- At scaled time $t$ we observe the walk up to time $2^n t$. -/
def dyadicFiltration (n : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace QuenchedSpace) where
  seq := fun t => realTimeWalkFiltration (2^n*t)
  mono' := fun _ _ h => realTimeWalkFiltration.mono (mul_le_mul_of_nonneg_left h zero_le)
  le' := fun _ => realTimeWalkFiltration.le _

private theorem martingale_dyadic_time (n : ℕ) {μ : Measure QuenchedSpace}
    {X : ℝ≥0 → QuenchedSpace → ℝ} (h : Martingale X realTimeWalkFiltration μ) :
    Martingale (fun t => X (2^n*t)) (dyadicFiltration n) μ :=
  ⟨fun _ => h.stronglyMeasurable _, fun _ _ hst =>
    h.condExp_ae_eq (mul_le_mul_of_nonneg_left hst zero_le)⟩

private theorem martingale_polarized {μ : Measure QuenchedSpace}
    {N : Filtration ℝ≥0 (inferInstance : MeasurableSpace QuenchedSpace)}
    (f : Axis → ℝ≥0 → QuenchedSpace → ℝ) (Z : ℝ≥0 → QuenchedSpace → Fin 3 → ℝ)
    (hs : ∀ i : Axis, Martingale (fun t z => f i t z ^ 2 - Z t z i.castSucc) N μ)
    (hd : Martingale (fun t z => (f 0 t z + f 1 t z)^2 - Z t z 2) N μ)
    (i j : Axis) :
    Martingale (fun t z => f i t z * f j t z -
      if i = j then Z t z i.castSucc else polarizedBracket (Z t z)) N μ := by
  have hcross : Martingale (fun t z => f 0 t z * f 1 t z - polarizedBracket (Z t z)) N μ := by
    convert (((hd.sub (hs 0)).sub (hs 1)).smul (1/2)) using 1
    funext t z
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, polarizedBracket]
    change f 0 t z * f 1 t z - (Z t z 2 - Z t z 0 - Z t z 1) / 2 =
      1 / 2 * (((f 0 t z + f 1 t z)^2 - Z t z 2 - (f 0 t z^2 - Z t z 0)) -
        (f 1 t z^2 - Z t z 1))
    ring
  fin_cases i <;> fin_cases j
  · simpa [pow_two] using hs 0
  · simpa using hcross
  · simpa [mul_comm] using hcross
  · simpa [pow_two] using hs 1

variable (D : StationaryModel) (x : ℕ) (C₀ A T₀ : ℝ)
    (w : CommonEnvironment (occupationCells D A)) (n : ℕ)

theorem planarCoordinate_dyadicMartingale (i : Axis) (t : ℝ) (z : QuenchedSpace) :
    planarCoordinate i (dyadicMartingale D x C₀ A T₀ w n t z) =
      (planarSpatialScale D T₀ (2^n))⁻¹ *
      commonCompensatedSum (occupationCells D A)
        (commonGradient (occupationCells D A) n (occupationCutoff D x C₀ A n)
          (jumpDatum (occupationScale D A n) i)) w 0 (2^n*t) z := by
  fin_cases i <;> rfl

theorem martingale_dyadicMartingale (i : Axis) :
    Martingale (fun (t : ℝ≥0) z => planarCoordinate i (dyadicMartingale D x C₀ A T₀ w n t z))
      (dyadicFiltration n) (independentQuenchedLaw w.1.1 0) := by
  have ho := occupationSide_odd D A n
  have h := martingale_commonCompensatedSum (occupationCells D A) n
    (occupationCutoff D x C₀ A n) (jumpDatum (occupationScale D A n) i) ho ho w
  convert (martingale_dyadic_time n h).smul (planarSpatialScale D T₀ (2^n))⁻¹ using 1
  funext t z
  simp only [planarCoordinate_dyadicMartingale, Pi.smul_apply, smul_eq_mul,
    NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat]

theorem memLp_dyadicMartingale (i : Axis) (t : ℝ≥0) :
    MemLp (fun z => planarCoordinate i (dyadicMartingale D x C₀ A T₀ w n t z))
      2 (independentQuenchedLaw w.1.1 0) := by
  have ho := occupationSide_odd D A n
  have h := memLp_commonCompensatedSum (occupationCells D A) n
    (occupationCutoff D x C₀ A n) (jumpDatum (occupationScale D A n) i) ho ho w (2^n*t)
  simpa only [planarCoordinate_dyadicMartingale, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat] using h.const_mul (planarSpatialScale D T₀ (2^n))⁻¹

private theorem martingale_scaled_square_sub (i : Fin 3) :
    let U := occupationCells D A
    let p := occupationDirection i
    let P := pair p (occupationScale D A n • p)
    let F := commonGradient U n (occupationCutoff D x C₀ A n) P
    Martingale (fun (t : ℝ≥0) z =>
      ((planarSpatialScale D T₀ (2^n))⁻¹ * commonCompensatedSum U F w 0 (2^n*t) z)^2 -
        scaledPlanarBracket D x C₀ A T₀ n t (w,z) i)
      (dyadicFiltration n) (independentQuenchedLaw w.1.1 0) := by
  intro U p P F
  have ho := occupationSide_odd D A n
  have h := martingale_commonCompensatedSum_sq_sub U n (occupationCutoff D x C₀ A n) P ho ho w
  convert (martingale_dyadic_time n h).smul ((planarSpatialScale D T₀ (2^n))⁻¹ ^ 2) using 1
  funext t z
  simp only [scaledPlanarBracket, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul,
    NNReal.coe_pow, NNReal.coe_ofNat, mul_pow, mul_sub, div_eq_mul_inv, inv_pow]
  rw [mul_comm _ ((planarSpatialScale D T₀ (2^n)) ^ 2)⁻¹]

/-- The compensated product is a martingale for the same accelerated
filtration, including the two off-diagonal entries. -/
theorem martingale_dyadicMartingale_mul_sub (i j : Axis) :
    Martingale (fun (t : ℝ≥0) z =>
      planarCoordinate i (dyadicMartingale D x C₀ A T₀ w n t z) *
        planarCoordinate j (dyadicMartingale D x C₀ A T₀ w n t z) -
          dyadicCovariation D x C₀ A T₀ w n i j t z)
      (dyadicFiltration n) (independentQuenchedLaw w.1.1 0) := by
  refine martingale_polarized
    (fun i t z => planarCoordinate i (dyadicMartingale D x C₀ A T₀ w n t z))
    (fun t z => scaledPlanarBracket D x C₀ A T₀ n t (w,z)) ?_ ?_ i j
  · intro k
    have hk : occupationDirection k.castSucc = EuclideanSpace.single k 1 := by fin_cases k <;> rfl
    simpa only [planarCoordinate_dyadicMartingale, hk, jumpDatum] using
      martingale_scaled_square_sub D x C₀ A T₀ w n k.castSucc
  · simpa only [planarCoordinate_dyadicMartingale, commonCompensatedSum_diagonal, mul_add] using
      martingale_scaled_square_sub D x C₀ A T₀ w n 2

theorem integrable_dyadicCovariation (i j : Axis) (t : ℝ≥0) :
    Integrable (dyadicCovariation D x C₀ A T₀ w n i j t) (independentQuenchedLaw w.1.1 0) := by
  have h := (memLp_dyadicMartingale D x C₀ A T₀ w n i t).integrable_mul
    (memLp_dyadicMartingale D x C₀ A T₀ w n j t)
  convert h.sub ((martingale_dyadicMartingale_mul_sub D x C₀ A T₀ w n i j).integrable t) using 1
  funext z
  simp only [Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]

theorem stronglyAdapted_dyadicCovariation (i j : Axis) :
    StronglyAdapted (dyadicFiltration n) (dyadicCovariation D x C₀ A T₀ w n i j) := by
  intro t
  have h := ((martingale_dyadicMartingale D x C₀ A T₀ w n i).stronglyMeasurable t).mul
    ((martingale_dyadicMartingale D x C₀ A T₀ w n j).stronglyMeasurable t)
  convert h.sub
    ((martingale_dyadicMartingale_mul_sub D x C₀ A T₀ w n i j).stronglyMeasurable t) using 1
  funext z
  simp only [Pi.sub_apply, Pi.mul_apply, sub_sub_cancel]

end
end SquareIce.FiniteCell.ShortInterval
