import SquareIce.Analysis.FiniteSetMaximum
import SquareIce.InfiniteVolume.NativeO3MaximumMoments

/-!
# Arbitrary finite-set maximum estimates

The quantitative factorial envelope implies the maximum estimate at
every positive even order. Choose a high moment of order at least the
logarithm of the cardinality, then reduce to the desired moment. No
independence of the observations is required.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

namespace SquareIce.ComponentBandBridge.O3FiniteSetMaximum

open SquareIce Components InfiniteVolume Environment
open SquareIce.TorusLimit
open ComponentNormalized ComponentConditionalOrthogonality
open PhysicalComponentConditionalMoments
open ActualNormalizedArbitraryBandMoments
open ActualNormalizedSourceEnergy ActualNormalizedHigherBandMoments
open CompatibleO1
open SquareIce.InfiniteVolume.NativeAbsoluteBandKhintchineRate
open SquareIce.InfiniteVolume.StationaryCellTrial.SuccessorCutoff.BandCoercivity.AbsoluteBandResponse.Conversion.JointMoments.StatisticalRate
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

open SquareIce.ComponentBandBridge.O3QuantitativeBandMoments
open SquareIce.InfiniteVolume.NativeO3MaximumMoments

/-- Literal arbitrary-radius interval maximum. Its moment-order and
finite-set-size dependence are uniform. The exact interval count J and
base-two logarithm are retained. -/
theorem exists_intervalFiniteSetMaxSq_pow_bound
    (D : StationaryModel) (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (hcross : ActualSameScaleCrossingInterface D E)
    (S : E3PhysicalComponentSignInput D) :
    ∃ A B : ℝ, 0 < A ∧ 1 ≤ B ∧ ∀ (k : ℕ), 1 ≤ k →
      ∀ (R L : ℝ), 1 ≤ R → ∀ (V : Finset Lattice) (hV : V.Nonempty),
      (∫ ω, finiteSetMaxSq V hV
        (fun x => normalizedBandBetween R L
          (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x)
        ω ^ k ∂D.π) ≤
        A*(B*(BandMoments.bandJ R L:ℝ))^k*
          ((k:ℝ)+1+Real.logb 2 (2+(V.card:ℝ)))^(2*k) := by
  obtain ⟨A,B,hA,hB,hbound⟩ := exists_normalizedBandBetween_factorial_bound
    D E hradius hcross S
  refine ⟨1+A,16*B,by linarith,by linarith,?_⟩
  intro k hk R L hR V hV
  obtain ⟨p,hkp,hp,hcard,hpmax⟩ := exists_finiteSetMomentOrder V k hk
  let X := fun x => normalizedBandBetween R L
    (intervalCylinder D (actualOddFiniteField D E hradius) R L x) x
  let J : ℝ := BandMoments.bandJ R L
  let K := B*J*(2*(p:ℝ))^2
  have hJ : 0 < J := by dsimp [J,BandMoments.bandJ]; positivity
  have hBpos : 0 < B := by linarith
  have hK : 0 < K := by
    have hp' : (0:ℝ)<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
    dsimp [K]
    positivity
  have hpoint (x : Lattice) (hx : x∈V) : (∫ ω, X x ω^(2*p) ∂D.π) ≤ A*K^p := by
    have h := hbound p hp R L hR x
    simp_rw [BandMoments.abs_pow_two_mul] at h
    change (∫ ω, X x ω^(2*p) ∂D.π) ≤ A*(B*J)^p*((2*p).factorial:ℝ) at h
    calc
      _ ≤ _ := h
      _ ≤ A*(B*J)^p*(2*(p:ℝ))^(2*p) :=
        mul_le_mul_of_nonneg_left (by
          simpa only [Nat.cast_mul,Nat.cast_ofNat] using factorial_cast_le_self_pow (2*p))
          (by positivity)
      _ = _ := by
        dsimp [K]
        rw [mul_pow (B*J) ((2*(p:ℝ))^2) p, ← pow_mul]
        ring
  have hm := integral_finiteSetMaxSq_pow_le D.π V hV X
    (fun x _ => measurable_normalizedBandBetween R L _ x)
    (fun x _ n => integrable_normalizedBandBetween_pow_two_mul D R L _ x n)
    hkp hA.le hK hcard hpoint
  have hp0 : (0:ℝ)≤(p:ℝ) := by positivity
  have he := pow_le_pow_left₀ hp0 hpmax (2*k)
  calc
    _ ≤ (1+A)*(4*K)^k := hm
    _ = (1+A)*(16*B*J)^k*(p:ℝ)^(2*k) := by
      have hh : 4*K = (16*B*J)*(p:ℝ)^2 := by dsimp [K]; ring
      rw [hh,mul_pow,← pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

/-- Convert the exact interval count to the natural logarithmic width. -/
theorem bandJ_le_natural_log_width {R L : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L) :
    (BandMoments.bandJ R L:ℝ) ≤ (3+(Real.log 2)⁻¹)*(1+Real.log (L/R)) := by
  have hR0 : 0<R := by linarith
  have hratio : 1≤L/R := (le_div_iff₀ hR0).mpr (by simpa using hRL)
  have hlog : 0≤Real.log (L/R) := Real.log_nonneg hratio
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0≤Real.logb 2 (L/R) := Real.logb_nonneg (by norm_num) hratio
  have hceil := (Nat.ceil_lt_add_one hlogb).le
  have hinv : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog2.le
  unfold BandMoments.bandJ
  push_cast
  calc
    2 + (⌈Real.logb 2 (L / R)⌉₊ : ℝ) ≤
        2 + (Real.logb 2 (L / R) + 1) := add_le_add_right hceil 2
    _ = 3 + (Real.log 2)⁻¹ * Real.log (L / R) := by
      rw [Real.logb, div_eq_mul_inv]
      ring
    _ ≤ (3 + (Real.log 2)⁻¹) * (1 + Real.log (L / R)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 by norm_num) hlog]

end
end SquareIce.ComponentBandBridge.O3FiniteSetMaximum
