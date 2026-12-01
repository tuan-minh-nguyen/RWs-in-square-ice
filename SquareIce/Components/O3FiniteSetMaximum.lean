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

/-- Maximum of the squared values at a nonempty finite set. -/
def finiteSetMaxSq {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) : ℝ :=
  V.sup' hV (fun x => X x ω ^ 2)

lemma finiteSetMaxSq_nonneg {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) :
    0 ≤ finiteSetMaxSq V hV X ω := by
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup' hV (fun x => X x ω ^ 2)
  unfold finiteSetMaxSq
  rw [hx]
  exact sq_nonneg _

lemma finiteSetMaxSq_pow_le_sum {α ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (X : ι → α → ℝ) (ω : α) (k : ℕ) :
    finiteSetMaxSq V hV X ω ^ k ≤ ∑ x ∈ V, X x ω ^ (2*k) := by
  classical
  obtain ⟨x,hx,he⟩ := Finset.exists_mem_eq_sup' hV (fun x => X x ω ^ 2)
  unfold finiteSetMaxSq
  rw [he,← pow_mul]
  exact Finset.single_le_sum (fun y _ => Even.pow_nonneg ⟨k,by omega⟩ (X y ω)) hx

/-- General moment estimate for arbitrary correlated finite families. -/
theorem integral_finiteSetMaxSq_pow_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (V : Finset ι) (hV : V.Nonempty) (X : ι → α → ℝ)
    (hmeas : ∀ x ∈ V, Measurable (X x))
    (hint : ∀ x ∈ V, ∀ p : ℕ, Integrable (fun ω => X x ω ^ (2*p)) μ)
    {k p : ℕ} (hkp : k ≤ p) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hcard : (V.card:ℝ) ≤ 4^p)
    (hmom : ∀ x ∈ V, (∫ ω, X x ω ^ (2*p) ∂μ) ≤ A*K^p) :
    (∫ ω, finiteSetMaxSq V hV X ω ^ k ∂μ) ≤ (1+A)*(4*K)^k := by
  classical
  let H := finiteSetMaxSq V hV X
  let T := 4*K
  have hT : 0 < T := by dsimp [T]; positivity
  have hH (ω : α) : 0 ≤ H ω := finiteSetMaxSq_nonneg V hV X ω
  have hmeasH : Measurable H := by
    have h : Measurable (V.sup' hV (fun x => fun ω => X x ω ^ 2)) := by
      apply Finset.measurable_sup'
      intro x hx
      exact (hmeas x hx).pow_const _
    convert h using 1
    ext ω
    simp only [H,finiteSetMaxSq,Finset.sup'_apply]
  have hsum (n : ℕ) : Integrable (fun ω => ∑ x ∈ V, X x ω ^ (2*n)) μ :=
    integrable_finsetSum V (fun x hx => hint x hx n)
  have hHpow (n : ℕ) : Integrable (fun ω => H ω ^ n) μ := by
    apply (hsum n).mono' (hmeasH.pow_const _).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (hH ω) _)]
      exact finiteSetMaxSq_pow_le_sum V hV X ω n)
  have hh : (∫ ω, H ω ^ p ∂μ) ≤ A*T^p := by
    calc
      _ ≤ ∫ ω, ∑ x ∈ V, X x ω ^ (2*p) ∂μ :=
        integral_mono (hHpow p) (hsum p) (fun ω => finiteSetMaxSq_pow_le_sum V hV X ω p)
      _ = ∑ x ∈ V, ∫ ω, X x ω ^ (2*p) ∂μ := by
        rw [integral_finsetSum]
        exact fun x hx => hint x hx p
      _ ≤ ∑ _x ∈ V, A*K^p := Finset.sum_le_sum hmom
      _ = (V.card:ℝ)*(A*K^p) := by simp
      _ ≤ (4:ℝ)^p*(A*K^p) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = A*T^p := by dsimp [T]; rw [mul_pow]; ring
  have hpoint (ω : α) : H ω ^ k ≤ T^k*(1+(H ω/T)^p) := by
    have hnon : 0 ≤ H ω/T := div_nonneg (hH ω) hT.le
    have he : (H ω/T)^k ≤ 1+(H ω/T)^p := by
      by_cases hc : H ω/T ≤ 1
      · have h := pow_le_pow_left₀ hnon hc k
        rw [one_pow] at h
        linarith [pow_nonneg hnon p]
      · have h := pow_le_pow_right₀ (le_of_lt (lt_of_not_ge hc)) hkp
        linarith
    calc
      _ = T^k*(H ω/T)^k := by rw [div_pow]; field_simp [hT.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  have hI : Integrable (fun ω => (H ω/T)^p) μ := by
    simp_rw [div_pow]
    exact (hHpow p).div_const _
  have hn : (∫ ω, (H ω/T)^p ∂μ) ≤ A := by
    simp_rw [div_pow]
    rw [integral_div]
    exact (div_le_iff₀ (pow_pos hT _)).mpr hh
  calc
    _ ≤ ∫ ω, T^k*(1+(H ω/T)^p) ∂μ :=
      integral_mono (hHpow k) (((integrable_const (1:ℝ)).add hI).const_mul _) hpoint
    _ = T^k*(1+∫ ω, (H ω/T)^p ∂μ) := by
      rw [integral_const_mul,integral_add (integrable_const _) hI]
      simp
    _ ≤ T^k*(1+A) := mul_le_mul_of_nonneg_left (add_le_add_right hn 1) (by positivity)
    _ = _ := by dsimp [T]; ring

/-- The high moment order needed to absorb the finite-set cardinality is
at most k+1+log_2(2+card V). -/
theorem exists_finiteSetMomentOrder {ι : Type*} (V : Finset ι) (k : ℕ)
    (hk : 1 ≤ k) :
    ∃ p : ℕ, k ≤ p ∧ 1 ≤ p ∧ (V.card:ℝ) ≤ 4^p ∧
      (p:ℝ) ≤ (k:ℝ)+1+Real.logb 2 (2+(V.card:ℝ)) := by
  let x : ℝ := 2+(V.card:ℝ)
  let n := ⌈Real.logb 2 x⌉₊
  let p := k+n
  have hx : 1 ≤ x := by
    dsimp [x]
    have : 0 ≤ (V.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hx0 : 0 < x := by linarith
  have hlog : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hx
  have hn : x ≤ (2:ℝ)^n := by
    calc
      x = (2:ℝ)^Real.logb 2 x := by rw [Real.rpow_logb (by norm_num) (by norm_num) hx0]
      _ ≤ (2:ℝ)^(n:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2:ℝ)^n := Real.rpow_natCast _ _
  have hnp : n ≤ p := by dsimp [p]; omega
  have h2 : (2:ℝ)^n ≤ 4^p :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hnp).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)≤4) p)
  refine ⟨p,by dsimp [p]; omega,by dsimp [p]; omega,?_,?_⟩
  · exact (show (V.card:ℝ)≤x by dsimp [x]; linarith).trans (hn.trans h2)
  · have hc := (Nat.ceil_lt_add_one hlog).le
    dsimp only [p,n]
    push_cast
    linarith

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
