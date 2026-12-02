import SquareIce.Analysis.CovarianceHerglotz
import SquareIce.Analysis.RegularFejerRawApproximation

set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators ComplexConjugate RCLike ComplexOrder NNReal ENNReal
open MeasureTheory Filter RCLike Topology
open Classical

namespace SquareIce.Analysis.Herglotz

noncomputable section

open SquareIce.Analysis.RegularFejer
open SquareIce.Analysis.O2SpectralExistence
open SquareIce.Analysis.O2FiniteSpectralDensity

/-- Fourier coefficients of the nonnegative Fejér density are exactly the
triangular weights. -/
theorem fourierCoeff_fejerKernel (N : ℕ) (z : ℤ) :
    fourierCoeff (AddCircle.fejerKernel (T := 1) N) z = fejerWeight N z := by
  unfold fourierCoeff AddCircle.fejerKernel fejerWeight
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · classical
    have hint (m : ℤ) :
        (∫ x : AddCircle (1 : ℝ), fourier (-z) x *
          ((((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourier m x)
          ∂AddCircle.haarAddCircle) =
        if m = z then (((N + 1 - m.natAbs : ℕ) : ℂ) /
          ((N + 1 : ℕ) : ℂ)) else 0 := by
      have heq : (fun x : AddCircle (1 : ℝ) => fourier (-z) x *
          ((((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourier m x)) =
          fun x => (((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
            fourier (m - z) x := by
        funext x
        calc
          _ = (((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
              (fourier (-z) x * fourier m x) := by ring
          _ = _ := by
            rw [← fourier_add]
            congr 2
            abel_nf
      rw [heq, integral_const_mul, AddCircle.integral_fourier]
      by_cases hmz : m = z
      · subst m
        simp
      · have hmz' : m - z ≠ 0 := sub_ne_zero.mpr hmz
        simp [hmz, hmz']
    simp_rw [hint]
    by_cases hz : z ∈ AddCircle.fourierIndices N
    · rw [Finset.sum_eq_single z]
      · simp
      · intro m hm hmz
        simp [hmz]
      · simp [hz]
    · have hw : (((N + 1 - z.natAbs : ℕ) : ℂ) /
          ((N + 1 : ℕ) : ℂ)) = 0 := by
        rw [AddCircle.mem_fourierIndices_iff_natAbs_le] at hz
        have hsub : N + 1 - z.natAbs = 0 := by omega
        simp [hsub]
      calc
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          simp only [ite_eq_right_iff]
          intro hmz
          subst m
          exact (hz hm).elim
        _ = _ := hw.symm
  · intro m hm
    have heq : (fun x : AddCircle (1 : ℝ) => fourier (-z) x *
        ((((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourier m x)) =
        fun x => (((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
          fourier (m - z) x := by
      funext x
      calc
        _ = (((N + 1 - m.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
            (fourier (-z) x * fourier m x) := by ring
        _ = _ := by
          rw [← fourier_add]
          congr 2
          abel_nf
    rw [heq]
    exact (AddCircle.integrable_fourier (m - z)).const_mul _

/-- The nonnegative real Fejér density as an NNReal-valued function. -/
def fejerDensity (N : ℕ) (x : AddCircle (1 : ℝ)) : ℝ≥0 :=
  Real.toNNReal (AddCircle.fejerKernel N x).re

lemma measurable_fejerDensity (N : ℕ) : Measurable (fejerDensity N) := by
  exact ((Complex.continuous_re.comp (AddCircle.continuous_fejerKernel N)).measurable).real_toNNReal

/-- Probability measure with the exact nonnegative Fejér density. -/
def fejerMeasure (N : ℕ) : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle.withDensity (fun x => (fejerDensity N x : ℝ≥0∞))

private def fejerKernelContinuous (N : ℕ) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨AddCircle.fejerKernel N, AddCircle.continuous_fejerKernel N⟩

instance isFiniteMeasure_fejerMeasure (N : ℕ) : IsFiniteMeasure (fejerMeasure N) := by
  apply isFiniteMeasure_withDensity
  apply ne_of_lt
  calc
    (∫⁻ x, (fejerDensity N x : ℝ≥0∞) ∂AddCircle.haarAddCircle) ≤
        ∫⁻ _x : AddCircle (1 : ℝ), ENNReal.ofReal ‖fejerKernelContinuous N‖
          ∂AddCircle.haarAddCircle := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (AddCircle.fejerKernel N x).re ≤ _
      apply ENNReal.ofReal_le_ofReal
      exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        (ContinuousMap.norm_coe_le_norm (fejerKernelContinuous N) x))
    _ < ∞ := by simp

lemma integral_fourier_fejerMeasure (N : ℕ) (z : ℤ) :
    (∫ x, fourier z x ∂fejerMeasure N) = fejerWeight N z := by
  unfold fejerMeasure
  rw [integral_withDensity_eq_integral_smul (measurable_fejerDensity N)]
  have he : (fun x : AddCircle (1 : ℝ) => fejerDensity N x • fourier z x) =
      fun x => fourier z x • AddCircle.fejerKernel N x := by
    funext x
    have hk : ((AddCircle.fejerKernel N x).re : ℂ) = AddCircle.fejerKernel N x := by
      apply Complex.ext
      · rfl
      · simp [AddCircle.fejerKernel_im]
    change (((Real.toNNReal (AddCircle.fejerKernel N x).re : ℝ) : ℂ) * fourier z x) =
      fourier z x * AddCircle.fejerKernel N x
    rw [Real.coe_toNNReal _ (AddCircle.fejerKernel_nonneg N x), hk]
    ring
  rw [he]
  have h := fourierCoeff_fejerKernel N (-z)
  unfold fourierCoeff at h
  simpa only [neg_neg, fejerWeight, Int.natAbs_neg] using h

theorem integral_covarianceQuadratic_fourier {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (t : Finset ℤ) (a : ℤ → ℂ) :
    (∫ x, conj (∑ u ∈ t, a u * fourier u x) * (∑ u ∈ t, a u * fourier u x) ∂μ) =
      ∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * (∫ x, fourier (v - u) x ∂μ) := by
  have hfi (z : ℤ) : Integrable (fun x : AddCircle (1 : ℝ) => fourier z x) μ :=
    (fourier z).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum (x : AddCircle (1 : ℝ)) :
      conj (∑ u ∈ t, a u * fourier u x) * (∑ u ∈ t, a u * fourier u x) =
        ∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * fourier (v - u) x := by
    simp only [map_sum, map_mul]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [sub_eq_add_neg, fourier_add, fourier_neg]
    ring
  simp_rw [hsum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro v hv
      exact integral_const_mul _ _
    · intro v hv
      exact (hfi (v - u)).const_mul _
  · intro u hu
    exact integrable_finsetSum t (fun v hv => (hfi (v - u)).const_mul _)

theorem positiveDefinite_of_fourier_moments {μ : Measure (AddCircle (1 : ℝ))}
    [IsFiniteMeasure μ] (c : ℤ → ℂ)
    (hν : ∀ z, (∫ x, fourier z x ∂μ) = c z) : PositiveDefinite c := by
  intro t a
  have heq := integral_covarianceQuadratic_fourier (μ := μ) t a
  simp_rw [hν] at heq
  rw [← heq]
  have he : (fun x : AddCircle (1 : ℝ) =>
      conj (∑ u ∈ t, a u * fourier u x) * (∑ u ∈ t, a u * fourier u x)) =
      fun x => ((Complex.normSq (∑ u ∈ t, a u * fourier u x) : ℝ) : ℂ) := by
    funext x
    exact Complex.normSq_eq_conj_mul_self.symm
  have hi : (∫ x : AddCircle (1 : ℝ),
      ((Complex.normSq (∑ u ∈ t, a u * fourier u x) : ℝ) : ℂ) ∂μ) =
    ((∫ x : AddCircle (1 : ℝ),
      Complex.normSq (∑ u ∈ t, a u * fourier u x) ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [he, hi]
  exact integral_nonneg (fun _ => Complex.normSq_nonneg _)

/-- Positive definiteness of the one-dimensional Fejér multiplier. -/
theorem positiveDefinite_fejerWeight (N : ℕ) : PositiveDefinite (fejerWeight N) :=
  positiveDefinite_of_fourier_moments (μ := fejerMeasure N) (fejerWeight N)
    (integral_fourier_fejerMeasure N)

/-- The Fejér weights are real and even. -/
theorem hermitian_fejerWeight (N : ℕ) : HermitianCovariance (fejerWeight N) := by
  intro z
  simp [fejerWeight]

/-- Pullback of positive-definite covariance along an additive homomorphism. -/
theorem PositiveDefinite.comp_addMonoidHom {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] (φ : G →+ H) {c : H → ℂ} (hc : PositiveDefinite c)
    (hch : HermitianCovariance c) : PositiveDefinite (fun z => c (φ z)) := by
  intro t a
  have hA := posSemidef_toeplitz hc hch
  have hrestrict := hA.submatrix (fun u : t => φ (u : G))
  have h := hrestrict.re_dotProduct_nonneg (fun u : t => a u)
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply,
    Pi.star_apply, RCLike.star_def] at h
  simp_rw [← map_sub φ] at h
  change 0 ≤ re (∑ u : t, conj (a u) * ∑ v : t, c (φ (v - u)) * a v) at h
  have hsubtype (F : G → ℂ) : (∑ u : t, F u) = ∑ u ∈ t, F u :=
    (Finset.sum_subtype t (fun _ => Iff.rfl) F).symm
  have heq : (∑ u : t, conj (a u) * ∑ v : t, c (φ (v - u)) * a v) =
      ∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (φ (v - u)) := by
    calc
      _ = ∑ u ∈ t, conj (a u) * ∑ v : t, c (φ (v - u)) * a v :=
        hsubtype (fun u : G => conj (a u) * ∑ v : t, c (φ (v - u)) * a v)
      _ = ∑ u ∈ t, conj (a u) * ∑ v ∈ t, c (φ (v - u)) * a v := by
        apply Finset.sum_congr rfl
        intro u hu
        exact congrArg (fun w : ℂ => conj (a u) * w)
          (hsubtype (fun v : G => c (φ (v - (u : G))) * a v))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        ring
  rw [← heq]
  exact h

theorem HermitianCovariance.mul {G : Type*} [AddCommGroup G] {c d : G → ℂ}
    (hc : HermitianCovariance c) (hd : HermitianCovariance d) :
    HermitianCovariance (fun z => c z * d z) := by
  intro z
  change c (-z) * d (-z) = conj (c z * d z)
  rw [hc, hd, map_mul]

/-- Product of one-dimensional Fejér weights on the two-torus frequencies. -/
def fejerFrequencyWeight (N : ℕ) (z : Frequency) : ℂ :=
  ∏ i, fejerWeight N (z i)

lemma hermitian_fejerCoordinate (N : ℕ) (i : Fin 2) :
    HermitianCovariance (fun z : Frequency => fejerWeight N (z i)) := by
  intro z
  exact hermitian_fejerWeight N (z i)

lemma positiveDefinite_fejerCoordinate (N : ℕ) (i : Fin 2) :
    PositiveDefinite (fun z : Frequency => fejerWeight N (z i)) :=
  PositiveDefinite.comp_addMonoidHom (Pi.evalAddMonoidHom (fun _ : Fin 2 => ℤ) i)
    (positiveDefinite_fejerWeight N) (hermitian_fejerWeight N)

/-- Positive definiteness of the two-dimensional product Fejér weight. -/
theorem positiveDefinite_fejerFrequencyWeight (N : ℕ) :
    PositiveDefinite (fejerFrequencyWeight N) := by
  have hmul := PositiveDefinite.mul
    (positiveDefinite_fejerCoordinate N 0) (hermitian_fejerCoordinate N 0)
    (positiveDefinite_fejerCoordinate N 1) (hermitian_fejerCoordinate N 1)
  unfold fejerFrequencyWeight
  simpa only [Fin.prod_univ_two] using hmul

/-- The product Fejér weights are real and even. -/
theorem hermitian_fejerFrequencyWeight (N : ℕ) :
    HermitianCovariance (fejerFrequencyWeight N) := by
  have hmul := HermitianCovariance.mul
    (hermitian_fejerCoordinate N 0) (hermitian_fejerCoordinate N 1)
  unfold fejerFrequencyWeight
  simpa only [Fin.prod_univ_two] using hmul

/-- Explicit symmetric finite support of the product Fejér weights. -/
def fejerSupport (N : ℕ) : Finset Frequency :=
  Fintype.piFinset (fun _ => AddCircle.fourierIndices N)

lemma fejerWeight_zero' (N : ℕ) : fejerWeight N 0 = 1 := by
  have hn : ((N + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero N
  simpa [fejerWeight] using div_self hn

lemma fejerFrequencyWeight_zero (N : ℕ) : fejerFrequencyWeight N 0 = 1 := by
  simp [fejerFrequencyWeight, fejerWeight_zero']

lemma fejerWeight_eq_zero_of_not_mem {N : ℕ} {z : ℤ}
    (hz : z ∉ AddCircle.fourierIndices N) : fejerWeight N z = 0 := by
  rw [AddCircle.mem_fourierIndices_iff_natAbs_le] at hz
  have hsub : N + 1 - z.natAbs = 0 := by omega
  simp [fejerWeight, hsub]

lemma fejerFrequencyWeight_eq_zero_of_not_mem {N : ℕ} {z : Frequency}
    (hz : z ∉ fejerSupport N) : fejerFrequencyWeight N z = 0 := by
  rw [fejerSupport, Fintype.mem_piFinset] at hz
  push Not at hz
  obtain ⟨i, hi⟩ := hz
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact fejerWeight_eq_zero_of_not_mem hi

lemma fejerSupport_neg (N : ℕ) : (fejerSupport N).image Neg.neg = fejerSupport N := by
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    rw [fejerSupport, Fintype.mem_piFinset] at hy ⊢
    intro i
    rw [Pi.neg_apply, AddCircle.mem_fourierIndices_iff_natAbs_le, Int.natAbs_neg]
    exact (AddCircle.mem_fourierIndices_iff_natAbs_le N (y i)).mp (hy i)
  · intro hz
    apply Finset.mem_image.mpr
    refine ⟨-z, ?_, neg_neg z⟩
    rw [fejerSupport, Fintype.mem_piFinset] at hz ⊢
    intro i
    rw [Pi.neg_apply, AddCircle.mem_fourierIndices_iff_natAbs_le, Int.natAbs_neg]
    exact (AddCircle.mem_fourierIndices_iff_natAbs_le N (z i)).mp (hz i)

lemma fejerWeight_formula {N : ℕ} {z : ℤ} (hz : z.natAbs ≤ N) :
    fejerWeight N z = 1 - (z.natAbs : ℂ) / ((N + 1 : ℕ) : ℂ) := by
  have hsub : ((N + 1 - z.natAbs : ℕ) : ℂ) =
      ((N + 1 : ℕ) : ℂ) - (z.natAbs : ℂ) := by
    rw [Nat.cast_sub (by omega : z.natAbs ≤ N + 1)]
  rw [fejerWeight, hsub]
  have hn : ((N + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero N
  field_simp

/-- Every fixed Fourier weight tends to one under Fejér averaging. -/
theorem tendsto_fejerWeight (z : ℤ) :
    Tendsto (fun N => fejerWeight N z) atTop (𝓝 1) := by
  have hfrac : Tendsto (fun N : ℕ =>
      (z.natAbs : ℂ) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    have hk := (tendsto_const_nhds (x := (z.natAbs : ℂ))).mul h
    simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_div, one_mul, mul_zero] using hk
  have hlim : Tendsto (fun N : ℕ => (1 : ℂ) -
      (z.natAbs : ℂ) / ((N + 1 : ℕ) : ℂ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hfrac
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop z.natAbs] with N hN
  exact (fejerWeight_formula hN).symm

/-- Product Fejér weights converge pointwise to one. -/
theorem tendsto_fejerFrequencyWeight (z : Frequency) :
    Tendsto (fun N => fejerFrequencyWeight N z) atTop (𝓝 1) := by
  have h0 := tendsto_fejerWeight (z 0)
  have h1 := tendsto_fejerWeight (z 1)
  have h := h0.mul h1
  simpa only [fejerFrequencyWeight, Fin.prod_univ_two, mul_one] using h

/-- Schur regularization of any Hermitian positive-definite two-torus
covariance by the explicitly supported product Fejér multiplier. -/
def regularizedCovariance (N : ℕ) (c : Frequency → ℂ) (z : Frequency) : ℂ :=
  fejerFrequencyWeight N z * c z

lemma regularizedCovariance_zero (N : ℕ) (c : Frequency → ℂ) :
    regularizedCovariance N c 0 = c 0 := by
  rw [regularizedCovariance, fejerFrequencyWeight_zero, one_mul]

lemma positiveDefinite_regularizedCovariance (N : ℕ) {c : Frequency → ℂ}
    (hc : PositiveDefinite c) (hch : HermitianCovariance c) :
    PositiveDefinite (regularizedCovariance N c) :=
  PositiveDefinite.mul (positiveDefinite_fejerFrequencyWeight N)
    (hermitian_fejerFrequencyWeight N) hc hch

lemma hermitian_regularizedCovariance (N : ℕ) {c : Frequency → ℂ}
    (hch : HermitianCovariance c) : HermitianCovariance (regularizedCovariance N c) :=
  HermitianCovariance.mul (hermitian_fejerFrequencyWeight N) hch

lemma regularizedCovariance_eq_zero_of_not_mem {N : ℕ} {c : Frequency → ℂ}
    {z : Frequency} (hz : z ∉ fejerSupport N) : regularizedCovariance N c z = 0 := by
  rw [regularizedCovariance, fejerFrequencyWeight_eq_zero_of_not_mem hz, zero_mul]

/-- Regularized covariance converges back to the original covariance at every
fixed lattice frequency. -/
theorem tendsto_regularizedCovariance (c : Frequency → ℂ) (z : Frequency) :
    Tendsto (fun N => regularizedCovariance N c z) atTop (𝓝 (c z)) := by
  have h := (tendsto_fejerFrequencyWeight z).mul_const (c z)
  simpa only [regularizedCovariance, one_mul] using h

end

end SquareIce.Analysis.Herglotz
