import SquareIce.Analysis.MassiveResponse.SpectralMassResponseWindow
import SquareIce.InfiniteVolume.TiledResidualDual

/-!
# Ice-rule control of the actual dual-skew energy

The pointwise inequalities here use only the four local square-ice arrow
coefficients.  In particular, no weighted resolvent comparison is used.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate
open MeasureTheory ComplexConjugate InnerProductSpace RCLike

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair

noncomputable section

/-- The four oriented nearest-neighbour steps, in the same order as the
one-quarter prefactor in `dirichletEnergy`. -/
def iceNeighborStep : Fin 4 → Lattice :=
  ![step 0, -step 0, step 1, -step 1]

/-- The real drift coefficients.  Their squares sum to one and their sum is
zero by the ice rule. -/
def iceArrowCoefficient (ω : Environment) : Fin 4 → ℝ :=
  ![(arrow 0 ω 0 : ℝ) / 2, -(arrow 0 ω (-step 0) : ℝ) / 2,
    (arrow 1 ω 0 : ℝ) / 2, -(arrow 1 ω (-step 1) : ℝ) / 2]

/-- Finite real-weight complex Cauchy--Schwarz. -/
theorem normSq_sum_ofReal_mul_le {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (z : ι → ℂ) :
    Complex.normSq (∑ i, (a i : ℂ) * z i) ≤
      (∑ i, a i ^ 2) * ∑ i, Complex.normSq (z i) := by
  have hre := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => (z i).re)
  have him := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun i => (z i).im)
  have hpart : (∑ i, (z i).re ^ 2) + (∑ i, (z i).im ^ 2) ≤
      ∑ i, Complex.normSq (z i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg (z i).re, sq_nonneg (z i).im]
  rw [Complex.normSq_apply]
  simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_im, add_zero]
  have hA : 0 ≤ ∑ i, a i ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (a i))
  have hprod := mul_le_mul_of_nonneg_left hpart hA
  nlinarith

/-- The literal skew part is the signed four-drift sum. -/
theorem coeFn_skewPart_ice (D : StationaryModel) (v : D.H) :
    D.skewPart v =ᵐ[D.π] fun ω => ∑ k : Fin 4,
      (iceArrowCoefficient ω k : ℂ) *
        (v (translate (iceNeighborStep k) ω) - v ω) := by
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (D.G v - D.Gadjoint v),
    Lp.coeFn_sub (D.G v) (D.Gadjoint v), D.coeFn_G v,
    D.coeFn_Gadjoint v] with ω hhalf hsub hG hGa
  change ((2 : ℂ)⁻¹ • (D.G v - D.Gadjoint v)) ω = _
  rw [hhalf]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [hG, hGa]
  have hi := sum_arrowDivergence ω
  simp only [Fin.sum_univ_two] at hi
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, iceArrowCoefficient,
    iceNeighborStep, forwardRate, backwardRate, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons, arrow_translate, zero_add,
    neg_add_cancel]
  push_cast
  linear_combination (-v ω / 2) * hi

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The four local arrow coefficients are a unit vector in the unweighted
Euclidean norm. -/
theorem iceArrowCoefficient_sum_sq (ω : Environment) :
    ∑ k, iceArrowCoefficient ω k ^ 2 = 1 := by
  rcases arrow_pm 0 ω 0 with h00 | h00 <;>
    rcases arrow_pm 0 ω (-step 0) with h0m | h0m <;>
    rcases arrow_pm 1 ω 0 with h10 | h10 <;>
    rcases arrow_pm 1 ω (-step 1) with h1m | h1m <;>
    simp_all [iceArrowCoefficient, Fin.sum_univ_four, step_zero, step_one,
      arrow_zero, arrow_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.tail_cons] <;> norm_num

/-- Ice-rule cancellation for the complex drift coefficients. -/
theorem iceArrowCoefficient_sum (ω : Environment) :
    ∑ k, (iceArrowCoefficient ω k : ℂ) = 0 := by
  have hi := sum_arrowDivergence ω
  simp only [Fin.sum_univ_two] at hi
  simp only [Fin.sum_univ_four, iceArrowCoefficient, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons]
  push_cast
  linear_combination (-1 / 2 : ℂ) * hi

/-- Pointwise unweighted ice-rule Dirichlet inequality. -/
theorem norm_sq_skewPart_le_pointwise (D : StationaryModel) (v : D.H) :
    ∀ᵐ ω ∂D.π, ‖D.skewPart v ω‖ ^ 2 ≤
      ∑ k : Fin 4, ‖v (translate (iceNeighborStep k) ω) - v ω‖ ^ 2 := by
  filter_upwards [coeFn_skewPart_ice D v] with ω hω
  rw [hω]
  simp only [← Complex.normSq_eq_norm_sq]
  calc
    Complex.normSq (∑ k : Fin 4, (iceArrowCoefficient ω k : ℂ) *
        (v (translate (iceNeighborStep k) ω) - v ω)) ≤
      (∑ k, iceArrowCoefficient ω k ^ 2) *
        ∑ k : Fin 4, Complex.normSq (v (translate (iceNeighborStep k) ω) - v ω) :=
      normSq_sum_ofReal_mul_le _ _
    _ = _ := by rw [iceArrowCoefficient_sum_sq, one_mul]

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- An oriented translate-difference in the stationary `L²` space. -/
noncomputable def iceTranslationDifference (D : StationaryModel) (v : D.H)
    (k : Fin 4) : D.H :=
  D.translateL (iceNeighborStep k) v - v

theorem coeFn_iceTranslationDifference (D : StationaryModel) (v : D.H)
    (k : Fin 4) :
    iceTranslationDifference D v k =ᵐ[D.π] fun ω =>
      v (translate (iceNeighborStep k) ω) - v ω := by
  filter_upwards [Lp.coeFn_sub (D.translateL (iceNeighborStep k) v) v,
    D.coeFn_translateL (iceNeighborStep k) v] with ω hsub htrans
  change (D.translateL (iceNeighborStep k) v - v) ω = _
  rw [hsub]
  simp only [Pi.sub_apply, htrans]

/-- Exact norm representation for an arbitrary stationary `L²` observable. -/
theorem norm_sq_eq_integral_sq {μ : Measure Environment} (v : Lp ℂ 2 μ) :
    ‖v‖ ^ 2 = ∫ ω, ‖v ω‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)]
  apply integral_congr_ae
  filter_upwards with ω
  simp [pow_two]

/-- The four differences have exactly four times the primal Dirichlet energy
(the latter has the manuscript's prefactor `1/4`). -/
theorem sum_norm_sq_iceTranslationDifference (D : StationaryModel) (v : D.H) :
    (∑ k, ‖iceTranslationDifference D v k‖ ^ 2) =
      4 * D.dirichletEnergy v := by
  unfold iceTranslationDifference iceNeighborStep dirichletEnergy
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.tail_cons]
  ring

/-- Integrated ice-rule Dirichlet inequality for the literal skew part. -/
theorem norm_sq_skewPart_le_four_dirichletEnergy (D : StationaryModel)
    (v : D.H) :
    ‖D.skewPart v‖ ^ 2 ≤ 4 * D.dirichletEnergy v := by
  let z : Fin 4 → D.H := iceTranslationDifference D v
  have hpoint : ∀ᵐ ω ∂D.π, ‖D.skewPart v ω‖ ^ 2 ≤ ∑ k, ‖z k ω‖ ^ 2 := by
    filter_upwards [norm_sq_skewPart_le_pointwise D v,
      ae_all_iff.2 (fun k => coeFn_iceTranslationDifference D v k)] with ω hω hz
    calc
      ‖D.skewPart v ω‖ ^ 2 ≤
          ∑ k : Fin 4, ‖v (translate (iceNeighborStep k) ω) - v ω‖ ^ 2 := hω
      _ = ∑ k, ‖z k ω‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hz k]
  have hskew : Integrable (fun ω => ‖D.skewPart v ω‖ ^ 2) D.π :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (D.skewPart v))
  have hzint (k : Fin 4) : Integrable (fun ω => ‖z k ω‖ ^ 2) D.π :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (z k))
  calc
    ‖D.skewPart v‖ ^ 2 = ∫ ω, ‖D.skewPart v ω‖ ^ 2 ∂D.π :=
      norm_sq_eq_integral_sq _
    _ ≤ ∫ ω, ∑ k, ‖z k ω‖ ^ 2 ∂D.π := by
      apply integral_mono_ae hskew
      · exact integrable_finsetSum Finset.univ (fun k _ => hzint k)
      · exact hpoint
    _ = ∑ k, ∫ ω, ‖z k ω‖ ^ 2 ∂D.π := by
      exact integral_finsetSum Finset.univ (fun k _ => hzint k)
    _ = ∑ k, ‖z k‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [norm_sq_eq_integral_sq]
    _ = 4 * D.dirichletEnergy v := by
      exact sum_norm_sq_iceTranslationDifference D v

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel
open SquareIce.Analysis SquareIce.Analysis.DissipativeSkewPair

noncomputable section

variable (D : StationaryModel)

/-- The actual dual-skew energy is controlled by the Dirichlet part of the
reversible minimizer.  The bound is unweighted: the resolvent enters only
through `hMinusEnergy_le_inv_mass_norm_sq`. -/
theorem dualSkewEnergy_le_four_mul_inv_mass_mul_dirichletEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      4 * lambda⁻¹ * D.dirichletEnergy
        ((D.dissipativeSkewPair.hEquiv hlambda).symm V) := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv hlambda).symm V
  have hcoarse := P.hMinusEnergy_le_inv_mass_norm_sq hlambda (P.A x)
  have hice := norm_sq_skewPart_le_four_dirichletEnergy D x
  calc
    P.dualSkewEnergy hlambda V = P.hMinusEnergy hlambda (P.A x) := rfl
    _ ≤ lambda⁻¹ * ‖P.A x‖ ^ 2 := hcoarse
    _ ≤ lambda⁻¹ * (4 * D.dirichletEnergy x) :=
      mul_le_mul_of_nonneg_left hice (inv_nonneg.mpr hlambda.le)
    _ = 4 * lambda⁻¹ * D.dirichletEnergy x := by ring

/-- Primal-energy form of the ice-rule dual-skew estimate. -/
theorem dualSkewEnergy_le_four_mul_inv_mass_mul_energy_defect
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      4 * lambda⁻¹ *
        (D.dissipativeSkewPair.hMinusEnergy hlambda V -
          lambda * ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2) := by
  have h := dualSkewEnergy_le_four_mul_inv_mass_mul_dirichletEnergy D hlambda V
  have henergy : D.dissipativeSkewPair.hMinusEnergy hlambda V =
      lambda * ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2 +
        D.dirichletEnergy ((D.dissipativeSkewPair.hEquiv hlambda).symm V) := by
    rw [D.dissipativeSkewPair.hMinusEnergy_eq_hEnergy_inverse]
    exact D.dissipativeSkewPair_hEnergy _ _
  rw [henergy]
  simpa only [add_sub_cancel_left] using h

/-- The mass-uniform coarse skew estimate supplied by the ice rule.  This is
weaker than the still-missing `K*a*sqrt(a)` input, but it is an estimate for the
literal physical operator, not for generic spectral weights. -/
theorem dualSkewEnergy_le_four_mul_inv_mass_mul_dualEnergy
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      4 * lambda⁻¹ * D.dissipativeSkewPair.hMinusEnergy hlambda V := by
  have h := dualSkewEnergy_le_four_mul_inv_mass_mul_energy_defect D hlambda V
  have hnonneg : 0 ≤ lambda *
      ‖(D.dissipativeSkewPair.hEquiv hlambda).symm V‖ ^ 2 := by positivity
  have hinv : 0 ≤ 4 * lambda⁻¹ := by positivity
  nlinarith

/-- A rigorous lower floor for the actual nonreversible response.  The factor
`2` is the repository's actual-response normalization; this is only the coarse
floor `2*lambda/(lambda+4)*a`, not a square-root logarithmic asymptotic. -/
theorem iceRule_massiveResponse_lower_floor
    {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    (2 * lambda / (lambda + 4)) *
        D.dissipativeSkewPair.hMinusEnergy hlambda V ≤
      D.massiveResponse hlambda V := by
  let P := D.dissipativeSkewPair
  let a : ℝ := P.hMinusEnergy hlambda V
  let s : ℝ := P.dualSkewEnergy hlambda V
  have ha : 0 ≤ a := P.hMinusEnergy_nonneg hlambda V
  have hs : 0 ≤ s := P.dualSkewEnergy_nonneg hlambda V
  have hskew : s ≤ 4 * lambda⁻¹ * a :=
    dualSkewEnergy_le_four_mul_inv_mass_mul_dualEnergy D hlambda V
  have hlower := D.dualEnergy_sq_div_add_dualSkewEnergy_le_massiveResponse hlambda V
  change 2 * (a ^ 2 / (a + s)) ≤ D.massiveResponse hlambda V at hlower
  by_cases ha0 : a = 0
  · change (2 * lambda / (lambda + 4)) * a ≤ D.massiveResponse hlambda V
    rw [ha0]
    simpa using D.massiveResponse_nonneg hlambda V
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hden : 0 < a + 4 * lambda⁻¹ * a := by
    have : 0 ≤ 4 * lambda⁻¹ * a := by positivity
    linarith
  have hsmall : 0 < a + s := by linarith
  have hdenle : a + s ≤ a + 4 * lambda⁻¹ * a := by linarith
  have hfrac : a ^ 2 / (a + 4 * lambda⁻¹ * a) ≤ a ^ 2 / (a + s) :=
    div_le_div_of_nonneg_left (sq_nonneg a) hsmall hdenle
  have hid : (2 * lambda / (lambda + 4)) * a =
      2 * (a ^ 2 / (a + 4 * lambda⁻¹ * a)) := by
    field_simp [ne_of_gt hlambda, ne_of_gt hden, ne_of_gt hapos]
  calc
    (2 * lambda / (lambda + 4)) *
        D.dissipativeSkewPair.hMinusEnergy hlambda V =
        2 * (a ^ 2 / (a + 4 * lambda⁻¹ * a)) := hid
    _ ≤ 2 * (a ^ 2 / (a + s)) :=
      mul_le_mul_of_nonneg_left hfrac (by norm_num)
    _ ≤ D.massiveResponse hlambda V := hlower

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The zero-sum ice rule permits an arbitrary centre in the pointwise
Cauchy--Schwarz estimate. -/
theorem norm_sq_skewPart_le_centered_pointwise (D : StationaryModel)
    (v : D.H) (c : Environment → ℂ) :
    ∀ᵐ ω ∂D.π, ‖D.skewPart v ω‖ ^ 2 ≤
      ∑ k : Fin 4, ‖v (translate (iceNeighborStep k) ω) - v ω - c ω‖ ^ 2 := by
  filter_upwards [coeFn_skewPart_ice D v] with ω hω
  let a : Fin 4 → ℝ := iceArrowCoefficient ω
  let z : Fin 4 → ℂ := fun k => v (translate (iceNeighborStep k) ω) - v ω
  have hshift : (∑ k, (a k : ℂ) * (z k - c ω)) = ∑ k, (a k : ℂ) * z k := by
    calc
      (∑ k, (a k : ℂ) * (z k - c ω)) =
          ∑ k, ((a k : ℂ) * z k - (a k : ℂ) * c ω) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [mul_sub]
      _ = (∑ k, (a k : ℂ) * z k) - ∑ k, (a k : ℂ) * c ω := by
        rw [Finset.sum_sub_distrib]
      _ = (∑ k, (a k : ℂ) * z k) - (∑ k, (a k : ℂ)) * c ω := by
        rw [Finset.sum_mul]
      _ = ∑ k, (a k : ℂ) * z k := by
        rw [iceArrowCoefficient_sum, zero_mul, sub_zero]
  rw [hω]
  change ‖∑ k, (a k : ℂ) * z k‖ ^ 2 ≤ _
  rw [← hshift]
  simp only [← Complex.normSq_eq_norm_sq]
  calc
    Complex.normSq (∑ k, (a k : ℂ) * (z k - c ω)) ≤
        (∑ k, a k ^ 2) * ∑ k, Complex.normSq (z k - c ω) :=
      normSq_sum_ofReal_mul_le _ _
    _ = _ := by rw [iceArrowCoefficient_sum_sq, one_mul]

/-- Exact Lagrange defect for four complex increments centred by `S/2`,
when their sum is `2*S`. -/
theorem sum_four_normSq_sub_half_center (z : Fin 4 → ℂ) (S : ℂ)
    (hsum : ∑ k, z k = 2 * S) :
    (∑ k, Complex.normSq (z k - S / 2)) =
      (∑ k, Complex.normSq (z k)) - Complex.normSq S := by
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Fin.sum_univ_four, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
    Complex.normSq_apply] at hre him ⊢
  norm_num at hre him ⊢
  linear_combination (-S.re) * hre + (-S.im) * him

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

namespace SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew

open SquareIce SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryModel

noncomputable section

/-- The explicit symmetric generator is one half of the four-drift sum. -/
theorem sum_iceTranslationDifference_eq_two_symmetricPart
    (D : StationaryModel) (v : D.H) :
    ∀ᵐ ω ∂D.π, (∑ k, iceTranslationDifference D v k ω) =
      2 * D.symmetricPart v ω := by
  filter_upwards [D.coeFn_explicitSymmetric v,
    ae_all_iff.2 (fun k => coeFn_iceTranslationDifference D v k)] with ω hS hz
  have hs : D.symmetricPart v = D.explicitSymmetric v :=
    D.symmetricPart_eq_explicit v
  rw [hs, hS]
  simp_rw [hz]
  simp only [Fin.sum_univ_four, Fin.sum_univ_two, iceNeighborStep,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  ring

/-- Centred ice-rule inequality.  The defect is exactly the squared symmetric
part, again without any resolvent weighting. -/
theorem norm_sq_skewPart_le_four_dirichletEnergy_sub_symmetricPart
    (D : StationaryModel) (v : D.H) :
    ‖D.skewPart v‖ ^ 2 ≤
      4 * D.dirichletEnergy v - ‖D.symmetricPart v‖ ^ 2 := by
  let z : Fin 4 → D.H := iceTranslationDifference D v
  let S : D.H := D.symmetricPart v
  have hsum : ∀ᵐ ω ∂D.π, (∑ k, z k ω) = 2 * S ω :=
    sum_iceTranslationDifference_eq_two_symmetricPart D v
  have hpoint : ∀ᵐ ω ∂D.π, ‖D.skewPart v ω‖ ^ 2 ≤
      (∑ k, ‖z k ω‖ ^ 2) - ‖S ω‖ ^ 2 := by
    filter_upwards [norm_sq_skewPart_le_centered_pointwise D v
      (fun ω => S ω / 2), hsum,
      ae_all_iff.2 (fun k => coeFn_iceTranslationDifference D v k)] with ω hc hs hz
    calc
      ‖D.skewPart v ω‖ ^ 2 ≤
          ∑ k : Fin 4, ‖v (translate (iceNeighborStep k) ω) - v ω - S ω / 2‖ ^ 2 := hc
      _ = ∑ k, ‖z k ω - S ω / 2‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hz k]
      _ = (∑ k, ‖z k ω‖ ^ 2) - ‖S ω‖ ^ 2 := by
        have hid := sum_four_normSq_sub_half_center (fun k => z k ω) (S ω) hs
        simpa only [Complex.normSq_eq_norm_sq] using hid
  have hskew : Integrable (fun ω => ‖D.skewPart v ω‖ ^ 2) D.π :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (D.skewPart v))
  have hzint (k : Fin 4) : Integrable (fun ω => ‖z k ω‖ ^ 2) D.π :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp (z k))
  have hSint : Integrable (fun ω => ‖S ω‖ ^ 2) D.π :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1
      (Lp.memLp S)
  have hsumint : Integrable (fun ω => ∑ k, ‖z k ω‖ ^ 2) D.π :=
    integrable_finsetSum Finset.univ (fun k _ => hzint k)
  calc
    ‖D.skewPart v‖ ^ 2 = ∫ ω, ‖D.skewPart v ω‖ ^ 2 ∂D.π :=
      norm_sq_eq_integral_sq _
    _ ≤ ∫ ω, ((∑ k, ‖z k ω‖ ^ 2) - ‖S ω‖ ^ 2) ∂D.π :=
      integral_mono_ae hskew (hsumint.sub hSint) hpoint
    _ = (∫ ω, ∑ k, ‖z k ω‖ ^ 2 ∂D.π) - ∫ ω, ‖S ω‖ ^ 2 ∂D.π := by
      rw [integral_sub hsumint hSint]
    _ = (∑ k, ∫ ω, ‖z k ω‖ ^ 2 ∂D.π) - ∫ ω, ‖S ω‖ ^ 2 ∂D.π := by
      rw [integral_finsetSum Finset.univ (fun k _ => hzint k)]
    _ = (∑ k, ‖z k‖ ^ 2) - ‖S‖ ^ 2 := by
      rw [(norm_sq_eq_integral_sq S).symm]
      apply congrArg (fun r : ℝ => r - ‖S‖ ^ 2)
      apply Finset.sum_congr rfl
      intro k hk
      exact (norm_sq_eq_integral_sq (z k)).symm
    _ = 4 * D.dirichletEnergy v - ‖D.symmetricPart v‖ ^ 2 := by
      rw [sum_norm_sq_iceTranslationDifference]

/-- Dual-skew form of the centred ice-rule estimate. -/
theorem dualSkewEnergy_le_inv_mass_mul_centered_dirichlet_defect
    (D : StationaryModel) {lambda : ℝ} (hlambda : 0 < lambda) (V : D.H) :
    D.dissipativeSkewPair.dualSkewEnergy hlambda V ≤
      lambda⁻¹ *
        (4 * D.dirichletEnergy ((D.dissipativeSkewPair.hEquiv hlambda).symm V) -
          ‖D.symmetricPart ((D.dissipativeSkewPair.hEquiv hlambda).symm V)‖ ^ 2) := by
  let P := D.dissipativeSkewPair
  let x : D.H := (P.hEquiv hlambda).symm V
  have hcoarse := P.hMinusEnergy_le_inv_mass_norm_sq hlambda (P.A x)
  have hice := norm_sq_skewPart_le_four_dirichletEnergy_sub_symmetricPart D x
  calc
    P.dualSkewEnergy hlambda V = P.hMinusEnergy hlambda (P.A x) := rfl
    _ ≤ lambda⁻¹ * ‖P.A x‖ ^ 2 := hcoarse
    _ ≤ lambda⁻¹ * (4 * D.dirichletEnergy x - ‖D.symmetricPart x‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hice (inv_nonneg.mpr hlambda.le)

end
end SquareIce.InfiniteVolume.StationaryModel.ActualDualSkew
