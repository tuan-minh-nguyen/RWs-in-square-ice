import SquareIce.Analysis.CellDualityGrid
import SquareIce.Analysis.CellEnergyResidual

/-!
# Adjoint-harmonic mean estimate

Use the exact free-cell minimum and the residual-space inner product.
The inverse comparison is proved by testing at the exchanged, scaled
mean datum, so a separate matrix inverse order library is not required.
-/

open scoped BigOperators InnerProductSpace
namespace SquareIce.FiniteCell.Grid
open SquareIce.CellGrid
open SquareIce.CellGrid.Rect
noncomputable section

/-- Cauchy-Schwarz for the actual coarse quadratic form. -/
theorem coarse_quadratic_cauchySchwarz (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (P Q : Datum2) :
    |inner ℝ P (coarseOperator ν hν (streamOperator U g) (datumConstant U)
        (potZero U) (solZero U) Q)|^2 ≤
      inner ℝ P (coarseOperator ν hν (streamOperator U g) (datumConstant U)
        (potZero U) (solZero U) P) *
      inner ℝ Q (coarseOperator ν hν (streamOperator U g) (datumConstant U)
        (potZero U) (solZero U) Q) := by
  let K := streamOperator U g
  let X := primalMinimizer ν hν K (datumConstant U) (potZero U) (solZero U) P
  let Y := primalMinimizer ν hν K (datumConstant U) (potZero U) (solZero U) Q
  let x := residualTransform ν hν K X
  let y := residualTransform ν hν K Y
  have h := (sq_le_sq₀ (abs_nonneg (inner ℝ x y))
    (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr (abs_real_inner_le_norm x y)
  have he : inner ℝ x y =
      inner ℝ P (coarseOperator ν hν K (datumConstant U) (potZero U) (solZero U) Q) := by
    dsimp only [x,y,X,Y]
    rw [inner_cellOperator,← coarseOperator_inner]
  have hx : ‖x‖^2 =
      inner ℝ P (coarseOperator ν hν K (datumConstant U) (potZero U) (solZero U) P) := by
    dsimp only [x,X]
    rw [norm_residualTransform_sq,← coarseOperator_energy]
  have hy : ‖y‖^2 =
      inner ℝ Q (coarseOperator ν hν K (datumConstant U) (potZero U) (solZero U) Q) := by
    dsimp only [y,Y]
    rw [norm_residualTransform_sq,← coarseOperator_energy]
  rw [he,mul_pow,hx,hy] at h
  exact h

/-- The actual free competitor formed from an adjoint-harmonic gradient
has energy exactly twice the symmetric energy. -/
theorem harmonic_free_energy (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (w : EdgeField U) :
    streamEnergy ν (streamOperator U g)
      (pair w (-adjointFlux ν (streamOperator U g) w)) = 2*ν*‖w‖^2 := by
  let K := streamOperator U g
  have hk : K.adjoint = -K := stream_skewAdjoint U g
  have he : -adjointFlux ν K w-K w = (-ν) • w := by
    unfold adjointFlux
    rw [hk,LinearMap.neg_apply]
    module
  unfold streamEnergy
  change ν*‖w‖^2+ν⁻¹*‖-adjointFlux ν K w-K w‖^2 = _
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp [hν.ne'] <;> ring

/-- The exact celmean bound on the actual weighted rectangle, with no
assumption that the adjoint-harmonic potential has zero boundary values.
The coarse upper bound is its literal quadratic Loewner inequality. -/
theorem adjointHarmonic_mean_bound (U : Rect) (g : Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) {s C₀ : ℝ} (hs : 0 < s) (hC₀ : 0 ≤ C₀)
    (hA : ∀ P : Datum2, inner ℝ P (coarseOperator ν hν
      (streamOperator U g) (datumConstant U) (potZero U) (solZero U) P) ≤
      C₀*(s*‖WithLp.fst P‖^2+s⁻¹*‖WithLp.snd P‖^2))
    (w : EdgeField U)
    (hw : w ∈ adjointHarmonic ν (streamOperator U g) (pot U) (potZero U)) :
    s*‖datumMean U w‖^2+s⁻¹*‖datumMean U (-adjointFlux ν (streamOperator U g) w)‖^2
      ≤ 2*C₀*ν*‖w‖^2 := by
  let K := streamOperator U g
  let J := -adjointFlux ν K w
  let p := datumMean U w
  let q := datumMean U J
  let P : Datum2 := pair p q
  let Q : Datum2 := pair (s⁻¹ • q) (s • p)
  let A := coarseOperator ν hν K (datumConstant U) (potZero U) (solZero U)
  let Aequiv := coarseEquiv ν hν K (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U)
    (datum_mean_potZero U) (datum_mean_solZero U)
  let X := Aequiv.symm (exchange (EuclideanSpace ℝ (Fin 2)) P)
  let d := s*‖p‖^2+s⁻¹*‖q‖^2
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hAX : A X = exchange (EuclideanSpace ℝ (Fin 2)) P :=
    Aequiv.apply_symm_apply _
  have hex : exchange (EuclideanSpace ℝ (Fin 2)) (A X) = P := by
    rw [hAX,exchange_exchange]
  have hfree : streamEnergy ν K (pair w J) ∈
      freeEnergies ν K (datumMean U) (pot U) (sol U) P := by
    refine ⟨pair w J,⟨hw.1,?_⟩,rfl,rfl⟩
    exact (sol U).neg_mem hw.2
  have hmin := (grid_celfree U g ν hν P).2 hfree
  have hdual := dualCoarseOperator_quadratic_on_range ν hν K
    (datumConstant U) (datumMean U) (potZero U) (solZero U)
    (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U) X
  change inner ℝ (exchange (EuclideanSpace ℝ (Fin 2)) (A X))
    (dualCoarseOperator ν hν K (datumConstant U) (datumMean U) (potZero U)
      (solZero U) (datum_mean_constant U) (datum_mean_potZero U) (datum_mean_solZero U)
      (exchange (EuclideanSpace ℝ (Fin 2)) (A X))) = inner ℝ X (A X) at hdual
  rw [hex] at hdual
  change inner ℝ P (dualCoarseOperator ν hν K (datumConstant U) (datumMean U)
    (potZero U) (solZero U) (datum_mean_constant U) (datum_mean_potZero U)
    (datum_mean_solZero U) P) ≤ streamEnergy ν K (pair w J) at hmin
  rw [hdual] at hmin
  have hx : inner ℝ X (A X) ≤ 2*ν*‖w‖^2 :=
    hmin.trans_eq (harmonic_free_energy U g ν hν w)
  have hx0 : 0 ≤ inner ℝ X (A X) := by
    dsimp only [A]
    rw [coarseOperator_energy,← norm_residualTransform_sq ν hν K]
    positivity
  have hQnorm : s*‖WithLp.fst Q‖^2+s⁻¹*‖WithLp.snd Q‖^2=d := by
    dsimp only [Q,d]
    simp only [withLp_fst_pair,withLp_snd_pair,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs]
    field_simp [hs.ne'] <;> ring
  have hQ : inner ℝ Q (A Q) ≤ C₀*d := by
    have h := hA Q
    rw [hQnorm] at h
    exact h
  have hpair : inner ℝ Q (A X)=d := by
    rw [hAX]
    change inner ℝ (pair (s⁻¹ • q) (s • p)) (pair q p) = _
    rw [inner_pair,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    dsimp only [d]
    ring
  have hcs := coarse_quadratic_cauchySchwarz U g ν hν Q X
  change |inner ℝ Q (A X)|^2 ≤ inner ℝ Q (A Q)*inner ℝ X (A X) at hcs
  rw [hpair,abs_of_nonneg hd] at hcs
  have hh := hcs.trans (mul_le_mul hQ hx hx0 (mul_nonneg hC₀ hd))
  change d ≤ _
  by_cases hzero : d=0
  · rw [hzero]; positivity
  · have hdpos := lt_of_le_of_ne hd (Ne.symm hzero)
    apply le_of_mul_le_mul_left _ hdpos
    nlinarith only [hh]

end
end SquareIce.FiniteCell.Grid
