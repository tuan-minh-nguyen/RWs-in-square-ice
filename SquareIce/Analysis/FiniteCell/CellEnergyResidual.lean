import SquareIce.Analysis.FiniteCell.CellResponse
import SquareIce.Analysis.FiniteCell.CellGluing
import SquareIce.Analysis.MassiveResponse.MassiveResponseComparison

/-!
# Cell energy, Poincare, and dual-residual estimates

This module keeps the random tiled-trial construction separate from the
finite-cell analytic estimates.  The first theorem is the deterministic
`celener` calculation in an arbitrary real inner-product space.  Thus it also
applies to the offset-averaged `L²` space once a tiled trial has been built.
-/

namespace SquareIce.FiniteCell.Response

open scoped BigOperators InnerProductSpace
open SquareIce.CellGrid
open SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid

noncomputable section

/-- **Deterministic `celener`, with the literal factor two.**  Let `F` be the
minimizing potential field, `R` its residual, and `G` its zero-boundary
gradient part, so `F = p + G`.  The two hypotheses `hA` and `hD` are precisely
the two displayed consequences of `celj` and `celiso` in `celmass2`, after the
random offset has been used to put all fields in one real `L²` space.

The conclusion has constant one for `0 ≤ d ≤ 1`: no unspecified Cauchy--Young
constant is introduced.  In particular, the left side is the gradient energy
`ν ‖G‖²`, not the full potential-field energy `ν ‖F‖²`. -/
theorem abs_gradientEnergy_sub_celiso_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν s d : ℝ} (hν : 0 < ν) (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p F R G : E) (hF : F = p + G) (hp : ‖p‖ ^ 2 = 1)
    (hGp : inner ℝ G p = 0)
    (hA : ν * (‖F‖ ^ 2 + ‖R‖ ^ 2) = 2 * s + s * d / 2)
    (hD : ν * ‖F - R‖ ^ 2 = s * d / 2) :
    |ν * ‖G‖ ^ 2 - (s - ν)| ≤ s * Real.sqrt d := by
  have hs : 0 ≤ s := hν.le.trans hνs
  have hpg : inner ℝ p G = 0 := by rwa [real_inner_comm]
  have hdecomp : ν * ‖F‖ ^ 2 = ν * ‖G‖ ^ 2 + ν := by
    rw [hF, norm_add_sq_real, hp, hpg]
    ring
  let a := ν * ‖F‖ ^ 2
  let b := ν * ‖R‖ ^ 2
  let c := ν * ‖F - R‖ ^ 2
  let t := ν * ‖F + R‖ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hct : c * t = (s * d / 2) * (4 * s + s * d / 2) := by
    have hpar : c + t = 2 * (a + b) := by
      dsimp [a, b, c, t]
      rw [norm_sub_sq_real, norm_add_sq_real]
      ring
    have ht : t = 4 * s + s * d / 2 := by
      dsimp [a, b, c] at hpar
      nlinarith
    rw [ht]
    dsimp [c]
    rw [hD]
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have hcross : a - b = ν * inner ℝ (F - R) (F + R) := by
    dsimp [a, b]
    simp only [inner_sub_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm R F]
    ring
  have hinner := abs_real_inner_le_norm (F - R) (F + R)
  have hinnerSq : |inner ℝ (F - R) (F + R)| ^ 2 ≤
      (‖F - R‖ * ‖F + R‖) ^ 2 :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hinner
  have hdiffSq : |a - b| ^ 2 ≤ c * t := by
    calc
      |a - b| ^ 2 = ν ^ 2 * |inner ℝ (F - R) (F + R)| ^ 2 := by
        rw [hcross, abs_mul, abs_of_pos hν]
        ring
      _ ≤ ν ^ 2 * (‖F - R‖ * ‖F + R‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hinnerSq (sq_nonneg ν)
      _ = c * t := by dsimp [c, t]; ring
  have hdiffSqrt : |a - b| ≤ Real.sqrt (c * t) :=
    (Real.le_sqrt (abs_nonneg _) (mul_nonneg hc ht0)).mpr hdiffSq
  have hy : 0 ≤ (3 / 2 : ℝ) * s * Real.sqrt d := by positivity
  have hdd : 0 ≤ d * (1 - d) := mul_nonneg hd (sub_nonneg.mpr hd1)
  have hsqrtCT : Real.sqrt (c * t) ≤ (3 / 2 : ℝ) * s * Real.sqrt d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hy, ?_⟩
    rw [hct]
    have hsd : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd
    nlinarith [mul_nonneg (sq_nonneg s) hdd]
  have hdiff : |a - b| ≤ (3 / 2 : ℝ) * s * Real.sqrt d :=
    hdiffSqrt.trans hsqrtCT
  have hgrad : ν * ‖G‖ ^ 2 - (s - ν) = s * d / 4 + (a - b) / 2 := by
    dsimp [a, b] at hA ⊢
    nlinarith
  have hdSqrt : d ≤ Real.sqrt d := by
    apply (sq_le_sq₀ hd (Real.sqrt_nonneg d)).mp
    nlinarith [Real.sq_sqrt hd]
  have hterm : |s * d / 4| = s * d / 4 := abs_of_nonneg (by positivity)
  have hquot : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div]; norm_num
  calc
    |ν * ‖G‖ ^ 2 - (s - ν)| = |s * d / 4 + (a - b) / 2| := by rw [hgrad]
    _ ≤ |s * d / 4| + |(a - b) / 2| := abs_add_le _ _
    _ = s * d / 4 + |a - b| / 2 := by rw [hterm, hquot]
    _ ≤ s * d / 4 + ((3 / 2 : ℝ) * s * Real.sqrt d) / 2 := by linarith
    _ ≤ s * Real.sqrt d := by
      have hmul := mul_le_mul_of_nonneg_left hdSqrt hs
      nlinarith

/-- One-dimensional path estimate used by the zero-boundary Poincare proof. -/
lemma nat_left_dirichlet_sq_le (N i : ℕ) (hi : i ≤ N) (f : ℕ → ℝ)
    (hf : f 0 = 0) :
    f i ^ 2 ≤ (N : ℝ) * ∑ k ∈ Finset.range N, (f (k + 1) - f k) ^ 2 := by
  have hsum : f i = ∑ k ∈ Finset.range i, (f (k + 1) - f k) := by
    rw [Finset.sum_range_sub, hf, sub_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range i)
    (fun _ => (1 : ℝ)) (fun k => f (k + 1) - f k)
  have hcs' : f i ^ 2 ≤ (i : ℝ) * ∑ k ∈ Finset.range i, (f (k + 1) - f k) ^ 2 := by
    rw [hsum]
    simpa using hcs
  have hsub : Finset.range i ⊆ Finset.range N := Finset.range_mono hi
  have hsquares : (∑ k ∈ Finset.range i, (f (k + 1) - f k) ^ 2) ≤
      ∑ k ∈ Finset.range N, (f (k + 1) - f k) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  calc
    f i ^ 2 ≤ (i : ℝ) * ∑ k ∈ Finset.range i, (f (k + 1) - f k) ^ 2 := hcs'
    _ ≤ (N : ℝ) * ∑ k ∈ Finset.range i, (f (k + 1) - f k) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      exact_mod_cast hi
    _ ≤ (N : ℝ) * ∑ k ∈ Finset.range N, (f (k + 1) - f k) ^ 2 :=
      mul_le_mul_of_nonneg_left hsquares (Nat.cast_nonneg N)

namespace Grid

variable (U : CellGrid.Rect)

/-- Unnormalized squared vertex norm, before division by `|U|`. -/
def vertexSq (f : Rect.Vertex U → ℝ) : ℝ :=
  ∑ x, Rect.vertexWeight U x * f x * f x

lemma extendVertices_apply_inside (f : Rect.Vertex U → ℝ)
    (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
    Rect.extendVertices U f i.val j.val = f (i, j) := by
  simp [Rect.extendVertices, i.isLt, j.isLt]

lemma extendVertices_castSucc_inside (f : Rect.Vertex U → ℝ)
    (i : Fin U.m) (j : Fin (U.n + 1)) :
    Rect.extendVertices U f i.val j.val = f (i.castSucc, j) := by
  simp [Rect.extendVertices, Nat.lt_succ_of_lt i.isLt, j.isLt]
  congr 2

lemma extendVertices_succ_inside (f : Rect.Vertex U → ℝ)
    (i : Fin U.m) (j : Fin (U.n + 1)) :
    Rect.extendVertices U f i.val.succ j.val = f (i.succ, j) := by
  simp [Rect.extendVertices, Nat.succ_lt_succ i.isLt, j.isLt]
  congr 2

/-- Pointwise left-path bound for an actual zero-boundary grid potential. -/
lemma dirichlet_apply_sq_le_horizontal (u : Rect.dirichlet U)
    (i : Fin (U.m + 1)) (j : Fin (U.n + 1)) :
    u.1 (i, j) ^ 2 ≤ (U.m : ℝ) *
      ∑ k : Fin U.m, (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2 := by
  have h := nat_left_dirichlet_sq_le U.m i.val (Nat.le_of_lt_succ i.isLt)
    (fun k => Rect.extendVertices U u.1 k j.val)
    (Rect.extendVertices_dirichlet U u (Or.inl rfl))
  rw [← Fin.sum_univ_eq_sum_range
    (fun k => (Rect.extendVertices U u.1 (k + 1) j.val -
      Rect.extendVertices U u.1 k j.val) ^ 2) U.m] at h
  rw [extendVertices_apply_inside] at h
  simpa only [Rect.gradient_h, extendVertices_castSucc_inside,
    extendVertices_succ_inside, Nat.cast_ofNat] using h

/-- Exact unnormalized rectangular Dirichlet Poincare inequality.  Only the
horizontal paths are used; the vertical energy is consequently not needed. -/
lemma vertexSq_dirichlet_le_horizontal (u : Rect.dirichlet U) :
    vertexSq U u.1 ≤ (U.m : ℝ) ^ 2 * Rect.horizontalEnergy U (Rect.gradient U u.1) := by
  classical
  have hrow (j : Fin (U.n + 1)) :
      (∑ i : Fin (U.m + 1), Rect.coordWeight U.m i * u.1 (i, j) ^ 2) ≤
        (U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2 := by
    calc
      (∑ i : Fin (U.m + 1), Rect.coordWeight U.m i * u.1 (i, j) ^ 2) ≤
          ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i *
            ((U.m : ℝ) * ∑ k : Fin U.m,
              (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (dirichlet_apply_sq_le_horizontal U u i j)
          (Rect.coordWeight_pos i).le
      _ = ((U.m : ℝ) * ∑ k : Fin U.m,
          (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2) *
          ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i := by
        rw [← Finset.sum_mul]
        ring
      _ = (U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2 := by
        rw [Rect.coordWeight_sum U.hm]
        ring
  rw [vertexSq, Rect.horizontalEnergy, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin (U.n + 1), ∑ i : Fin (U.m + 1),
        Rect.vertexWeight U (i, j) * u.1 (i, j) * u.1 (i, j)) =
        ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j *
          ∑ i : Fin (U.m + 1), Rect.coordWeight U.m i * u.1 (i, j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Rect.vertexWeight]
      ring
    _ ≤ ∑ j : Fin (U.n + 1), Rect.coordWeight U.n j *
        ((U.m : ℝ) ^ 2 * ∑ k : Fin U.m,
          (Rect.gradient U u.1 (Sum.inl (k, j))) ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (hrow j) (Rect.coordWeight_pos j).le
    _ = (U.m : ℝ) ^ 2 * ∑ j : Fin (U.n + 1), ∑ k : Fin U.m,
        Rect.coordWeight U.n j * Rect.gradient U u.1 (Sum.inl (k, j)) *
          Rect.gradient U u.1 (Sum.inl (k, j)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = (U.m : ℝ) ^ 2 * ∑ i : Fin U.m, ∑ j : Fin (U.n + 1),
        Rect.coordWeight U.n j * Rect.gradient U u.1 (Sum.inl (i, j)) *
          Rect.gradient U u.1 (Sum.inl (i, j)) := by
      rw [Finset.sum_comm]

/-- Ordinary zero-boundary Poincare inequality in the literal normalized grid
norm.  The area factor cancels, with constant `U.m²` and no hidden `C`. -/
theorem dirichlet_poincare_horizontal (u : Rect.dirichlet U) :
    Rect.vertexInner U u.1 u.1 ≤ (U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2 := by
  have h := vertexSq_dirichlet_le_horizontal U u
  have harea : 0 ≤ (Rect.area U)⁻¹ := inv_nonneg.mpr (Rect.area_pos U).le
  have hmul := mul_le_mul_of_nonneg_left h harea
  have hvert := Rect.verticalEnergy_nonneg U (Rect.gradient U u.1)
  have hm0 : 0 ≤ (U.m : ℝ) ^ 2 := sq_nonneg _
  calc
    Rect.vertexInner U u.1 u.1 = (Rect.area U)⁻¹ * vertexSq U u.1 := by
      simp only [vertexSq, Rect.vertexInner]
    _ ≤ (Rect.area U)⁻¹ * ((U.m : ℝ) ^ 2 *
        Rect.horizontalEnergy U (Rect.gradient U u.1)) := hmul
    _ ≤ (Rect.area U)⁻¹ * ((U.m : ℝ) ^ 2 *
        (Rect.horizontalEnergy U (Rect.gradient U u.1) +
          Rect.verticalEnergy U (Rect.gradient U u.1))) := by
      apply mul_le_mul_of_nonneg_left _ harea
      have : (U.m : ℝ) ^ 2 * Rect.horizontalEnergy U (Rect.gradient U u.1) ≤
          (U.m : ℝ) ^ 2 * (Rect.horizontalEnergy U (Rect.gradient U u.1) +
            Rect.verticalEnergy U (Rect.gradient U u.1)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hvert) hm0
      exact this
    _ = (U.m : ℝ) ^ 2 * ‖Rect.gradient U u.1‖ ^ 2 := by
      rw [Rect.norm_sq_eq_unnormalizedEnergy, Rect.unnormalizedEnergy_eq]
      ring

/-- The minimizing pair on the literal rectangular cell. -/
def celmassX (U : CellGrid.Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : PairSpace (Rect.EdgeField U) :=
  primalMinimizer ν hν (Rect.streamOperator U g) (datumConstant U)
    (Rect.potZero U) (Rect.solZero U) Q

/-- Its potential component `F`. -/
def celmassF (U : CellGrid.Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : Rect.EdgeField U := WithLp.fst (celmassX U g ν hν Q)

/-- Its minimizing residual `R = ν⁻¹(J-KF)`. -/
def celmassR (U : CellGrid.Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : Rect.EdgeField U :=
  residual ν (Rect.streamOperator U g) (celmassX U g ν hν Q)

/-- The zero-boundary corrector gradient `G = F-p`. -/
def celmassG (U : CellGrid.Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) : Rect.EdgeField U :=
  celmassF U g ν hν Q - datumConstant U (WithLp.fst Q)

lemma celmassF_eq (U : CellGrid.Rect) (g : Rect.Face U → ℝ) (ν : ℝ) (hν : 0 < ν)
    (Q : Datum2) :
    celmassF U g ν hν Q = datumConstant U (WithLp.fst Q) + celmassG U g ν hν Q := by
  dsimp [celmassG]
  abel

lemma celmassG_mem_potZero (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    celmassG U g ν hν Q ∈ Rect.potZero U := by
  have hd := constant_sub_primalMinimizer_mem ν hν (Rect.streamOperator U g)
    (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q
  have hfirst := hd.1
  change datumConstant U (WithLp.fst Q) - celmassF U g ν hν Q ∈ Rect.potZero U at hfirst
  have hneg := (Rect.potZero U).neg_mem hfirst
  simpa only [celmassG, neg_sub] using hneg

lemma celmassG_mean (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    datumMean U (celmassG U g ν hν Q) = 0 :=
  datum_mean_potZero U _ (celmassG_mem_potZero U g ν hν Q)

/-- The exact orthogonality `⟪∇u,p⟫ = 0` used in `celener`. -/
lemma celmassG_orthogonal (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    inner ℝ (celmassG U g ν hν Q) (datumConstant U (WithLp.fst Q)) = 0 := by
  rw [real_inner_comm, datum_constant_inner, celmassG_mean, inner_zero_right]

lemma datumConstant_norm_sq (U : CellGrid.Rect) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖datumConstant U p‖ ^ 2 = ‖p‖ ^ 2 := by
  change ‖Rect.constantField U p.ofLp‖ ^ 2 = ‖p‖ ^ 2
  rw [Rect.constantField_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

/-- `streamEnergy` is `ν(‖F‖²+‖R‖²)` with no additional factor two. -/
lemma streamEnergy_eq_residual_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (X : PairSpace E) :
    streamEnergy ν K X = ν * (‖WithLp.fst X‖ ^ 2 + ‖residual ν K X‖ ^ 2) := by
  have hnorm : ν * ‖residual ν K X‖ ^ 2 =
      ν⁻¹ * ‖WithLp.snd X - K (WithLp.fst X)‖ ^ 2 := by
    simp only [residual, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
    field_simp
    simp [sq_abs]
  unfold streamEnergy
  rw [← hnorm]
  ring

/-- The coarse quadratic form is exactly the displayed sum of cell energies. -/
theorem celmass_coarseEnergy (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    inner ℝ Q (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) Q) =
    ν * (‖celmassF U g ν hν Q‖ ^ 2 + ‖celmassR U g ν hν Q‖ ^ 2) := by
  rw [coarseOperator_energy, streamEnergy_eq_residual_sum ν hν]
  rfl

/-- The literal grid specialization of `celj_peak_value`.  In particular, at
an isotropically normalized datum this is the source's
`ν ‖F-R‖² = (cell quadratic form) - 2s`. -/
theorem celmass_residual_sub_energy (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    ν * ‖celmassF U g ν hν Q - celmassR U g ν hν Q‖ ^ 2 =
      inner ℝ Q (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) Q) -
      2 * inner ℝ (WithLp.fst Q) (WithLp.snd Q) := by
  have h := celj_peak_value ν hν (Rect.streamOperator U g) (stream_skewAdjoint U g)
    (datumConstant U) (datumMean U) (Rect.pot U) (Rect.potZero U)
    (Rect.potZero_le_pot U) (datum_constant_inner U) (datum_mean_constant U)
    (datum_constant_pot U) (datum_constant_sol U) Q
  change (ν / 2) * ‖celmassR U g ν hν Q - celmassF U g ν hν Q‖ ^ 2 =
    (inner ℝ Q (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
      (Rect.potZero U) (Rect.solZero U) Q)) / 2 -
      inner ℝ (WithLp.fst Q) (WithLp.snd Q) at h
  calc
    ν * ‖celmassF U g ν hν Q - celmassR U g ν hν Q‖ ^ 2 =
        2 * ((ν / 2) * ‖celmassR U g ν hν Q - celmassF U g ν hν Q‖ ^ 2) := by
      rw [norm_sub_rev]
      ring
    _ = _ := by rw [h]; ring

/-- Concrete `celener` at datum `(p,s*p)`.  The sole cell-response hypothesis
is the quadratic evaluation supplied, after offset averaging, by `celiso`.
The difference-energy identity is proved here from the grid `celj`; it is not
assumed separately. -/
theorem celmass_abs_gradientEnergy_of_cellQuadratic
    (U : CellGrid.Rect) (g : Rect.Face U → ℝ) {ν s d : ℝ}
    (hν : 0 < ν) (hνs : ν ≤ s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : ‖p‖ ^ 2 = 1)
    (hQuad : inner ℝ (pair p (s • p))
      (coarseOperator ν hν (Rect.streamOperator U g) (datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair p (s • p))) = 2 * s + s * d / 2) :
    |ν * ‖celmassG U g ν hν (pair p (s • p))‖ ^ 2 - (s - ν)| ≤
      s * Real.sqrt d := by
  let Q : Datum2 := pair p (s • p)
  have hA : ν * (‖celmassF U g ν hν Q‖ ^ 2 + ‖celmassR U g ν hν Q‖ ^ 2) =
      2 * s + s * d / 2 := by
    rw [← celmass_coarseEnergy U g ν hν Q]
    exact hQuad
  have hpq : inner ℝ p (s • p) = s := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hp]
    ring
  have hD := celmass_residual_sub_energy U g ν hν Q
  have hD' : ν * ‖celmassF U g ν hν Q - celmassR U g ν hν Q‖ ^ 2 =
      s * d / 2 := by
    change ν * ‖celmassF U g ν hν (pair p (s • p)) -
      celmassR U g ν hν (pair p (s • p))‖ ^ 2 = s * d / 2
    rw [show Q = pair p (s • p) from rfl] at hD
    simp only [withLp_fst_pair, withLp_snd_pair, hQuad, hpq] at hD
    nlinarith
  apply abs_gradientEnergy_sub_celiso_le hν hνs hd hd1
    (datumConstant U p) (celmassF U g ν hν Q) (celmassR U g ν hν Q)
    (celmassG U g ν hν Q)
  · simpa [Q] using celmassF_eq U g ν hν Q
  · exact (datumConstant_norm_sq U p).trans hp
  · simpa [Q] using celmassG_orthogonal U g ν hν Q
  · exact hA
  · exact hD'

/-- The minimizing corrector has an actual zero-boundary representative and
satisfies the ordinary grid Poincare estimate. -/
theorem celmass_corrector_poincare (U : CellGrid.Rect) (g : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν) (Q : Datum2) :
    ∃ u : Rect.dirichlet U,
      Rect.dirichletGradient U u = celmassG U g ν hν Q ∧
      Rect.vertexInner U u.1 u.1 ≤ (U.m : ℝ) ^ 2 * ‖celmassG U g ν hν Q‖ ^ 2 := by
  obtain ⟨u, hu⟩ := celmassG_mem_potZero U g ν hν Q
  change Rect.gradient U u.1 = celmassG U g ν hν Q at hu
  have hp := dirichlet_poincare_horizontal U u
  rw [hu] at hp
  exact ⟨u, hu, hp⟩

end Grid

end

end SquareIce.FiniteCell.Response

namespace SquareIce.Analysis.DissipativeSkewPair

open ComplexConjugate InnerProductSpace RCLike
open scoped ComplexConjugate InnerProduct

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (P : DissipativeSkewPair E)

/-- Exact addition formula for the inverse-`H` quadratic form. -/
theorem hMinusEnergy_add {lambda : ℝ} (hlambda : 0 < lambda) (q r : E) :
    P.hMinusEnergy hlambda (q + r) = P.hMinusEnergy hlambda q +
      2 * re ⟪q, (P.hEquiv hlambda).symm r⟫_ℂ + P.hMinusEnergy hlambda r := by
  rw [hMinusEnergy, hMinusEnergy, hMinusEnergy]
  simp only [map_add, inner_add_left, inner_add_right]
  have hcross : re ⟪r, (P.hEquiv hlambda).symm q⟫_ℂ =
      re ⟪q, (P.hEquiv hlambda).symm r⟫_ℂ :=
    (P.re_inner_hInverse_symm hlambda r q).trans (inner_re_symm _ _)
  rw [hcross]
  ring

/-- Exact subtraction formula for the inverse-`H` quadratic form. -/
theorem hMinusEnergy_sub {lambda : ℝ} (hlambda : 0 < lambda) (q r : E) :
    P.hMinusEnergy hlambda (q - r) = P.hMinusEnergy hlambda q -
      2 * re ⟪q, (P.hEquiv hlambda).symm r⟫_ℂ + P.hMinusEnergy hlambda r := by
  rw [hMinusEnergy, hMinusEnergy, hMinusEnergy]
  simp only [map_sub, inner_sub_left, inner_sub_right]
  have hcross : re ⟪r, (P.hEquiv hlambda).symm q⟫_ℂ =
      re ⟪q, (P.hEquiv hlambda).symm r⟫_ℂ :=
    (P.re_inner_hInverse_symm hlambda r q).trans (inner_re_symm _ _)
  rw [hcross]
  ring

/-- Parallelogram bound for the inverse-`H` dual energy. -/
theorem hMinusEnergy_add_le_two {lambda : ℝ} (hlambda : 0 < lambda) (q r : E) :
    P.hMinusEnergy hlambda (q + r) ≤
      2 * P.hMinusEnergy hlambda q + 2 * P.hMinusEnergy hlambda r := by
  have hn := P.hMinusEnergy_nonneg hlambda (q - r)
  rw [P.hMinusEnergy_sub hlambda q r] at hn
  rw [P.hMinusEnergy_add hlambda q r]
  linarith

/-- Real homogeneity of the inverse-`H` dual energy. -/
theorem hMinusEnergy_real_smul {lambda : ℝ} (hlambda : 0 < lambda) (nu : ℝ) (q : E) :
    P.hMinusEnergy hlambda ((nu : ℂ) • q) = nu ^ 2 * P.hMinusEnergy hlambda q := by
  simp only [hMinusEnergy, map_smul, inner_smul_left, inner_smul_right]
  simp [pow_two]
  ring

/-- Dual residual estimate with the flux-gluing term kept separate.  Here `q`
is the mass/local trial remainder, `nu • z` is the symmetric-coefficient
multiple of the glued divergence-free residual, and `w` collects omitted
streams or cell tails.  No statistical hypothesis links `q`, `z`, and `w`. -/
theorem hMinusEnergy_fluxGluing_le
    {lambda : ℝ} (hlambda : 0 < lambda) (nu : ℝ) (r q z w : E)
    (hr : r = q + ((nu : ℂ) • z + w)) :
    P.hMinusEnergy hlambda r ≤ 2 * P.hMinusEnergy hlambda q +
      4 * nu ^ 2 * P.hMinusEnergy hlambda z + 4 * P.hMinusEnergy hlambda w := by
  rw [hr]
  calc
    P.hMinusEnergy hlambda (q + ((nu : ℂ) • z + w)) ≤
        2 * P.hMinusEnergy hlambda q +
          2 * P.hMinusEnergy hlambda ((nu : ℂ) • z + w) :=
      P.hMinusEnergy_add_le_two hlambda q ((nu : ℂ) • z + w)
    _ ≤ 2 * P.hMinusEnergy hlambda q +
        2 * (2 * P.hMinusEnergy hlambda ((nu : ℂ) • z) +
          2 * P.hMinusEnergy hlambda w) := by
      have h := P.hMinusEnergy_add_le_two hlambda ((nu : ℂ) • z) w
      linarith
    _ = 2 * P.hMinusEnergy hlambda q + 4 * nu ^ 2 * P.hMinusEnergy hlambda z +
        4 * P.hMinusEnergy hlambda w := by
      rw [P.hMinusEnergy_real_smul hlambda nu z]
      ring

/-- A practical dual-residual gate: it suffices to bound the variational
linear-minus-primal-energy functional on every test field. -/
theorem hMinusEnergy_le_of_dualObjective
    {lambda : ℝ} (hlambda : 0 < lambda) (q : E) (c : ℝ)
    (hq : ∀ d : E, P.hDualObjective lambda q d ≤ c) :
    P.hMinusEnergy hlambda q ≤ c := by
  have h := hq ((P.hEquiv hlambda).symm q)
  rwa [P.hDualObjective_inverse hlambda q] at h

end

end SquareIce.Analysis.DissipativeSkewPair
