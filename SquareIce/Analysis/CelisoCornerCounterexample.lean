import SquareIce.Analysis.CellSignSymmetry

/-!
# A literal two-by-two cell separating transpose/sign symmetry from isotropy

The corner stream on the weighted `2 × 2` cell has an exactly computable
four-block variational response. Transposition fixes the stream and stream
reversal only changes its sign, yet the potential/potential and flux/flux
blocks have nonzero off-diagonal entries. Thus transpose and sign averaging
alone do not prove `celiso`. This is a counterexample to that proof method,
not to the full square-symmetry argument or to any square-ice measure.

The file separately constructs the oriented one-axis reflection of this cell
and identifies its minimizers. Adding that reflection and its sign averages
cancels the two off-diagonal entries. No assertion is made about a pushforward
of an actual band law: that is the remaining probabilistic identification.
-/

open scoped BigOperators InnerProductSpace Matrix

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- The smallest cell with a non-boundary vertex in each coordinate. -/
abbrev cell22 : Rect where
  m := 2
  n := 2
  hm := by decide
  hn := by decide

/-- Build an edge field from horizontal `(2 × 3)` and vertical `(3 × 2)` values. -/
def mkEdge (h : Fin 2 → Fin 3 → ℝ) (v : Fin 3 → Fin 2 → ℝ) :
    Rect.EdgeField cell22
  | Sum.inl e => h e.1 e.2
  | Sum.inr e => v e.1 e.2

/-- Build a vertex field from its `(3 × 3)` values. -/
def mkVertex (f : Fin 3 → Fin 3 → ℝ) : Rect.Vertex cell22 → ℝ :=
  fun x => f x.1 x.2

@[simp] lemma edgeField_sub_apply (F G : Rect.EdgeField cell22) (e : Rect.Edge cell22) :
    (F - G) e = F e - G e := rfl

@[simp] lemma cell22_m : cell22.m = 2 := rfl
@[simp] lemma cell22_n : cell22.n = 2 := rfl

/-- Unit height on the south-west face and zero on the other three faces. -/
def cornerHeight (x : Rect.Face cell22) : ℝ :=
  if x = (0, 0) then 1 else 0

/-- Transposition fixes the corner stream literally. -/
theorem cornerHeight_transpose (x : Rect.Face cell22) :
    cornerHeight (x.2, x.1) = cornerHeight x := by
  rcases x with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [cornerHeight]

/-- The two face averages which determine the corner Riesz operator. -/
def cornerA (F : Rect.EdgeField cell22) : ℝ := Rect.faceA cell22 F (0, 0)
def cornerB (F : Rect.EdgeField cell22) : ℝ := Rect.faceB cell22 F (0, 0)

/-- Explicit Riesz representative for the single corner face. -/
def cornerStreamMap (F : Rect.EdgeField cell22) : Rect.EdgeField cell22 :=
  mkEdge
    ![![-2 * cornerB F, -cornerB F, 0], ![0, 0, 0]]
    ![![2 * cornerA F, 0], ![cornerA F, 0], ![0, 0]]

/-- The explicit formula is the actual weighted-grid `streamOperator`, not a
matrix replacement. -/
theorem cornerStreamOperator_apply (F : Rect.EdgeField cell22) :
    Rect.streamOperator cell22 cornerHeight F = cornerStreamMap F := by
  apply ext_inner_left ℝ
  intro H
  rw [real_inner_comm, Rect.streamOperator_inner_left]
  rw [Rect.inner_eq_edgeInner]
  simp only [Rect.streamForm, Rect.area, cell22, Nat.cast_ofNat,
    cornerHeight, Rect.faceA, Rect.faceB, Rect.edgeInner, Rect.edgeWeight,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
    cornerStreamMap, cornerA, cornerB, mkEdge,
    Rect.coordWeight]
  norm_num
  simp [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- An arbitrary candidate with the zero-Dirichlet Euler equation is the
unique affine finite-cell minimizer. -/
lemma eq_primalMinimizer_of_euler
    {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D]
    (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (Q : PairSpace D) (X : PairSpace E)
    (hmem : constantMap c Q - X ∈ pairSubspace U S)
    (heuler : ∀ v ∈ pairSubspace U S,
      inner ℝ (residualTransform ν hν K X) (residualTransform ν hν K v) = 0) :
    X = primalMinimizer ν hν K c U S Q := by
  let M := primalMinimizer ν hν K c U S Q
  have hM : constantMap c Q - M ∈ pairSubspace U S :=
    constant_sub_primalMinimizer_mem ν hν K c U S Q
  have hv : M - X ∈ pairSubspace U S := by
    have h := (pairSubspace U S).sub_mem hM hmem
    have h' := (pairSubspace U S).neg_mem h
    convert h' using 1 <;> module
  have hMe := primalMinimizer_euler ν hν K c U S Q (M - X) hv
  change inner ℝ (residualTransform ν hν K M)
    (residualTransform ν hν K (M - X)) = 0 at hMe
  have hXe := heuler (M - X) hv
  have hMe' : inner ℝ M ((cellOperator ν K) (M - X)) = 0 := by
    rw [← inner_cellOperator ν hν K]
    exact hMe
  have hXe' : inner ℝ X ((cellOperator ν K) (M - X)) = 0 := by
    rw [← inner_cellOperator ν hν K]
    exact hXe
  have hz : inner ℝ (residualTransform ν hν K (M - X))
      (residualTransform ν hν K (M - X)) = 0 := by
    rw [inner_cellOperator, inner_sub_left, hMe', hXe', sub_zero]
  have hzero : residualTransform ν hν K (M - X) = 0 := inner_self_eq_zero.mp hz
  have hMX : M - X = 0 := (residualTransform ν hν K).injective (by
    simpa using hzero)
  exact (sub_eq_zero.mp hMX).symm

/-- The vertex supported at the unique interior point of `cell22`. -/
def centralPotential : Rect.dirichlet cell22 where
  val := mkVertex ![![0, 0, 0], ![0, 1, 0], ![0, 0, 0]]
  property := by
    rintro ⟨i, j⟩ hb
    fin_cases i <;> fin_cases j <;>
      simp_all [Rect.onBoundary, mkVertex]

/-- Its gradient as a concrete edge field. -/
def centralGradient : Rect.EdgeField cell22 :=
  Rect.dirichletGradient cell22 centralPotential

lemma centralGradient_mem_potZero : centralGradient ∈ Rect.potZero cell22 :=
  ⟨centralPotential, rfl⟩

lemma dirichlet_eq_central_smul (u : Rect.dirichlet cell22) :
    u = (u.1 (1, 1)) • centralPotential := by
  apply Subtype.ext
  funext x
  change u.1 x = (u.1 (1, 1)) * centralPotential.1 x
  rcases x with ⟨i, j⟩
  have hb := u.2
  fin_cases i <;> fin_cases j <;>
    simp_all [Rect.dirichlet, Rect.onBoundary, centralPotential, mkVertex]

lemma inner_potZero_eq_zero_of_central (Z : Rect.EdgeField cell22)
    (hZ : inner ℝ centralGradient Z = 0)
    (u : Rect.EdgeField cell22) (hu : u ∈ Rect.potZero cell22) :
    inner ℝ u Z = 0 := by
  obtain ⟨w, rfl⟩ := hu
  change inner ℝ (Rect.dirichletGradient cell22 w) Z = 0
  rw [dirichlet_eq_central_smul w, map_smul, real_inner_smul_left]
  change (w.1 (1, 1)) * inner ℝ centralGradient Z = 0
  rw [hZ, mul_zero]

/-- First variation at unit mass from an explicit residual gradient and the
central Dirichlet pairing. -/
lemma corner_euler_of_residual
    (F J R : Rect.EdgeField cell22) (f : Rect.Vertex cell22 → ℝ)
    (hR : J - Rect.streamOperator cell22 cornerHeight F = R)
    (hRf : R = Rect.gradient cell22 f)
    (hZ : inner ℝ centralGradient
      (F + Rect.streamOperator cell22 cornerHeight R) = 0) :
    ∀ v ∈ pairSubspace (Rect.potZero cell22) (Rect.solZero cell22),
      inner ℝ
        (residualTransform 1 one_pos (Rect.streamOperator cell22 cornerHeight) (pair F J))
        (residualTransform 1 one_pos (Rect.streamOperator cell22 cornerHeight) v) = 0 := by
  intro v hv
  change inner ℝ
    (pair (Real.sqrt (1 : ℝ) • F) (Real.sqrt (1 : ℝ)⁻¹ • (J -
      Rect.streamOperator cell22 cornerHeight F)))
    (pair (Real.sqrt (1 : ℝ) • WithLp.fst v)
      (Real.sqrt (1 : ℝ)⁻¹ • (WithLp.snd v -
        Rect.streamOperator cell22 cornerHeight (WithLp.fst v)))) = 0
  simp only [Real.sqrt_one, inv_one, one_smul, inner_pair, hR]
  have hRpot : R ∈ Rect.pot cell22 := by
    rw [hRf]
    exact ⟨f, rfl⟩
  have hrj : inner ℝ R (WithLp.snd v) = 0 := hv.2 R hRpot
  have hskew := Rect.streamOperator_skew cell22 cornerHeight R (WithLp.fst v)
  have huZ := inner_potZero_eq_zero_of_central
    (F + Rect.streamOperator cell22 cornerHeight R) hZ (WithLp.fst v) hv.1
  rw [inner_add_right, real_inner_comm F (WithLp.fst v)] at huZ
  rw [inner_sub_right, hrj, hskew]
  linarith

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- A datum with prescribed potential and zero flux. -/
def potentialDatum (p : Fin 2 → ℝ) : Datum2 := pair (WithLp.toLp 2 p) 0

/-- A datum with zero potential and prescribed flux. -/
def fluxDatum (q : Fin 2 → ℝ) : Datum2 := pair 0 (WithLp.toLp 2 q)

/-- Weighted pairing against the unique interior Dirichlet gradient. -/
lemma central_inner (Z : Rect.EdgeField cell22) :
    inner ℝ centralGradient Z =
      (Z (Sum.inl (0, 1)) - Z (Sum.inl (1, 1)) +
        Z (Sum.inr (1, 0)) - Z (Sum.inr (1, 1))) / 4 := by
  rw [Rect.inner_eq_edgeInner]
  simp only [centralGradient, Rect.dirichletGradient, centralPotential, mkVertex, Rect.gradient_h, Rect.gradient_v,
    LinearMap.coe_comp, Function.comp_apply, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  simp [mkVertex, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail]
  ring

/-- The four potential/flux candidate fields. -/
def p0F : Rect.EdgeField cell22 :=
  mkEdge ![![1, 24/31, 1], ![1, 38/31, 1]]
    ![![0, 0], ![-7/31, 7/31], ![0, 0]]

def p0J : Rect.EdgeField cell22 :=
  mkEdge ![![-10/31, 55/372, 5/186], ![-67/186, 55/372, 2/31]]
    ![![10/31, 5/186], ![7/372, 7/372], ![-67/186, -2/31]]

def p0R : Rect.EdgeField cell22 :=
  mkEdge ![![-17/31, 13/372, 5/186], ![-67/186, 55/372, 2/31]]
    ![![-45/31, 5/186], ![-323/372, 7/372], ![-67/186, -2/31]]

def p0f : Rect.Vertex cell22 → ℝ :=
  mkVertex ![![4/3, -11/93, -17/186], ![73/93, -1/12, -2/31],
    ![79/186, 2/31, 0]]

lemma p0_residual : p0J - Rect.streamOperator cell22 cornerHeight p0F = p0R := by
  rw [cornerStreamOperator_apply]
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [p0F, p0J, p0R, cornerStreamMap, cornerA, cornerB,
        Rect.faceA, Rect.faceB, mkEdge, edgeField_sub_apply]
  all_goals simp [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail]

lemma p0_residual_gradient : p0R = Rect.gradient cell22 p0f := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [p0R, p0f, Rect.gradient_h, Rect.gradient_v, mkEdge, mkVertex]
  all_goals norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail]

lemma p0_central : inner ℝ centralGradient
    (p0F + Rect.streamOperator cell22 cornerHeight p0R) = 0 := by
  rw [central_inner, cornerStreamOperator_apply]
  norm_num [p0F, p0R, cornerStreamMap, cornerA, cornerB, Rect.faceA,
    Rect.faceB, Rect.edgeField_add_apply, mkEdge]

lemma p0J_mem_solZero : p0J ∈ Rect.solZero cell22 := by
  rw [Rect.solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [Rect.inner_eq_edgeInner]
  simp only [p0J, mkEdge, Rect.gradient_h, Rect.gradient_v, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  simp [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
  ring

lemma p0_affine : constantMap (datumConstant cell22) (potentialDatum ![1, 0]) -
      pair p0F p0J ∈ pairSubspace (Rect.potZero cell22) (Rect.solZero cell22) := by
  constructor
  · change Rect.constantField cell22 ![1, 0] - p0F ∈ Rect.potZero cell22
    have heq : Rect.constantField cell22 ![1, 0] - p0F =
        (7/31 : ℝ) • centralGradient := by
      funext e
      rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
        fin_cases i <;> fin_cases j <;>
          norm_num [Rect.constantField, p0F, centralGradient,
            Rect.dirichletGradient, Rect.gradient_h, Rect.gradient_v,
            LinearMap.coe_comp, Function.comp_apply, centralPotential,
            Rect.edgeField_smul_apply, mkEdge, mkVertex, edgeField_sub_apply]
      all_goals norm_num [Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.vecHead, Matrix.vecTail]
    rw [heq]
    exact (Rect.potZero cell22).smul_mem _ centralGradient_mem_potZero
  · change (0 : Rect.EdgeField cell22) - p0J ∈ Rect.solZero cell22
    simpa only [zero_sub] using (Rect.solZero cell22).neg_mem p0J_mem_solZero

/-- The explicit candidate is the actual potential-datum minimizer. -/
theorem p0_minimizer : pair p0F p0J =
    primalMinimizer 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
      (potentialDatum ![1, 0]) := by
  apply eq_primalMinimizer_of_euler 1 one_pos _ _ _ _ _ _ p0_affine
  exact corner_euler_of_residual p0F p0J p0R p0f p0_residual
    p0_residual_gradient p0_central

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

def p1F : Rect.EdgeField cell22 :=
  mkEdge ![![0, -7/31, 0], ![0, 7/31, 0]]
    ![![1, 1], ![24/31, 38/31], ![1, 1]]

def p1J : Rect.EdgeField cell22 :=
  mkEdge ![![-10/31, -7/372, 67/186], ![-5/186, -7/372, 2/31]]
    ![![10/31, 67/186], ![-55/372, -55/372], ![-5/186, -2/31]]

def p1R : Rect.EdgeField cell22 :=
  mkEdge ![![45/31, 323/372, 67/186], ![-5/186, -7/372, 2/31]]
    ![![17/31, 67/186], ![-13/372, -55/372], ![-5/186, -2/31]]

def p1f : Rect.Vertex cell22 → ℝ :=
  mkVertex ![![-4/3, -73/93, -79/186], ![11/93, 1/12, -2/31],
    ![17/186, 2/31, 0]]

lemma p1_residual : p1J - Rect.streamOperator cell22 cornerHeight p1F = p1R := by
  rw [cornerStreamOperator_apply]
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [p1F, p1J, p1R, cornerStreamMap, cornerA, cornerB,
        Rect.faceA, Rect.faceB, mkEdge, edgeField_sub_apply]

lemma p1_residual_gradient : p1R = Rect.gradient cell22 p1f := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [p1R, p1f, Rect.gradient_h, Rect.gradient_v, mkEdge, mkVertex]
  all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma p1_central : inner ℝ centralGradient
    (p1F + Rect.streamOperator cell22 cornerHeight p1R) = 0 := by
  rw [central_inner, cornerStreamOperator_apply]
  norm_num [p1F, p1R, cornerStreamMap, cornerA, cornerB, Rect.faceA,
    Rect.faceB, Rect.edgeField_add_apply, mkEdge]

lemma p1J_mem_solZero : p1J ∈ Rect.solZero cell22 := by
  rw [Rect.solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [Rect.inner_eq_edgeInner]
  simp only [p1J, mkEdge, Rect.gradient_h, Rect.gradient_v, Rect.edgeInner,
    Rect.area, cell22, Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

lemma p1_affine : constantMap (datumConstant cell22) (potentialDatum ![0, 1]) -
      pair p1F p1J ∈ pairSubspace (Rect.potZero cell22) (Rect.solZero cell22) := by
  constructor
  · change Rect.constantField cell22 ![0, 1] - p1F ∈ Rect.potZero cell22
    have heq : Rect.constantField cell22 ![0, 1] - p1F =
        (7/31 : ℝ) • centralGradient := by
      funext e
      rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
        fin_cases i <;> fin_cases j <;>
          norm_num [Rect.constantField, p1F, centralGradient,
            Rect.dirichletGradient, Rect.gradient_h, Rect.gradient_v,
            LinearMap.coe_comp, Function.comp_apply, centralPotential,
            Rect.edgeField_smul_apply, mkEdge, mkVertex, edgeField_sub_apply]
      all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    rw [heq]
    exact (Rect.potZero cell22).smul_mem _ centralGradient_mem_potZero
  · change (0 : Rect.EdgeField cell22) - p1J ∈ Rect.solZero cell22
    simpa only [zero_sub] using (Rect.solZero cell22).neg_mem p1J_mem_solZero

 theorem p1_minimizer : pair p1F p1J =
    primalMinimizer 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
      (potentialDatum ![0, 1]) := by
  apply eq_primalMinimizer_of_euler 1 one_pos _ _ _ _ _ _ p1_affine
  exact corner_euler_of_residual p1F p1J p1R p1f p1_residual
    p1_residual_gradient p1_central

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

def q0F : Rect.EdgeField cell22 :=
  mkEdge ![![0, -6/31, 0], ![0, 6/31, 0]]
    ![![0, 0], ![-6/31, 6/31], ![0, 0]]

def q0J : Rect.EdgeField cell22 :=
  mkEdge ![![67/62, 61/62, 59/62], ![65/62, 61/62, 61/62]]
    ![![-5/62, -3/62], ![1/62, 1/62], ![3/62, 1/62]]

def q0R : Rect.EdgeField cell22 :=
  mkEdge ![![55/62, 55/62, 59/62], ![65/62, 61/62, 61/62]]
    ![![7/62, -3/62], ![7/62, 1/62], ![3/62, 1/62]]

def q0f : Rect.Vertex cell22 → ℝ :=
  mkVertex ![![-2, -117/62, -60/31], ![-69/62, -1, -61/62],
    ![-2/31, -1/62, 0]]

lemma q0_residual : q0J - Rect.streamOperator cell22 cornerHeight q0F = q0R := by
  rw [cornerStreamOperator_apply]
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [q0F, q0J, q0R, cornerStreamMap, cornerA, cornerB,
        Rect.faceA, Rect.faceB, mkEdge, edgeField_sub_apply]

lemma q0_residual_gradient : q0R = Rect.gradient cell22 q0f := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [q0R, q0f, Rect.gradient_h, Rect.gradient_v, mkEdge, mkVertex]
  all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma q0_central : inner ℝ centralGradient
    (q0F + Rect.streamOperator cell22 cornerHeight q0R) = 0 := by
  rw [central_inner, cornerStreamOperator_apply]
  norm_num [q0F, q0R, cornerStreamMap, cornerA, cornerB, Rect.faceA,
    Rect.faceB, Rect.edgeField_add_apply, mkEdge]

lemma q0_fluxCorrection_mem : Rect.constantField cell22 ![1, 0] - q0J ∈
    Rect.solZero cell22 := by
  rw [Rect.solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [Rect.inner_eq_edgeInner]
  simp only [Rect.constantField, q0J, mkEdge, edgeField_sub_apply,
    Rect.gradient_h, Rect.gradient_v, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

lemma q0_affine : constantMap (datumConstant cell22) (fluxDatum ![1, 0]) -
      pair q0F q0J ∈ pairSubspace (Rect.potZero cell22) (Rect.solZero cell22) := by
  constructor
  · change (datumConstant cell22) (0 : EuclideanSpace ℝ (Fin 2)) - q0F ∈
      Rect.potZero cell22
    rw [map_zero]
    have heq : (0 : Rect.EdgeField cell22) - q0F =
        (6/31 : ℝ) • centralGradient := by
      funext e
      rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
        fin_cases i <;> fin_cases j <;>
          norm_num [q0F, centralGradient, Rect.dirichletGradient,
            Rect.gradient_h, Rect.gradient_v, LinearMap.coe_comp,
            Function.comp_apply, centralPotential, Rect.edgeField_smul_apply,
            mkEdge, mkVertex, edgeField_sub_apply, Rect.edgeField_zero_apply]
      all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    rw [heq]
    exact (Rect.potZero cell22).smul_mem _ centralGradient_mem_potZero
  · exact q0_fluxCorrection_mem

theorem q0_minimizer : pair q0F q0J =
    primalMinimizer 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
      (fluxDatum ![1, 0]) := by
  apply eq_primalMinimizer_of_euler 1 one_pos _ _ _ _ _ _ q0_affine
  exact corner_euler_of_residual q0F q0J q0R q0f q0_residual
    q0_residual_gradient q0_central

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

def q1F : Rect.EdgeField cell22 :=
  mkEdge ![![0, 6/31, 0], ![0, -6/31, 0]]
    ![![0, 0], ![6/31, -6/31], ![0, 0]]

def q1J : Rect.EdgeField cell22 :=
  mkEdge ![![-5/62, 1/62, 3/62], ![-3/62, 1/62, 1/62]]
    ![![67/62, 65/62], ![61/62, 61/62], ![59/62, 61/62]]

def q1R : Rect.EdgeField cell22 :=
  mkEdge ![![7/62, 7/62, 3/62], ![-3/62, 1/62, 1/62]]
    ![![55/62, 65/62], ![55/62, 61/62], ![59/62, 61/62]]

def q1f : Rect.Vertex cell22 → ℝ :=
  mkVertex ![![-2, -69/62, -2/31], ![-117/62, -1, -1/62],
    ![-60/31, -61/62, 0]]

lemma q1_residual : q1J - Rect.streamOperator cell22 cornerHeight q1F = q1R := by
  rw [cornerStreamOperator_apply]
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [q1F, q1J, q1R, cornerStreamMap, cornerA, cornerB,
        Rect.faceA, Rect.faceB, mkEdge, edgeField_sub_apply]

lemma q1_residual_gradient : q1R = Rect.gradient cell22 q1f := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [q1R, q1f, Rect.gradient_h, Rect.gradient_v, mkEdge, mkVertex]
  all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma q1_central : inner ℝ centralGradient
    (q1F + Rect.streamOperator cell22 cornerHeight q1R) = 0 := by
  rw [central_inner, cornerStreamOperator_apply]
  norm_num [q1F, q1R, cornerStreamMap, cornerA, cornerB, Rect.faceA,
    Rect.faceB, Rect.edgeField_add_apply, mkEdge]

lemma q1_fluxCorrection_mem : Rect.constantField cell22 ![0, 1] - q1J ∈
    Rect.solZero cell22 := by
  rw [Rect.solZero, Submodule.mem_orthogonal']
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [Rect.inner_eq_edgeInner]
  simp only [Rect.constantField, q1J, mkEdge, edgeField_sub_apply,
    Rect.gradient_h, Rect.gradient_v, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

lemma q1_affine : constantMap (datumConstant cell22) (fluxDatum ![0, 1]) -
      pair q1F q1J ∈ pairSubspace (Rect.potZero cell22) (Rect.solZero cell22) := by
  constructor
  · change (datumConstant cell22) (0 : EuclideanSpace ℝ (Fin 2)) - q1F ∈
      Rect.potZero cell22
    rw [map_zero]
    have heq : (0 : Rect.EdgeField cell22) - q1F =
        (-6/31 : ℝ) • centralGradient := by
      funext e
      rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
        fin_cases i <;> fin_cases j <;>
          norm_num [q1F, centralGradient, Rect.dirichletGradient,
            Rect.gradient_h, Rect.gradient_v, LinearMap.coe_comp,
            Function.comp_apply, centralPotential, Rect.edgeField_smul_apply,
            mkEdge, mkVertex, edgeField_sub_apply, Rect.edgeField_zero_apply]
      all_goals norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    rw [heq]
    exact (Rect.potZero cell22).smul_mem _ centralGradient_mem_potZero
  · exact q1_fluxCorrection_mem

theorem q1_minimizer : pair q1F q1J =
    primalMinimizer 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
      (fluxDatum ![0, 1]) := by
  apply eq_primalMinimizer_of_euler 1 one_pos _ _ _ _ _ _ q1_affine
  exact corner_euler_of_residual q1F q1J q1R q1f q1_residual
    q1_residual_gradient q1_central

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Bilinear response evaluated on two certified affine minimizers. -/
lemma corner_coarse_eq_candidate_pairing (P Q : Datum2)
    (FX JX RX FY JY RY : Rect.EdgeField cell22)
    (hX : pair FX JX = primalMinimizer 1 one_pos
      (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
      (Rect.potZero cell22) (Rect.solZero cell22) P)
    (hY : pair FY JY = primalMinimizer 1 one_pos
      (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
      (Rect.potZero cell22) (Rect.solZero cell22) Q)
    (hRX : JX - Rect.streamOperator cell22 cornerHeight FX = RX)
    (hRY : JY - Rect.streamOperator cell22 cornerHeight FY = RY) :
    inner ℝ P (coarseOperator 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q) =
      inner ℝ FX FY + inner ℝ RX RY := by
  rw [coarseOperator_inner, ← inner_cellOperator, ← hX, ← hY]
  change inner ℝ
    (pair (Real.sqrt (1 : ℝ) • FX)
      (Real.sqrt (1 : ℝ)⁻¹ • (JX - Rect.streamOperator cell22 cornerHeight FX)))
    (pair (Real.sqrt (1 : ℝ) • FY)
      (Real.sqrt (1 : ℝ)⁻¹ • (JY - Rect.streamOperator cell22 cornerHeight FY))) = _
  simp only [Real.sqrt_one, inv_one, one_smul, hRX, hRY, inner_pair]
  all_goals positivity

/-- The `00` potential entry, checked directly against the weighted grid. -/
theorem corner_pp00 : inner ℝ (potentialDatum ![1, 0])
    (coarseOperator 1 one_pos (Rect.streamOperator cell22 cornerHeight)
      (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
      (potentialDatum ![1, 0])) = 2351/1488 := by
  rw [corner_coarse_eq_candidate_pairing _ _ p0F p0J p0R p0F p0J p0R
    p0_minimizer p0_minimizer p0_residual p0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p0F, p0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end

end SquareIce.FiniteCell.CelisoCorner


namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- One entry of the literal corner coarse operator. -/
def cornerEntry (P Q : Datum2) : ℝ := inner ℝ P
  (coarseOperator 1 one_pos (Rect.streamOperator cell22 cornerHeight)
    (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q)

lemma cornerEntry_candidate (P Q : Datum2)
    (FX JX RX FY JY RY : Rect.EdgeField cell22)
    (hX : pair FX JX = primalMinimizer 1 one_pos
      (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
      (Rect.potZero cell22) (Rect.solZero cell22) P)
    (hY : pair FY JY = primalMinimizer 1 one_pos
      (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
      (Rect.potZero cell22) (Rect.solZero cell22) Q)
    (hRX : JX - Rect.streamOperator cell22 cornerHeight FX = RX)
    (hRY : JY - Rect.streamOperator cell22 cornerHeight FY = RY) :
    cornerEntry P Q = inner ℝ FX FY + inner ℝ RX RY := by
  exact corner_coarse_eq_candidate_pairing P Q FX JX RX FY JY RY hX hY hRX hRY

 theorem corner_p0_p1 : cornerEntry (potentialDatum ![1, 0]) (potentialDatum ![0, 1]) = -191/1488 := by
  rw [cornerEntry_candidate _ _ p0F p0J p0R p1F p1J p1R
    p0_minimizer p1_minimizer p0_residual p1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p0F, p0R, p1F, p1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p1_p0 : cornerEntry (potentialDatum ![0, 1]) (potentialDatum ![1, 0]) = -191/1488 := by
  rw [cornerEntry_candidate _ _ p1F p1J p1R p0F p0J p0R
    p1_minimizer p0_minimizer p1_residual p0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p1F, p1R, p0F, p0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p1_p1 : cornerEntry (potentialDatum ![0, 1]) (potentialDatum ![0, 1]) = 2351/1488 := by
  rw [cornerEntry_candidate _ _ p1F p1J p1R p1F p1J p1R
    p1_minimizer p1_minimizer p1_residual p1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p1F, p1R, p1F, p1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p0_q0 : cornerEntry (potentialDatum ![1, 0]) (fluxDatum ![1, 0]) = -7/124 := by
  rw [cornerEntry_candidate _ _ p0F p0J p0R q0F q0J q0R
    p0_minimizer q0_minimizer p0_residual q0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p0F, p0R, q0F, q0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p0_q1 : cornerEntry (potentialDatum ![1, 0]) (fluxDatum ![0, 1]) = -55/124 := by
  rw [cornerEntry_candidate _ _ p0F p0J p0R q1F q1J q1R
    p0_minimizer q1_minimizer p0_residual q1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p0F, p0R, q1F, q1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p1_q0 : cornerEntry (potentialDatum ![0, 1]) (fluxDatum ![1, 0]) = 55/124 := by
  rw [cornerEntry_candidate _ _ p1F p1J p1R q0F q0J q0R
    p1_minimizer q0_minimizer p1_residual q0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p1F, p1R, q0F, q0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_p1_q1 : cornerEntry (potentialDatum ![0, 1]) (fluxDatum ![0, 1]) = 7/124 := by
  rw [cornerEntry_candidate _ _ p1F p1J p1R q1F q1J q1R
    p1_minimizer q1_minimizer p1_residual q1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [p1F, p1R, q1F, q1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q0_p0 : cornerEntry (fluxDatum ![1, 0]) (potentialDatum ![1, 0]) = -7/124 := by
  rw [cornerEntry_candidate _ _ q0F q0J q0R p0F p0J p0R
    q0_minimizer p0_minimizer q0_residual p0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q0F, q0R, p0F, p0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q0_p1 : cornerEntry (fluxDatum ![1, 0]) (potentialDatum ![0, 1]) = 55/124 := by
  rw [cornerEntry_candidate _ _ q0F q0J q0R p1F p1J p1R
    q0_minimizer p1_minimizer q0_residual p1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q0F, q0R, p1F, p1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q0_q0 : cornerEntry (fluxDatum ![1, 0]) (fluxDatum ![1, 0]) = 59/62 := by
  rw [cornerEntry_candidate _ _ q0F q0J q0R q0F q0J q0R
    q0_minimizer q0_minimizer q0_residual q0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q0F, q0R, q0F, q0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q0_q1 : cornerEntry (fluxDatum ![1, 0]) (fluxDatum ![0, 1]) = 3/62 := by
  rw [cornerEntry_candidate _ _ q0F q0J q0R q1F q1J q1R
    q0_minimizer q1_minimizer q0_residual q1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q0F, q0R, q1F, q1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q1_p0 : cornerEntry (fluxDatum ![0, 1]) (potentialDatum ![1, 0]) = -55/124 := by
  rw [cornerEntry_candidate _ _ q1F q1J q1R p0F p0J p0R
    q1_minimizer p0_minimizer q1_residual p0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q1F, q1R, p0F, p0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q1_p1 : cornerEntry (fluxDatum ![0, 1]) (potentialDatum ![0, 1]) = 7/124 := by
  rw [cornerEntry_candidate _ _ q1F q1J q1R p1F p1J p1R
    q1_minimizer p1_minimizer q1_residual p1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q1F, q1R, p1F, p1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q1_q0 : cornerEntry (fluxDatum ![0, 1]) (fluxDatum ![1, 0]) = 3/62 := by
  rw [cornerEntry_candidate _ _ q1F q1J q1R q0F q0J q0R
    q1_minimizer q0_minimizer q1_residual q0_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q1F, q1R, q0F, q0R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

 theorem corner_q1_q1 : cornerEntry (fluxDatum ![0, 1]) (fluxDatum ![0, 1]) = 59/62 := by
  rw [cornerEntry_candidate _ _ q1F q1J q1R q1F q1J q1R
    q1_minimizer q1_minimizer q1_residual q1_residual]
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [q1F, q1R, q1F, q1R, mkEdge, Rect.edgeInner, Rect.area, cell22,
    Rect.edgeWeight, Rect.coordWeight, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- Transpose/sign averaging does not make either diagonal two-block scalar. -/
theorem corner_pp_offDiagonal_ne_zero :
    cornerEntry (potentialDatum ![1, 0]) (potentialDatum ![0, 1]) ≠ 0 := by
  rw [corner_p0_p1]
  norm_num

theorem corner_qq_offDiagonal_ne_zero :
    cornerEntry (fluxDatum ![1, 0]) (fluxDatum ![0, 1]) ≠ 0 := by
  rw [corner_q0_q1]
  norm_num

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Componentwise action of a linear equivalence on the L² pair space. -/
def pairEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E ≃ₗ[ℝ] E) : PairSpace E ≃ₗ[ℝ] PairSpace E where
  toFun x := pair (R (WithLp.fst x)) (R (WithLp.snd x))
  invFun x := pair (R.symm (WithLp.fst x)) (R.symm (WithLp.snd x))
  left_inv x := by apply pair_ext <;> simp
  right_inv x := by apply pair_ext <;> simp
  map_add' x y := by apply pair_ext <;> simp [map_add]
  map_smul' c x := by apply pair_ext <;> simp [map_smul]

lemma inner_pairEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E ≃ₗ[ℝ] E) (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (x y : PairSpace E) : inner ℝ (pairEquiv R x) (pairEquiv R y) = inner ℝ x y := by
  change inner ℝ (R (WithLp.fst x)) (R (WithLp.fst y)) +
    inner ℝ (R (WithLp.snd x)) (R (WithLp.snd y)) = _
  rw [hR, hR]
  rfl

lemma pairEquiv_residualTransform {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : E ≃ₗ[ℝ] E) (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E)
    (hK : ∀ x, R (K x) = K' (R x)) (x : PairSpace E) :
    pairEquiv R (residualTransform ν hν K x) =
      residualTransform ν hν K' (pairEquiv R x) := by
  apply pair_ext
  · change R (Real.sqrt ν • WithLp.fst x) = Real.sqrt ν • R (WithLp.fst x)
    rw [map_smul]
  · change R (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x))) =
      Real.sqrt ν⁻¹ • (R (WithLp.snd x) - K' (R (WithLp.fst x)))
    rw [map_smul, map_sub, hK]

lemma pairEquiv_constantMap {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (c c' : D →ₗ[ℝ] E) (hC : ∀ d, R (c d) = c' (RD d)) (Q : PairSpace D) :
    pairEquiv R (constantMap c Q) = constantMap c' (pairEquiv RD Q) := by
  apply pair_ext <;> exact hC _

/-- Equivariance of the unique minimizer, with exact variation-space
invariance rather than merely an energy upper bound. -/
lemma primalMinimizer_pairEquiv {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E) (c c' : D →ₗ[ℝ] E)
    (U U' S S' : Submodule ℝ E)
    (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (hC : ∀ d, R (c d) = c' (RD d))
    (hU : ∀ u, R u ∈ U' ↔ u ∈ U) (hS : ∀ j, R j ∈ S' ↔ j ∈ S)
    (hK : ∀ x, R (K x) = K' (R x)) (Q : PairSpace D) :
    pairEquiv R (primalMinimizer ν hν K c U S Q) =
      primalMinimizer ν hν K' c' U' S' (pairEquiv RD Q) := by
  apply eq_primalMinimizer_of_euler ν hν K' c' U' S'
  · have hd := constant_sub_primalMinimizer_mem ν hν K c U S Q
    have hRmem : pairEquiv R (constantMap c Q - primalMinimizer ν hν K c U S Q) ∈
        pairSubspace U' S' := by
      exact ⟨(hU _).mpr hd.1, (hS _).mpr hd.2⟩
    rw [map_sub, pairEquiv_constantMap R RD c c' hC] at hRmem
    exact hRmem
  · intro v hv
    let w := (pairEquiv R).symm v
    have hw : w ∈ pairSubspace U S := by
      have hRv : pairEquiv R w ∈ pairSubspace U' S' := by
        rw [show pairEquiv R w = v from (pairEquiv R).apply_symm_apply v]
        exact hv
      exact ⟨(hU _).mp hRv.1, (hS _).mp hRv.2⟩
    have he := primalMinimizer_euler ν hν K c U S Q w hw
    calc
      inner ℝ
          (residualTransform ν hν K'
            (pairEquiv R (primalMinimizer ν hν K c U S Q)))
          (residualTransform ν hν K' v) =
          inner ℝ (pairEquiv R (residualTransform ν hν K
            (primalMinimizer ν hν K c U S Q)))
            (pairEquiv R (residualTransform ν hν K w)) := by
              rw [← show pairEquiv R w = v from (pairEquiv R).apply_symm_apply v,
                ← pairEquiv_residualTransform R ν hν K K' hK,
                ← pairEquiv_residualTransform R ν hν K K' hK]
      _ = inner ℝ (residualTransform ν hν K
            (primalMinimizer ν hν K c U S Q))
          (residualTransform ν hν K w) := inner_pairEquiv R hR _ _
      _ = 0 := he

/-- Coarse-response covariance transported by the same equivalences. -/
lemma coarseOperator_pairEquiv_inner {E D : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (R : E ≃ₗ[ℝ] E) (RD : D ≃ₗ[ℝ] D)
    (ν : ℝ) (hν : 0 < ν) (K K' : E →ₗ[ℝ] E) (c c' : D →ₗ[ℝ] E)
    (U U' S S' : Submodule ℝ E)
    (hR : ∀ x y, inner ℝ (R x) (R y) = inner ℝ x y)
    (hC : ∀ d, R (c d) = c' (RD d))
    (hU : ∀ u, R u ∈ U' ↔ u ∈ U) (hS : ∀ j, R j ∈ S' ↔ j ∈ S)
    (hK : ∀ x, R (K x) = K' (R x)) (P Q : PairSpace D) :
    inner ℝ (pairEquiv RD P) (coarseOperator ν hν K' c' U' S' (pairEquiv RD Q)) =
      inner ℝ P (coarseOperator ν hν K c U S Q) := by
  rw [coarseOperator_inner, ← inner_cellOperator ν hν K',
    ← primalMinimizer_pairEquiv R RD ν hν K K' c c' U U' S S' hR hC hU hS hK,
    ← primalMinimizer_pairEquiv R RD ν hν K K' c c' U U' S S' hR hC hU hS hK,
    ← pairEquiv_residualTransform R ν hν K K' hK,
    ← pairEquiv_residualTransform R ν hν K K' hK,
    inner_pairEquiv R hR, inner_cellOperator, ← coarseOperator_inner]

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Reversal of the two horizontal face/bond indices. -/
def reflectI : Fin 2 → Fin 2 := ![1, 0]
/-- Reversal of the three horizontal vertex indices. -/
def reflectJ : Fin 3 → Fin 3 := ![2, 1, 0]

/-- Oriented horizontal-axis reflection on one-forms. -/
def reflectEdgeFunction (F : Rect.EdgeField cell22) : Rect.EdgeField cell22 :=
  mkEdge
    (fun i j => -F (Sum.inl (reflectI i, j)))
    (fun i j => F (Sum.inr (reflectJ i, j)))

/-- The oriented reflection as a linear involution. -/
def reflectEdge : Rect.EdgeField cell22 ≃ₗ[ℝ] Rect.EdgeField cell22 where
  toFun := reflectEdgeFunction
  invFun := reflectEdgeFunction
  left_inv F := by
    funext e
    rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
      fin_cases i <;> fin_cases j <;>
        simp [reflectEdgeFunction, reflectI, reflectJ, mkEdge]
  right_inv F := by
    funext e
    rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
      fin_cases i <;> fin_cases j <;>
        simp [reflectEdgeFunction, reflectI, reflectJ, mkEdge]
  map_add' F G := by
    funext e
    cases e <;> simp [reflectEdgeFunction, Rect.edgeField_add_apply, mkEdge] <;> ring
  map_smul' c F := by
    funext e
    cases e <;> simp [reflectEdgeFunction, Rect.edgeField_smul_apply, mkEdge]

@[simp] lemma reflectEdge_apply (F : Rect.EdgeField cell22) :
    reflectEdge F = reflectEdgeFunction F := rfl
@[simp] lemma reflectEdge_symm_apply (F : Rect.EdgeField cell22) :
    reflectEdge.symm F = reflectEdge F := rfl

lemma reflectEdge_involutive (F : Rect.EdgeField cell22) :
    reflectEdge (reflectEdge F) = F := reflectEdge.left_inv F

lemma inner_reflectEdge (F G : Rect.EdgeField cell22) :
    inner ℝ (reflectEdge F) (reflectEdge G) = inner ℝ F G := by
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  simp only [reflectEdge_apply, reflectEdgeFunction, mkEdge, Rect.edgeInner,
    Rect.area, cell22, Rect.edgeWeight, Rect.coordWeight, reflectI, reflectJ,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  norm_num
  simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

lemma inner_reflectEdge_right (F G : Rect.EdgeField cell22) :
    inner ℝ F (reflectEdge G) = inner ℝ (reflectEdge F) G := by
  calc
    inner ℝ F (reflectEdge G) = inner ℝ (reflectEdge F)
        (reflectEdge (reflectEdge G)) := (inner_reflectEdge F (reflectEdge G)).symm
    _ = inner ℝ (reflectEdge F) G := by rw [reflectEdge_involutive]

/-- Height sign on vertices, used to identify reflected gradients. -/
def reflectVertex (f : Rect.Vertex cell22 → ℝ) : Rect.Vertex cell22 → ℝ :=
  fun x => f (reflectJ x.1, x.2)

lemma reflectEdge_gradient (f : Rect.Vertex cell22 → ℝ) :
    reflectEdge (Rect.gradient cell22 f) = Rect.gradient cell22 (reflectVertex f) := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [reflectEdge_apply, reflectEdgeFunction, reflectVertex,
        Rect.gradient_h, Rect.gradient_v, reflectI, reflectJ, mkEdge]
  all_goals simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma reflectEdge_centralGradient : reflectEdge centralGradient = centralGradient := by
  funext e
  rcases e with e | e <;> rcases e with ⟨i, j⟩ <;>
    fin_cases i <;> fin_cases j <;>
      norm_num [reflectEdge_apply, reflectEdgeFunction, reflectI, reflectJ,
        centralGradient, Rect.dirichletGradient, Rect.gradient_h, Rect.gradient_v,
        LinearMap.coe_comp, Function.comp_apply, centralPotential, mkEdge, mkVertex]
  all_goals simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

lemma reflectEdge_potZero (u : Rect.EdgeField cell22) (hu : u ∈ Rect.potZero cell22) :
    reflectEdge u ∈ Rect.potZero cell22 := by
  obtain ⟨w, rfl⟩ := hu
  change reflectEdge (Rect.dirichletGradient cell22 w) ∈ Rect.potZero cell22
  rw [dirichlet_eq_central_smul w, map_smul (Rect.dirichletGradient cell22)]
  change reflectEdge ((w.1 (1, 1)) • centralGradient) ∈ Rect.potZero cell22
  rw [map_smul, reflectEdge_centralGradient]
  exact (Rect.potZero cell22).smul_mem _ centralGradient_mem_potZero

lemma reflectEdge_mem_potZero_iff (u : Rect.EdgeField cell22) :
    reflectEdge u ∈ Rect.potZero cell22 ↔ u ∈ Rect.potZero cell22 := by
  constructor
  · intro h
    have h' := reflectEdge_potZero (reflectEdge u) h
    simpa only [reflectEdge_involutive] using h'
  · exact reflectEdge_potZero u

lemma reflectEdge_solZero (j : Rect.EdgeField cell22) (hj : j ∈ Rect.solZero cell22) :
    reflectEdge j ∈ Rect.solZero cell22 := by
  rw [Rect.solZero, Submodule.mem_orthogonal'] at hj ⊢
  intro F hF
  obtain ⟨f, rfl⟩ := hF
  rw [real_inner_comm, inner_reflectEdge_right, reflectEdge_gradient, real_inner_comm]
  exact hj _ ⟨reflectVertex f, rfl⟩

lemma reflectEdge_mem_solZero_iff (j : Rect.EdgeField cell22) :
    reflectEdge j ∈ Rect.solZero cell22 ↔ j ∈ Rect.solZero cell22 := by
  constructor
  · intro h
    have h' := reflectEdge_solZero (reflectEdge j) h
    simpa only [reflectEdge_involutive] using h'
  · exact reflectEdge_solZero j

/-- Signed first-coordinate reflection on the datum axes. -/
def reflectDatumAxis : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![-p.ofLp 0, p.ofLp 1]
  invFun p := WithLp.toLp 2 ![-p.ofLp 0, p.ofLp 1]
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp <;> ring
  right_inv p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp <;> ring
  map_add' p q := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp <;> ring

@[simp] lemma reflectDatumAxis_apply_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectDatumAxis p).ofLp 0 = -p.ofLp 0 := rfl
@[simp] lemma reflectDatumAxis_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectDatumAxis p).ofLp 1 = p.ofLp 1 := rfl

lemma reflectEdge_datumConstant (d : EuclideanSpace ℝ (Fin 2)) :
    reflectEdge (datumConstant cell22 d) = datumConstant cell22 (reflectDatumAxis d) := by
  funext e
  cases e with
  | inl e =>
    change -d.ofLp 0 = (reflectDatumAxis d).ofLp 0
    simp
  | inr e =>
    change d.ofLp 1 = (reflectDatumAxis d).ofLp 1
    simp

/-- Negated height pullback; its sign is required for oriented residual covariance. -/
def reflectedHeight (x : Rect.Face cell22) : ℝ :=
  -cornerHeight (reflectI x.1, x.2)

lemma reflectEdge_streamOperator (F : Rect.EdgeField cell22) :
    reflectEdge (Rect.streamOperator cell22 cornerHeight F) =
      Rect.streamOperator cell22 reflectedHeight (reflectEdge F) := by
  apply ext_inner_left ℝ
  intro H
  rw [inner_reflectEdge_right, Rect.streamOperator_inner, Rect.streamOperator_inner]
  simp only [Rect.streamForm, Rect.area, cell22, cornerHeight, reflectedHeight,
    reflectEdge_apply, reflectEdgeFunction, Rect.faceA, Rect.faceB, reflectI,
    reflectJ, mkEdge, Fin.sum_univ_succ, Fin.sum_univ_zero, Fintype.sum_prod_type]
  norm_num
  simp [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  ring

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

/-- Response entry of the reflected literal cell. -/
def reflectedEntry (P Q : Datum2) : ℝ := inner ℝ P
  (coarseOperator 1 one_pos (Rect.streamOperator cell22 reflectedHeight)
    (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q)

/-- The oriented cell isomorphism at the level of every coarse entry. -/
theorem reflectedEntry_transport (P Q : Datum2) :
    inner ℝ (pairEquiv reflectDatumAxis P)
      (coarseOperator 1 one_pos (Rect.streamOperator cell22 reflectedHeight)
        (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22)
        (pairEquiv reflectDatumAxis Q)) = cornerEntry P Q := by
  exact coarseOperator_pairEquiv_inner reflectEdge reflectDatumAxis 1 one_pos
    (Rect.streamOperator cell22 cornerHeight)
    (Rect.streamOperator cell22 reflectedHeight)
    (datumConstant cell22) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.potZero cell22)
    (Rect.solZero cell22) (Rect.solZero cell22)
    inner_reflectEdge reflectEdge_datumConstant
    reflectEdge_mem_potZero_iff reflectEdge_mem_solZero_iff
    reflectEdge_streamOperator P Q

lemma pairEquiv_reflect_p0 : pairEquiv reflectDatumAxis (potentialDatum ![1, 0]) =
    -potentialDatum ![1, 0] := by
  apply pair_ext <;>
    apply (WithLp.ext_iff 2).mpr <;> funext i <;> fin_cases i <;>
      simp [potentialDatum, pairEquiv, reflectDatumAxis]

lemma pairEquiv_reflect_p1 : pairEquiv reflectDatumAxis (potentialDatum ![0, 1]) =
    potentialDatum ![0, 1] := by
  apply pair_ext <;>
    apply (WithLp.ext_iff 2).mpr <;> funext i <;> fin_cases i <;>
      simp [potentialDatum, pairEquiv, reflectDatumAxis]

lemma pairEquiv_reflect_q0 : pairEquiv reflectDatumAxis (fluxDatum ![1, 0]) =
    -fluxDatum ![1, 0] := by
  apply pair_ext <;>
    apply (WithLp.ext_iff 2).mpr <;> funext i <;> fin_cases i <;>
      simp [fluxDatum, pairEquiv, reflectDatumAxis]

lemma pairEquiv_reflect_q1 : pairEquiv reflectDatumAxis (fluxDatum ![0, 1]) =
    fluxDatum ![0, 1] := by
  apply pair_ext <;>
    apply (WithLp.ext_iff 2).mpr <;> funext i <;> fin_cases i <;>
      simp [fluxDatum, pairEquiv, reflectDatumAxis]

theorem reflected_pp00 : reflectedEntry (potentialDatum ![1, 0])
    (potentialDatum ![1, 0]) = 2351/1488 := by
  have h := reflectedEntry_transport (potentialDatum ![1, 0]) (potentialDatum ![1, 0])
  rw [pairEquiv_reflect_p0, map_neg, inner_neg_left, inner_neg_right, neg_neg] at h
  exact h.trans corner_pp00

theorem reflected_pp01 : reflectedEntry (potentialDatum ![1, 0])
    (potentialDatum ![0, 1]) = 191/1488 := by
  have h := reflectedEntry_transport (potentialDatum ![1, 0]) (potentialDatum ![0, 1])
  rw [pairEquiv_reflect_p0, pairEquiv_reflect_p1, inner_neg_left] at h
  change -reflectedEntry (potentialDatum ![1, 0]) (potentialDatum ![0, 1]) = _ at h
  rw [corner_p0_p1] at h
  linarith

theorem reflected_pp11 : reflectedEntry (potentialDatum ![0, 1])
    (potentialDatum ![0, 1]) = 2351/1488 := by
  have h := reflectedEntry_transport (potentialDatum ![0, 1]) (potentialDatum ![0, 1])
  rw [pairEquiv_reflect_p1] at h
  exact h.trans corner_p1_p1

theorem reflected_qq00 : reflectedEntry (fluxDatum ![1, 0])
    (fluxDatum ![1, 0]) = 59/62 := by
  have h := reflectedEntry_transport (fluxDatum ![1, 0]) (fluxDatum ![1, 0])
  rw [pairEquiv_reflect_q0, map_neg, inner_neg_left, inner_neg_right, neg_neg] at h
  exact h.trans corner_q0_q0

theorem reflected_qq01 : reflectedEntry (fluxDatum ![1, 0])
    (fluxDatum ![0, 1]) = -3/62 := by
  have h := reflectedEntry_transport (fluxDatum ![1, 0]) (fluxDatum ![0, 1])
  rw [pairEquiv_reflect_q0, pairEquiv_reflect_q1, inner_neg_left] at h
  change -reflectedEntry (fluxDatum ![1, 0]) (fluxDatum ![0, 1]) = _ at h
  rw [corner_q0_q1] at h
  linarith

theorem reflected_qq11 : reflectedEntry (fluxDatum ![0, 1])
    (fluxDatum ![0, 1]) = 59/62 := by
  have h := reflectedEntry_transport (fluxDatum ![0, 1]) (fluxDatum ![0, 1])
  rw [pairEquiv_reflect_q1] at h
  exact h.trans corner_q1_q1

/-- Same datum entry after replacing the stream by its negative. -/
def negCornerEntry (P Q : Datum2) : ℝ := inner ℝ P
  (coarseOperator 1 one_pos (-Rect.streamOperator cell22 cornerHeight)
    (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q)

/-- Its reflected counterpart, used in the four-stream average. -/
def negReflectedEntry (P Q : Datum2) : ℝ := inner ℝ P
  (coarseOperator 1 one_pos (-Rect.streamOperator cell22 reflectedHeight)
    (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q)

lemma negCorner_pp (p p' : Fin 2 → ℝ) :
    negCornerEntry (potentialDatum p) (potentialDatum p') =
      cornerEntry (potentialDatum p) (potentialDatum p') := by
  exact SignSymmetry.coarseOperator_neg_pp 1 one_pos
    (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 p) (WithLp.toLp 2 p')

lemma negCorner_qq (q q' : Fin 2 → ℝ) :
    negCornerEntry (fluxDatum q) (fluxDatum q') =
      cornerEntry (fluxDatum q) (fluxDatum q') := by
  exact SignSymmetry.coarseOperator_neg_qq 1 one_pos
    (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 q) (WithLp.toLp 2 q')

lemma negReflected_pp (p p' : Fin 2 → ℝ) :
    negReflectedEntry (potentialDatum p) (potentialDatum p') =
      reflectedEntry (potentialDatum p) (potentialDatum p') := by
  exact SignSymmetry.coarseOperator_neg_pp 1 one_pos
    (Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 p) (WithLp.toLp 2 p')

lemma negReflected_qq (q q' : Fin 2 → ℝ) :
    negReflectedEntry (fluxDatum q) (fluxDatum q') =
      reflectedEntry (fluxDatum q) (fluxDatum q') := by
  exact SignSymmetry.coarseOperator_neg_qq 1 one_pos
    (Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 q) (WithLp.toLp 2 q')

/-- `pp00` in the compact entry notation. -/
theorem corner_p0_p0 : cornerEntry (potentialDatum ![1, 0]) (potentialDatum ![1, 0]) =
    2351/1488 := corner_pp00

/-- Uniform average over the corner stream and its negative. -/
def signAverageEntry (P Q : Datum2) : ℝ :=
  (cornerEntry P Q + negCornerEntry P Q) / 2

/-- Uniform average over the original/reflected streams and both signs. -/
def fourAverageEntry (P Q : Datum2) : ℝ :=
  (cornerEntry P Q + negCornerEntry P Q + reflectedEntry P Q + negReflectedEntry P Q) / 4

 theorem signAverage_pp_offDiagonal : signAverageEntry (potentialDatum ![1, 0])
    (potentialDatum ![0, 1]) = -191/1488 := by
  rw [signAverageEntry, negCorner_pp, corner_p0_p1]
  norm_num

theorem signAverage_qq_offDiagonal : signAverageEntry (fluxDatum ![1, 0])
    (fluxDatum ![0, 1]) = 3/62 := by
  rw [signAverageEntry, negCorner_qq, corner_q0_q1]
  norm_num

lemma negCorner_pq (p q : Fin 2 → ℝ) :
    negCornerEntry (potentialDatum p) (fluxDatum q) =
      -cornerEntry (potentialDatum p) (fluxDatum q) := by
  exact SignSymmetry.coarseOperator_neg_pq 1 one_pos
    (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 p) (WithLp.toLp 2 q)

lemma negCorner_qp (q p : Fin 2 → ℝ) :
    negCornerEntry (fluxDatum q) (potentialDatum p) =
      -cornerEntry (fluxDatum q) (potentialDatum p) := by
  exact SignSymmetry.coarseOperator_neg_qp 1 one_pos
    (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 q) (WithLp.toLp 2 p)

lemma negReflected_pq (p q : Fin 2 → ℝ) :
    negReflectedEntry (potentialDatum p) (fluxDatum q) =
      -reflectedEntry (potentialDatum p) (fluxDatum q) := by
  exact SignSymmetry.coarseOperator_neg_pq 1 one_pos
    (Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 p) (WithLp.toLp 2 q)

lemma negReflected_qp (q p : Fin 2 → ℝ) :
    negReflectedEntry (fluxDatum q) (potentialDatum p) =
      -reflectedEntry (fluxDatum q) (potentialDatum p) := by
  exact SignSymmetry.coarseOperator_neg_qp 1 one_pos
    (Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) (WithLp.toLp 2 q) (WithLp.toLp 2 p)

theorem signAverage_pq_zero (p q : Fin 2 → ℝ) :
    signAverageEntry (potentialDatum p) (fluxDatum q) = 0 := by
  rw [signAverageEntry, negCorner_pq]
  ring

theorem signAverage_qp_zero (q p : Fin 2 → ℝ) :
    signAverageEntry (fluxDatum q) (potentialDatum p) = 0 := by
  rw [signAverageEntry, negCorner_qp]
  ring

/-- The additional oriented reflection cancels precisely the obstruction. -/
theorem fourAverage_pp_offDiagonal : fourAverageEntry (potentialDatum ![1, 0])
    (potentialDatum ![0, 1]) = 0 := by
  rw [fourAverageEntry, negCorner_pp, negReflected_pp, corner_p0_p1, reflected_pp01]
  norm_num

theorem fourAverage_qq_offDiagonal : fourAverageEntry (fluxDatum ![1, 0])
    (fluxDatum ![0, 1]) = 0 := by
  rw [fourAverageEntry, negCorner_qq, negReflected_qq, corner_q0_q1, reflected_qq01]
  norm_num

theorem fourAverage_pp00 : fourAverageEntry (potentialDatum ![1, 0])
    (potentialDatum ![1, 0]) = 2351/1488 := by
  rw [fourAverageEntry, negCorner_pp, negReflected_pp, corner_p0_p0, reflected_pp00]
  norm_num

theorem fourAverage_pp11 : fourAverageEntry (potentialDatum ![0, 1])
    (potentialDatum ![0, 1]) = 2351/1488 := by
  rw [fourAverageEntry, negCorner_pp, negReflected_pp, corner_p1_p1, reflected_pp11]
  norm_num

theorem fourAverage_qq00 : fourAverageEntry (fluxDatum ![1, 0])
    (fluxDatum ![1, 0]) = 59/62 := by
  rw [fourAverageEntry, negCorner_qq, negReflected_qq, corner_q0_q0, reflected_qq00]
  norm_num

theorem fourAverage_qq11 : fourAverageEntry (fluxDatum ![0, 1])
    (fluxDatum ![0, 1]) = 59/62 := by
  rw [fourAverageEntry, negCorner_qq, negReflected_qq, corner_q1_q1, reflected_qq11]
  norm_num

theorem fourAverage_pq_zero (p q : Fin 2 → ℝ) :
    fourAverageEntry (potentialDatum p) (fluxDatum q) = 0 := by
  rw [fourAverageEntry, negCorner_pq, negReflected_pq]
  ring

theorem fourAverage_qp_zero (q p : Fin 2 → ℝ) :
    fourAverageEntry (fluxDatum q) (potentialDatum p) = 0 := by
  rw [fourAverageEntry, negCorner_qp, negReflected_qp]
  ring

end

end SquareIce.FiniteCell.CelisoCorner

namespace SquareIce.FiniteCell.CelisoCorner

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response

noncomputable section

lemma cornerEntry_symm (P Q : Datum2) : cornerEntry P Q = cornerEntry Q P := by
  simpa only [cornerEntry, real_inner_comm] using (Response.coarseOperator_isSymmetric 1 one_pos
    (Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) P Q).symm

lemma negCornerEntry_symm (P Q : Datum2) : negCornerEntry P Q = negCornerEntry Q P := by
  simpa only [negCornerEntry, real_inner_comm] using (Response.coarseOperator_isSymmetric 1 one_pos
    (-Rect.streamOperator cell22 cornerHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) P Q).symm

lemma reflectedEntry_symm (P Q : Datum2) : reflectedEntry P Q = reflectedEntry Q P := by
  simpa only [reflectedEntry, real_inner_comm] using (Response.coarseOperator_isSymmetric 1 one_pos
    (Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) P Q).symm

lemma negReflectedEntry_symm (P Q : Datum2) :
    negReflectedEntry P Q = negReflectedEntry Q P := by
  simpa only [negReflectedEntry, real_inner_comm] using (Response.coarseOperator_isSymmetric 1 one_pos
    (-Rect.streamOperator cell22 reflectedHeight) (datumConstant cell22)
    (Rect.potZero cell22) (Rect.solZero cell22) P Q).symm

lemma fourAverageEntry_symm (P Q : Datum2) :
    fourAverageEntry P Q = fourAverageEntry Q P := by
  rw [fourAverageEntry, fourAverageEntry, cornerEntry_symm, negCornerEntry_symm,
    reflectedEntry_symm, negReflectedEntry_symm]

/-- Reverse off-diagonal entries vanish by exact self-adjointness. -/
theorem fourAverage_pp10 : fourAverageEntry (potentialDatum ![0, 1])
    (potentialDatum ![1, 0]) = 0 := by
  rw [fourAverageEntry_symm, fourAverage_pp_offDiagonal]

theorem fourAverage_qq10 : fourAverageEntry (fluxDatum ![0, 1])
    (fluxDatum ![1, 0]) = 0 := by
  rw [fourAverageEntry_symm, fourAverage_qq_offDiagonal]

theorem signAverage_pp_offDiagonal_ne_zero : signAverageEntry (potentialDatum ![1, 0])
    (potentialDatum ![0, 1]) ≠ 0 := by
  rw [signAverage_pp_offDiagonal]
  norm_num

theorem signAverage_qq_offDiagonal_ne_zero : signAverageEntry (fluxDatum ![1, 0])
    (fluxDatum ![0, 1]) ≠ 0 := by
  rw [signAverage_qq_offDiagonal]
  norm_num

end

end SquareIce.FiniteCell.CelisoCorner
