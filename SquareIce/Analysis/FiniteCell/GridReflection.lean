import SquareIce.Analysis.FiniteCell.CellEquivariance

/-!
# Oriented horizontal reflection of an arbitrary weighted rectangular cell

The face index reverses as `i ↦ N-1-i`; horizontal one-forms acquire a sign,
vertical one-forms do not.  The stream therefore transforms by `h ↦ -h ∘ r`.
-/

open scoped BigOperators InnerProductSpace

namespace SquareIce.CelisoReflection.GridReflection

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

variable (U : Rect)

/-- Reflection of a face in the horizontal coordinate. -/
def reflectFace (x : Rect.Face U) : Rect.Face U := (x.1.rev, x.2)

/-- Reflection of a vertex in the horizontal coordinate. -/
def reflectVertex (x : Rect.Vertex U) : Rect.Vertex U := (x.1.rev, x.2)

/-- The face reflection as an involutive equivalence. -/
def reflectFaceEquiv : Rect.Face U ≃ Rect.Face U where
  toFun := reflectFace U
  invFun := reflectFace U
  left_inv x := by cases x; simp [reflectFace]
  right_inv x := by cases x; simp [reflectFace]

/-- Pull back a face stream along reflection. -/
def reflectFaceHeight (h : Rect.Face U → ℝ) : Rect.Face U → ℝ :=
  fun x => h (reflectFace U x)

/-- Pull back a vertex function along reflection. -/
def reflectVertexFunction (f : Rect.Vertex U → ℝ) : Rect.Vertex U → ℝ :=
  fun x => f (reflectVertex U x)

/-- The reflected positive edge, with its orientation ignored. -/
def reflectEdgeIndex : Rect.Edge U ≃ Rect.Edge U :=
  Equiv.sumCongr
    (Fin.revPerm.prodCongr (Equiv.refl _))
    (Fin.revPerm.prodCongr (Equiv.refl _))

@[simp] lemma reflectEdgeIndex_h (e : Rect.HEdge U) :
    reflectEdgeIndex U (Sum.inl e) = Sum.inl (e.1.rev, e.2) := rfl

@[simp] lemma reflectEdgeIndex_v (e : Rect.VEdge U) :
    reflectEdgeIndex U (Sum.inr e) = Sum.inr (e.1.rev, e.2) := rfl

/-- Oriented horizontal reflection on one-forms. -/
def reflectEdgeFunction (F : Rect.EdgeField U) : Rect.EdgeField U
  | Sum.inl e => -F (Sum.inl (e.1.rev, e.2))
  | Sum.inr e => F (Sum.inr (e.1.rev, e.2))

/-- The oriented reflection as a linear involution. -/
def reflectEdge : Rect.EdgeField U ≃ₗ[ℝ] Rect.EdgeField U where
  toFun := reflectEdgeFunction U
  invFun := reflectEdgeFunction U
  left_inv F := by
    funext e
    cases e <;> simp [reflectEdgeFunction]
  right_inv F := by
    funext e
    cases e <;> simp [reflectEdgeFunction]
  map_add' F G := by
    funext e
    cases e <;> simp [reflectEdgeFunction, Rect.edgeField_add_apply] <;> ring
  map_smul' c F := by
    funext e
    cases e <;> simp [reflectEdgeFunction, Rect.edgeField_smul_apply]

@[simp] lemma reflectEdge_apply (F : Rect.EdgeField U) :
    reflectEdge U F = reflectEdgeFunction U F := rfl

@[simp] lemma reflectEdge_symm_apply (F : Rect.EdgeField U) :
    (reflectEdge U).symm F = reflectEdge U F := rfl

lemma reflectEdge_involutive (F : Rect.EdgeField U) :
    reflectEdge U (reflectEdge U F) = F := (reflectEdge U).left_inv F

@[simp] lemma reflectEdgeIndex_involutive (e : Rect.Edge U) :
    reflectEdgeIndex U (reflectEdgeIndex U e) = e := by
  cases e <;> simp

/-- Reversal preserves the exact endpoint weights. -/
lemma coordWeight_rev {N : ℕ} (i : Fin (N + 1)) :
    Rect.coordWeight N i.rev = Rect.coordWeight N i := by
  have h := Fin.rev_add_cast i
  unfold Rect.coordWeight
  by_cases hi : i.val = 0 ∨ i.val = N
  · have hr : i.rev.val = 0 ∨ i.rev.val = N := by omega
    rw [if_pos hr, if_pos hi]
  · have hr : ¬(i.rev.val = 0 ∨ i.rev.val = N) := by omega
    rw [if_neg hr, if_neg hi]

@[simp] lemma edgeWeight_reflectEdgeIndex (e : Rect.Edge U) :
    Rect.edgeWeight U (reflectEdgeIndex U e) = Rect.edgeWeight U e := by
  cases e with
  | inl e => simp [Rect.edgeWeight]
  | inr e => simp [Rect.edgeWeight, coordWeight_rev]

/-- The weighted edge inner product is exactly invariant. -/
lemma inner_reflectEdge (F G : Rect.EdgeField U) :
    inner ℝ (reflectEdge U F) (reflectEdge U G) = inner ℝ F G := by
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  unfold Rect.edgeInner
  congr 1
  apply Fintype.sum_equiv (reflectEdgeIndex U)
  intro e
  rw [edgeWeight_reflectEdgeIndex]
  cases e with
  | inl e => simp [reflectEdgeFunction]
  | inr e => simp [reflectEdgeFunction]

lemma inner_reflectEdge_right (F G : Rect.EdgeField U) :
    inner ℝ F (reflectEdge U G) = inner ℝ (reflectEdge U F) G := by
  calc
    inner ℝ F (reflectEdge U G) = inner ℝ (reflectEdge U F)
        (reflectEdge U (reflectEdge U G)) := (inner_reflectEdge U F _).symm
    _ = inner ℝ (reflectEdge U F) G := by rw [reflectEdge_involutive]

/-- Horizontal face averages reflect with a sign. -/
@[simp] lemma faceA_reflectEdge (F : Rect.EdgeField U) (x : Rect.Face U) :
    Rect.faceA U (reflectEdge U F) x = -Rect.faceA U F (reflectFace U x) := by
  rcases x with ⟨i, j⟩
  simp [Rect.faceA, reflectFace, reflectEdgeFunction]
  ring

/-- Vertical face averages reflect without a sign. -/
@[simp] lemma faceB_reflectEdge (F : Rect.EdgeField U) (x : Rect.Face U) :
    Rect.faceB U (reflectEdge U F) x = Rect.faceB U F (reflectFace U x) := by
  rcases x with ⟨i, j⟩
  simp [Rect.faceB, reflectFace, reflectEdgeFunction, Fin.rev_castSucc,
    Fin.rev_succ]
  ring

/-- Exact covariance of the face form. -/
lemma streamForm_reflect (h : Rect.Face U → ℝ) (F G : Rect.EdgeField U) :
    Rect.streamForm U h (reflectEdge U F) (reflectEdge U G) =
      Rect.streamForm U (-reflectFaceHeight U h) F G := by
  unfold Rect.streamForm
  congr 1
  apply Fintype.sum_equiv (reflectFaceEquiv U)
  intro x
  simp only [faceA_reflectEdge, faceB_reflectEdge, reflectFaceEquiv,
    Equiv.coe_fn_mk, reflectFaceHeight, Pi.neg_apply, reflectFace, Fin.rev_rev]
  ring

/-- `R K_h = K_{-h∘r} R` for the literal Riesz stream operator. -/
lemma reflectEdge_streamOperator (h : Rect.Face U → ℝ)
    (F : Rect.EdgeField U) :
    reflectEdge U (Rect.streamOperator U h F) =
      Rect.streamOperator U (-reflectFaceHeight U h) (reflectEdge U F) := by
  apply ext_inner_left ℝ
  intro H
  rw [inner_reflectEdge_right, Rect.streamOperator_inner,
    Rect.streamOperator_inner]
  calc
    Rect.streamForm U h (reflectEdge U H) F =
        -Rect.streamForm U h F (reflectEdge U H) := Rect.streamForm_skew _ _ _ _
    _ = -Rect.streamForm U (-reflectFaceHeight U h) (reflectEdge U F) H := by
      rw [show Rect.streamForm U h F (reflectEdge U H) =
        Rect.streamForm U (-reflectFaceHeight U h) (reflectEdge U F) H by
          simpa only [reflectEdge_involutive] using
            streamForm_reflect U h (reflectEdge U F) H]
    _ = Rect.streamForm U (-reflectFaceHeight U h) H (reflectEdge U F) :=
      (Rect.streamForm_skew _ _ _ _).symm

/-- Oriented reflection identifies forward gradients with forward gradients. -/
lemma reflectEdge_gradient (f : Rect.Vertex U → ℝ) :
    reflectEdge U (Rect.gradient U f) =
      Rect.gradient U (reflectVertexFunction U f) := by
  funext e
  cases e with
  | inl e =>
      rcases e with ⟨i, j⟩
      simp [reflectEdgeFunction, reflectVertexFunction, reflectVertex,
        Rect.gradient_h, Fin.rev_succ, Fin.rev_castSucc]
  | inr e =>
      rcases e with ⟨i, j⟩
      simp [reflectEdgeFunction, reflectVertexFunction, reflectVertex,
        Rect.gradient_v]

@[simp] lemma onBoundary_reflectVertex (x : Rect.Vertex U) :
    Rect.onBoundary U (reflectVertex U x) ↔ Rect.onBoundary U x := by
  rcases x with ⟨i, j⟩
  have h := Fin.rev_add_cast i
  simp only [Rect.onBoundary, reflectVertex]
  omega

lemma reflectEdge_mem_potZero (F : Rect.EdgeField U)
    (hF : F ∈ Rect.potZero U) : reflectEdge U F ∈ Rect.potZero U := by
  obtain ⟨u, rfl⟩ := hF
  change reflectEdge U (Rect.gradient U u.1) ∈ Rect.potZero U
  rw [reflectEdge_gradient]
  refine ⟨⟨reflectVertexFunction U u.1, ?_⟩, rfl⟩
  intro x hx
  exact u.2 _ ((onBoundary_reflectVertex U x).mpr hx)

lemma reflectEdge_mem_potZero_iff (F : Rect.EdgeField U) :
    reflectEdge U F ∈ Rect.potZero U ↔ F ∈ Rect.potZero U := by
  constructor
  · intro h
    have h' := reflectEdge_mem_potZero U (reflectEdge U F) h
    simpa only [reflectEdge_involutive] using h'
  · exact reflectEdge_mem_potZero U F

lemma reflectEdge_mem_solZero (F : Rect.EdgeField U)
    (hF : F ∈ Rect.solZero U) : reflectEdge U F ∈ Rect.solZero U := by
  rw [Rect.solZero, Submodule.mem_orthogonal'] at hF ⊢
  intro G hG
  obtain ⟨f, rfl⟩ := hG
  rw [real_inner_comm, inner_reflectEdge_right, reflectEdge_gradient,
    real_inner_comm]
  exact hF _ ⟨reflectVertexFunction U f, rfl⟩

lemma reflectEdge_mem_solZero_iff (F : Rect.EdgeField U) :
    reflectEdge U F ∈ Rect.solZero U ↔ F ∈ Rect.solZero U := by
  constructor
  · intro h
    have h' := reflectEdge_mem_solZero U (reflectEdge U F) h
    simpa only [reflectEdge_involutive] using h'
  · exact reflectEdge_mem_solZero U F

/-- Signed reflection of the first datum axis. -/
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

@[simp] lemma reflectDatumAxis_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectDatumAxis p).ofLp 0 = -p.ofLp 0 := rfl
@[simp] lemma reflectDatumAxis_one (p : EuclideanSpace ℝ (Fin 2)) :
    (reflectDatumAxis p).ofLp 1 = p.ofLp 1 := rfl

lemma reflectEdge_datumConstant (d : EuclideanSpace ℝ (Fin 2)) :
    reflectEdge U (datumConstant U d) = datumConstant U (reflectDatumAxis d) := by
  funext e
  cases e with
  | inl e => change -d.ofLp 0 = (reflectDatumAxis d).ofLp 0 ; simp
  | inr e => change d.ofLp 1 = (reflectDatumAxis d).ofLp 1 ; simp

/-- Every entry of the actual coarse response has oriented reflection covariance. -/
theorem coarseOperator_reflect_inner (ν : ℝ) (hν : 0 < ν)
    (h : Rect.Face U → ℝ) (P Q : Datum2) :
    inner ℝ (pairEquiv reflectDatumAxis P)
      (coarseOperator ν hν
        (Rect.streamOperator U (-reflectFaceHeight U h))
        (datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pairEquiv reflectDatumAxis Q)) =
    inner ℝ P
      (coarseOperator ν hν (Rect.streamOperator U h)
        (datumConstant U) (Rect.potZero U) (Rect.solZero U) Q) := by
  exact coarseOperator_pairEquiv_inner (reflectEdge U) reflectDatumAxis ν hν
    (Rect.streamOperator U h)
    (Rect.streamOperator U (-reflectFaceHeight U h))
    (datumConstant U) (datumConstant U)
    (Rect.potZero U) (Rect.potZero U) (Rect.solZero U) (Rect.solZero U)
    (inner_reflectEdge U) (reflectEdge_datumConstant U)
    (reflectEdge_mem_potZero_iff U) (reflectEdge_mem_solZero_iff U)
    (reflectEdge_streamOperator U h) P Q

end
end SquareIce.CelisoReflection.GridReflection
