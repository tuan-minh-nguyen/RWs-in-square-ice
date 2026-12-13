import SquareIce.Analysis.FiniteCell.GridReflection

/-!
# Oriented transposition of a literal weighted square cell

Transposition exchanges the two positive-bond families.  The exact oriented
face stream is `h ↦ -h ∘ Prod.swap`; the minus sign is the orientation of the
two-dimensional stream, not an artificial sign average.  The cell variation
spaces and normalized boundary weights are preserved exactly.
-/

open scoped BigOperators InnerProductSpace

namespace SquareIce.CelisoReflection.GridTranspose

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open FiniteCell.CelisoCorner

noncomputable section

/-- A literal nondegenerate square cell. -/
def squareRect (N : ℕ) (hN : 0 < N) : Rect where
  m := N
  n := N
  hm := hN
  hn := hN

variable {N : ℕ} (hN : 0 < N)
local notation "SQ" => squareRect N hN

/-- Transposition of a face index. -/
def transposeFace (x : Rect.Face SQ) : Rect.Face SQ := (x.2, x.1)

/-- Transposition of a vertex index. -/
def transposeVertex (x : Rect.Vertex SQ) : Rect.Vertex SQ := (x.2, x.1)

def transposeFaceEquiv : Rect.Face SQ ≃ Rect.Face SQ where
  toFun := transposeFace hN
  invFun := transposeFace hN
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

/-- Pull back a face stream along transposition (without its orientation sign). -/
def transposeFaceHeight (h : Rect.Face SQ → ℝ) : Rect.Face SQ → ℝ :=
  fun x => h (transposeFace hN x)

/-- Pull back a vertex function along transposition. -/
def transposeVertexFunction (f : Rect.Vertex SQ → ℝ) : Rect.Vertex SQ → ℝ :=
  fun x => f (transposeVertex hN x)

/-- The un-oriented positive-bond index transposition. -/
def transposeEdgeIndex : Rect.Edge SQ ≃ Rect.Edge SQ where
  toFun
    | Sum.inl e => Sum.inr (e.2, e.1)
    | Sum.inr e => Sum.inl (e.2, e.1)
  invFun
    | Sum.inl e => Sum.inr (e.2, e.1)
    | Sum.inr e => Sum.inl (e.2, e.1)
  left_inv e := by cases e <;> rfl
  right_inv e := by cases e <;> rfl

/-- Oriented transposition on one-forms: swap axes, with no sign. -/
def transposeEdgeFunction (F : Rect.EdgeField SQ) : Rect.EdgeField SQ
  | Sum.inl e => F (Sum.inr (e.2, e.1))
  | Sum.inr e => F (Sum.inl (e.2, e.1))

/-- The oriented transposition as a linear involution. -/
def transposeEdge : Rect.EdgeField SQ ≃ₗ[ℝ] Rect.EdgeField SQ where
  toFun := transposeEdgeFunction hN
  invFun := transposeEdgeFunction hN
  left_inv F := by funext e; cases e <;> rfl
  right_inv F := by funext e; cases e <;> rfl
  map_add' F G := by
    funext e
    cases e <;> simp [transposeEdgeFunction, Rect.edgeField_add_apply]
  map_smul' c F := by
    funext e
    cases e <;> simp [transposeEdgeFunction, Rect.edgeField_smul_apply]

@[simp] lemma transposeEdge_apply (F : Rect.EdgeField SQ) :
    transposeEdge hN F = transposeEdgeFunction hN F := rfl

@[simp] lemma transposeEdge_symm_apply (F : Rect.EdgeField SQ) :
    (transposeEdge hN).symm F = transposeEdge hN F := rfl

lemma transposeEdge_involutive (F : Rect.EdgeField SQ) :
    transposeEdge hN (transposeEdge hN F) = F := (transposeEdge hN).left_inv F

@[simp] lemma transposeEdgeIndex_involutive (e : Rect.Edge SQ) :
    transposeEdgeIndex hN (transposeEdgeIndex hN e) = e :=
  (transposeEdgeIndex hN).left_inv e

@[simp] lemma edgeWeight_transposeEdgeIndex (e : Rect.Edge SQ) :
    Rect.edgeWeight SQ (transposeEdgeIndex hN e) = Rect.edgeWeight SQ e := by
  cases e <;> rfl

/-- The exact normalized weighted edge pairing is invariant. -/
lemma inner_transposeEdge (F G : Rect.EdgeField SQ) :
    inner ℝ (transposeEdge hN F) (transposeEdge hN G) = inner ℝ F G := by
  rw [Rect.inner_eq_edgeInner, Rect.inner_eq_edgeInner]
  unfold Rect.edgeInner
  congr 1
  apply Fintype.sum_equiv (transposeEdgeIndex hN)
  intro e
  rw [edgeWeight_transposeEdgeIndex]
  cases e <;> rfl

lemma inner_transposeEdge_right (F G : Rect.EdgeField SQ) :
    inner ℝ F (transposeEdge hN G) = inner ℝ (transposeEdge hN F) G := by
  calc
    inner ℝ F (transposeEdge hN G) = inner ℝ (transposeEdge hN F)
        (transposeEdge hN (transposeEdge hN G)) := (inner_transposeEdge hN F _).symm
    _ = inner ℝ (transposeEdge hN F) G := by rw [transposeEdge_involutive]

@[simp] lemma faceA_transposeEdge (F : Rect.EdgeField SQ) (x : Rect.Face SQ) :
    Rect.faceA SQ (transposeEdge hN F) x = Rect.faceB SQ F (transposeFace hN x) := by
  rcases x with ⟨i, j⟩
  simp [Rect.faceA, Rect.faceB, transposeFace, transposeEdgeFunction]
  rfl

@[simp] lemma faceB_transposeEdge (F : Rect.EdgeField SQ) (x : Rect.Face SQ) :
    Rect.faceB SQ (transposeEdge hN F) x = Rect.faceA SQ F (transposeFace hN x) := by
  rcases x with ⟨i, j⟩
  simp [Rect.faceA, Rect.faceB, transposeFace, transposeEdgeFunction]
  rfl

/-- Exact covariance of the oriented stream form. -/
lemma streamForm_transpose (h : Rect.Face SQ → ℝ) (F G : Rect.EdgeField SQ) :
    Rect.streamForm SQ h (transposeEdge hN F) (transposeEdge hN G) =
      Rect.streamForm SQ (-transposeFaceHeight hN h) F G := by
  unfold Rect.streamForm
  congr 1
  apply Fintype.sum_equiv (transposeFaceEquiv hN)
  intro x
  simp only [faceA_transposeEdge, faceB_transposeEdge, transposeFaceEquiv,
    Equiv.coe_fn_mk, transposeFaceHeight, Pi.neg_apply, transposeFace]
  ring

/-- `T K_h = K_{-h∘swap} T` for the literal Riesz stream operator. -/
lemma transposeEdge_streamOperator (h : Rect.Face SQ → ℝ)
    (F : Rect.EdgeField SQ) :
    transposeEdge hN (Rect.streamOperator SQ h F) =
      Rect.streamOperator SQ (-transposeFaceHeight hN h) (transposeEdge hN F) := by
  apply ext_inner_left ℝ
  intro H
  rw [inner_transposeEdge_right, Rect.streamOperator_inner,
    Rect.streamOperator_inner]
  calc
    Rect.streamForm SQ h (transposeEdge hN H) F =
        -Rect.streamForm SQ h F (transposeEdge hN H) := Rect.streamForm_skew _ _ _ _
    _ = -Rect.streamForm SQ (-transposeFaceHeight hN h) (transposeEdge hN F) H := by
      rw [show Rect.streamForm SQ h F (transposeEdge hN H) =
        Rect.streamForm SQ (-transposeFaceHeight hN h) (transposeEdge hN F) H by
          simpa only [transposeEdge_involutive] using
            streamForm_transpose hN h (transposeEdge hN F) H]
    _ = Rect.streamForm SQ (-transposeFaceHeight hN h) H (transposeEdge hN F) :=
      (Rect.streamForm_skew _ _ _ _).symm

/-- Transposition identifies forward gradients with forward gradients. -/
lemma transposeEdge_gradient (f : Rect.Vertex SQ → ℝ) :
    transposeEdge hN (Rect.gradient SQ f) =
      Rect.gradient SQ (transposeVertexFunction hN f) := by
  funext e
  cases e with
  | inl e => rcases e with ⟨i, j⟩; rfl
  | inr e => rcases e with ⟨i, j⟩; rfl

@[simp] lemma onBoundary_transposeVertex (x : Rect.Vertex SQ) :
    Rect.onBoundary SQ (transposeVertex hN x) ↔ Rect.onBoundary SQ x := by
  rcases x with ⟨i, j⟩
  simp only [Rect.onBoundary, transposeVertex, squareRect]
  tauto

lemma transposeEdge_mem_potZero (F : Rect.EdgeField SQ)
    (hF : F ∈ Rect.potZero SQ) : transposeEdge hN F ∈ Rect.potZero SQ := by
  obtain ⟨u, rfl⟩ := hF
  change transposeEdge hN (Rect.gradient SQ u.1) ∈ Rect.potZero SQ
  rw [transposeEdge_gradient]
  refine ⟨⟨transposeVertexFunction hN u.1, ?_⟩, rfl⟩
  intro x hx
  exact u.2 _ ((onBoundary_transposeVertex hN x).mpr hx)

lemma transposeEdge_mem_potZero_iff (F : Rect.EdgeField SQ) :
    transposeEdge hN F ∈ Rect.potZero SQ ↔ F ∈ Rect.potZero SQ := by
  constructor
  · intro h
    have h' := transposeEdge_mem_potZero hN (transposeEdge hN F) h
    simpa only [transposeEdge_involutive] using h'
  · exact transposeEdge_mem_potZero hN F

lemma transposeEdge_mem_solZero (F : Rect.EdgeField SQ)
    (hF : F ∈ Rect.solZero SQ) : transposeEdge hN F ∈ Rect.solZero SQ := by
  rw [Rect.solZero, Submodule.mem_orthogonal'] at hF ⊢
  intro G hG
  obtain ⟨f, rfl⟩ := hG
  rw [real_inner_comm, inner_transposeEdge_right, transposeEdge_gradient,
    real_inner_comm]
  exact hF _ ⟨transposeVertexFunction hN f, rfl⟩

lemma transposeEdge_mem_solZero_iff (F : Rect.EdgeField SQ) :
    transposeEdge hN F ∈ Rect.solZero SQ ↔ F ∈ Rect.solZero SQ := by
  constructor
  · intro h
    have h' := transposeEdge_mem_solZero hN (transposeEdge hN F) h
    simpa only [transposeEdge_involutive] using h'
  · exact transposeEdge_mem_solZero hN F

/-- Swap the two datum axes. -/
def transposeDatumAxis : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun p := WithLp.toLp 2 ![p.ofLp 1, p.ofLp 0]
  invFun p := WithLp.toLp 2 ![p.ofLp 1, p.ofLp 0]
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp
  right_inv p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp
  map_smul' c p := by
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp

@[simp] lemma transposeDatumAxis_zero (p : EuclideanSpace ℝ (Fin 2)) :
    (transposeDatumAxis p).ofLp 0 = p.ofLp 1 := rfl
@[simp] lemma transposeDatumAxis_one (p : EuclideanSpace ℝ (Fin 2)) :
    (transposeDatumAxis p).ofLp 1 = p.ofLp 0 := rfl

lemma transposeEdge_datumConstant (d : EuclideanSpace ℝ (Fin 2)) :
    transposeEdge hN (datumConstant SQ d) = datumConstant SQ (transposeDatumAxis d) := by
  funext e
  cases e <;> rfl

/-- Every entry of the actual weighted coarse response has oriented
transposition covariance on a literal square cell. -/
theorem coarseOperator_transpose_inner (ν : ℝ) (hν : 0 < ν)
    (h : Rect.Face SQ → ℝ) (P Q : Datum2) :
    inner ℝ (pairEquiv transposeDatumAxis P)
      (coarseOperator ν hν
        (Rect.streamOperator SQ (-transposeFaceHeight hN h))
        (datumConstant SQ) (Rect.potZero SQ) (Rect.solZero SQ)
        (pairEquiv transposeDatumAxis Q)) =
    inner ℝ P
      (coarseOperator ν hν (Rect.streamOperator SQ h)
        (datumConstant SQ) (Rect.potZero SQ) (Rect.solZero SQ) Q) := by
  exact coarseOperator_pairEquiv_inner (transposeEdge hN) transposeDatumAxis ν hν
    (Rect.streamOperator SQ h)
    (Rect.streamOperator SQ (-transposeFaceHeight hN h))
    (datumConstant SQ) (datumConstant SQ)
    (Rect.potZero SQ) (Rect.potZero SQ) (Rect.solZero SQ) (Rect.solZero SQ)
    (inner_transposeEdge hN) (transposeEdge_datumConstant hN)
    (transposeEdge_mem_potZero_iff hN) (transposeEdge_mem_solZero_iff hN)
    (transposeEdge_streamOperator hN h) P Q

end
end SquareIce.CelisoReflection.GridTranspose
