import SquareIce.Components.CellSymmetry.ActualCelisoSymmetry

/-!
# Exact stream-sign symmetry of the finite-cell coarse matrix

For the datum reflection `J(p,q) = (p,-q)`, we prove
`A(-K) = J A(K) J` for the literal finite-cell variational problem.
The proof transports the minimizing fields and uses uniqueness; it does not
assume isotropy, a probability law, or any mixed-height cancellation.
-/

namespace SquareIce
namespace FiniteCell
namespace SignSymmetry

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- Reflect only the flux component of a field pair. -/
def fluxReflection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    PairSpace E ≃ₗ[ℝ] PairSpace E where
  toFun x := pair (WithLp.fst x) (-WithLp.snd x)
  invFun x := pair (WithLp.fst x) (-WithLp.snd x)
  left_inv x := by apply pair_ext <;> simp
  right_inv x := by apply pair_ext <;> simp
  map_add' x y := by apply pair_ext <;> simp [add_comm]
  map_smul' c x := by apply pair_ext <;> simp

omit [FiniteDimensional ℝ E] in
@[simp] lemma fluxReflection_apply [FiniteDimensional ℝ E] (x : PairSpace E) :
    fluxReflection E x = pair (WithLp.fst x) (-WithLp.snd x) := rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma fluxReflection_fst [FiniteDimensional ℝ E] (x : PairSpace E) :
    WithLp.fst (fluxReflection E x) = WithLp.fst x := rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma fluxReflection_snd [FiniteDimensional ℝ E] (x : PairSpace E) :
    WithLp.snd (fluxReflection E x) = -WithLp.snd x := rfl

omit [FiniteDimensional ℝ E] in
@[simp] lemma fluxReflection_fluxReflection [FiniteDimensional ℝ E] (x : PairSpace E) :
    fluxReflection E (fluxReflection E x) = x := by
  apply pair_ext <;> simp

omit [FiniteDimensional ℝ E] in
@[simp] lemma inner_fluxReflection [FiniteDimensional ℝ E] (x y : PairSpace E) :
    inner ℝ (fluxReflection E x) (fluxReflection E y) = inner ℝ x y := by
  change inner ℝ (WithLp.fst x) (WithLp.fst y) +
    inner ℝ (-WithLp.snd x) (-WithLp.snd y) = _
  simp only [inner_neg_left, inner_neg_right, neg_neg]
  rfl

lemma inner_fluxReflection_left (x y : PairSpace E) :
    inner ℝ (fluxReflection E x) y = inner ℝ x (fluxReflection E y) := by
  rw [← inner_fluxReflection x (fluxReflection E y), fluxReflection_fluxReflection]

@[simp] lemma fluxReflection_constantMap {E D : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    (c : D →ₗ[ℝ] E) (Q : PairSpace D) :
    fluxReflection E (constantMap c Q) = constantMap c (fluxReflection D Q) := by
  apply pair_ext <;> simp

omit [FiniteDimensional ℝ E] in
lemma fluxReflection_mem_pairSubspace [FiniteDimensional ℝ E] {U S : Submodule ℝ E}
    {x : PairSpace E} (hx : x ∈ pairSubspace U S) :
    fluxReflection E x ∈ pairSubspace U S := by
  exact ⟨hx.1, S.neg_mem hx.2⟩

lemma pairSubspace_fluxReflection_iff {U S : Submodule ℝ E} {x : PairSpace E} :
    fluxReflection E x ∈ pairSubspace U S ↔ x ∈ pairSubspace U S := by
  constructor
  · intro hx
    have := fluxReflection_mem_pairSubspace hx
    simpa only [fluxReflection_fluxReflection] using this
  · exact fluxReflection_mem_pairSubspace

omit [FiniteDimensional ℝ E] in
lemma residualTransform_neg_fluxReflection [FiniteDimensional ℝ E] (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (x : PairSpace E) :
    residualTransform ν hν (-K) (fluxReflection E x) =
      fluxReflection E (residualTransform ν hν K x) := by
  apply pair_ext
  · rfl
  · change Real.sqrt ν⁻¹ • (-WithLp.snd x - (-K) (WithLp.fst x)) =
      -(Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x)))
    simp only [LinearMap.neg_apply]
    module

omit [FiniteDimensional ℝ E] in
lemma streamEnergy_neg_fluxReflection [FiniteDimensional ℝ E] (ν : ℝ) (K : E →ₗ[ℝ] E)
    (x : PairSpace E) :
    streamEnergy ν (-K) (fluxReflection E x) = streamEnergy ν K x := by
  change ν * ‖WithLp.fst x‖ ^ 2 +
      ν⁻¹ * ‖-WithLp.snd x - (-K) (WithLp.fst x)‖ ^ 2 = _
  have heq : -WithLp.snd x - (-K) (WithLp.fst x) =
      -(WithLp.snd x - K (WithLp.fst x)) := by
    simp only [LinearMap.neg_apply]
    abel
  rw [heq, norm_neg]
  rfl

omit [FiniteDimensional ℝ D] in
/-- A field in the same affine class and with the same minimum energy is the
unique finite-cell minimizer. -/
lemma eq_primalMinimizer_of_mem_of_energy [FiniteDimensional ℝ D] (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (Q : PairSpace D) (X : PairSpace E)
    (hX : constantMap c Q - X ∈ pairSubspace U S)
    (henergy : streamEnergy ν K X =
      streamEnergy ν K (primalMinimizer ν hν K c U S Q)) :
    X = primalMinimizer ν hν K c U S Q := by
  have hv : X - constantMap c Q ∈ pairSubspace U S := by
    have hn := (pairSubspace U S).neg_mem hX
    convert hn using 1; abel
  have heq : ‖residualTransform ν hν K X‖ ^ 2 =
      ‖residualTransform ν hν K
        (primalMinimizer ν hν K c U S Q)‖ ^ 2 := by
    rw [norm_residualTransform_sq, norm_residualTransform_sq]
    exact henergy
  have hu := transportedMinimizer_unique (residualTransform ν hν K)
    (pairSubspace U S) (constantMap c Q) (X - constantMap c Q) hv (by
      simpa only [add_sub_cancel, primalMinimizer] using heq)
  simpa only [add_sub_cancel, primalMinimizer] using hu

/-- The minimizing field for `-K` at reflected datum is the reflection of the
minimizing field for `K`. -/
lemma primalMinimizer_neg_fluxReflection (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (Q : PairSpace D) :
    primalMinimizer ν hν (-K) c U S (fluxReflection D Q) =
      fluxReflection E (primalMinimizer ν hν K c U S Q) := by
  let M := primalMinimizer ν hν K c U S Q
  let N := primalMinimizer ν hν (-K) c U S (fluxReflection D Q)
  have hM : constantMap c Q - M ∈ pairSubspace U S :=
    constant_sub_primalMinimizer_mem ν hν K c U S Q
  have hN : constantMap c (fluxReflection D Q) - N ∈ pairSubspace U S :=
    constant_sub_primalMinimizer_mem ν hν (-K) c U S (fluxReflection D Q)
  have hMcand : constantMap c (fluxReflection D Q) - fluxReflection E M ∈
      pairSubspace U S := by
    rw [← fluxReflection_constantMap, ← map_sub]
    exact fluxReflection_mem_pairSubspace hM
  have hNcand : constantMap c Q - fluxReflection E N ∈ pairSubspace U S := by
    have h := fluxReflection_mem_pairSubspace hN
    rw [map_sub, fluxReflection_constantMap, fluxReflection_fluxReflection] at h
    exact h
  have hMN : streamEnergy ν (-K) N ≤ streamEnergy ν K M := by
    have h := primalMinimizer_energy_le ν hν (-K) c U S (fluxReflection D Q)
      (fluxReflection E M - constantMap c (fluxReflection D Q)) (by
        have hn := (pairSubspace U S).neg_mem hMcand
        convert hn using 1; abel)
    have hX : constantMap c (fluxReflection D Q) +
        (fluxReflection E M - constantMap c (fluxReflection D Q)) =
        fluxReflection E M := by abel
    rw [hX, streamEnergy_neg_fluxReflection] at h
    exact h
  have hNM : streamEnergy ν K M ≤ streamEnergy ν (-K) N := by
    have h := primalMinimizer_energy_le ν hν K c U S Q
      (fluxReflection E N - constantMap c Q) (by
        have hn := (pairSubspace U S).neg_mem hNcand
        convert hn using 1; abel)
    have hX : constantMap c Q + (fluxReflection E N - constantMap c Q) =
        fluxReflection E N := by abel
    rw [hX] at h
    calc
      streamEnergy ν K M ≤ streamEnergy ν K (fluxReflection E N) := h
      _ = streamEnergy ν (-K) N := by
        have hh := streamEnergy_neg_fluxReflection ν (-K) N
        simpa only [neg_neg] using hh
  symm
  apply eq_primalMinimizer_of_mem_of_energy ν hν (-K) c U S
    (fluxReflection D Q) (fluxReflection E M) hMcand
  rw [streamEnergy_neg_fluxReflection]
  exact le_antisymm hNM hMN

/-- Exact bilinear covariance of the coarse operator. -/
lemma coarseOperator_neg_fluxReflection_inner (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (P Q : PairSpace D) :
    inner ℝ P (coarseOperator ν hν (-K) c U S (fluxReflection D Q)) =
      inner ℝ (fluxReflection D P) (coarseOperator ν hν K c U S Q) := by
  have hmP := primalMinimizer_neg_fluxReflection ν hν K c U S (fluxReflection D P)
  simp only [fluxReflection_fluxReflection] at hmP
  have hmQ := primalMinimizer_neg_fluxReflection ν hν K c U S Q
  calc
    inner ℝ P (coarseOperator ν hν (-K) c U S (fluxReflection D Q)) =
        inner ℝ
          (residualTransform ν hν (-K)
            (primalMinimizer ν hν (-K) c U S P))
          (residualTransform ν hν (-K)
            (primalMinimizer ν hν (-K) c U S (fluxReflection D Q))) := by
      rw [coarseOperator_inner, inner_cellOperator]
    _ = inner ℝ
          (residualTransform ν hν (-K)
            (fluxReflection E (primalMinimizer ν hν K c U S (fluxReflection D P))))
          (residualTransform ν hν (-K)
            (fluxReflection E (primalMinimizer ν hν K c U S Q))) := by rw [hmP, hmQ]
    _ = inner ℝ
          (fluxReflection E (residualTransform ν hν K
            (primalMinimizer ν hν K c U S (fluxReflection D P))))
          (fluxReflection E (residualTransform ν hν K
            (primalMinimizer ν hν K c U S Q))) := by
      rw [residualTransform_neg_fluxReflection, residualTransform_neg_fluxReflection]
    _ = inner ℝ
          (residualTransform ν hν K
            (primalMinimizer ν hν K c U S (fluxReflection D P)))
          (residualTransform ν hν K (primalMinimizer ν hν K c U S Q)) :=
      inner_fluxReflection _ _
    _ = inner ℝ (fluxReflection D P) (coarseOperator ν hν K c U S Q) := by
      rw [coarseOperator_inner, inner_cellOperator]

/-- Unrefined form `A(-K)=J A(K)J`, entry by entry. -/
lemma coarseOperator_neg_inner (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (P Q : PairSpace D) :
    inner ℝ P (coarseOperator ν hν (-K) c U S Q) =
      inner ℝ (fluxReflection D P)
        (coarseOperator ν hν K c U S (fluxReflection D Q)) := by
  simpa only [fluxReflection_fluxReflection] using
    coarseOperator_neg_fluxReflection_inner ν hν K c U S P (fluxReflection D Q)

/-- Operator form of the exact sign covariance. -/
lemma coarseOperator_neg (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    coarseOperator ν hν (-K) c U S =
      (fluxReflection D).toLinearMap.comp
        ((coarseOperator ν hν K c U S).comp (fluxReflection D).toLinearMap) := by
  apply LinearMap.ext
  intro Q
  apply ext_inner_left ℝ
  intro P
  change inner ℝ P (coarseOperator ν hν (-K) c U S Q) =
    inner ℝ P (fluxReflection D
      (coarseOperator ν hν K c U S (fluxReflection D Q)))
  rw [← inner_fluxReflection_left]
  exact coarseOperator_neg_inner ν hν K c U S P Q

/-- Potential/potential and flux/flux entries are even in `K`; every
potential/flux entry is odd. -/
lemma coarseOperator_neg_pp (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (p p' : D) :
    inner ℝ (pair p 0) (coarseOperator ν hν (-K) c U S (pair p' 0)) =
      inner ℝ (pair p 0) (coarseOperator ν hν K c U S (pair p' 0)) := by
  simpa only [fluxReflection_apply, withLp_fst_pair, withLp_snd_pair, neg_zero] using
    coarseOperator_neg_inner ν hν K c U S (pair p 0) (pair p' 0)

omit [FiniteDimensional ℝ E] in
@[simp] lemma pair_zero_neg [FiniteDimensional ℝ E] (q : E) : pair (0 : E) (-q) = -pair 0 q := by
  apply pair_ext <;> simp

lemma coarseOperator_neg_qq (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (q q' : D) :
    inner ℝ (pair 0 q) (coarseOperator ν hν (-K) c U S (pair 0 q')) =
      inner ℝ (pair 0 q) (coarseOperator ν hν K c U S (pair 0 q')) := by
  rw [coarseOperator_neg_inner]
  change inner ℝ (pair 0 (-q))
    (coarseOperator ν hν K c U S (pair 0 (-q'))) = _
  rw [pair_zero_neg, pair_zero_neg, inner_neg_left, map_neg, inner_neg_right, neg_neg]

lemma coarseOperator_neg_qp (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (q : D) (p : D) :
    inner ℝ (pair 0 q) (coarseOperator ν hν (-K) c U S (pair p 0)) =
      -inner ℝ (pair 0 q) (coarseOperator ν hν K c U S (pair p 0)) := by
  rw [coarseOperator_neg_inner]
  simp only [fluxReflection_apply, withLp_fst_pair, withLp_snd_pair, neg_zero]
  rw [pair_zero_neg, inner_neg_left]

lemma coarseOperator_neg_pq (ν : ℝ) (hν : 0 < ν)
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    (p : D) (q : D) :
    inner ℝ (pair p 0) (coarseOperator ν hν (-K) c U S (pair 0 q)) =
      -inner ℝ (pair p 0) (coarseOperator ν hν K c U S (pair 0 q)) := by
  rw [coarseOperator_neg_inner]
  simp only [fluxReflection_apply, withLp_fst_pair, withLp_snd_pair, neg_zero]
  rw [pair_zero_neg, map_neg, inner_neg_right]

namespace Grid

open SquareIce.CellGrid

variable (U : Rect)

/-- The actual Riesz stream operator is linear, in particular odd, in its
face height. -/
lemma streamForm_neg (h : Rect.Face U → ℝ) (F H : Rect.EdgeField U) :
    Rect.streamForm U (-h) F H = -Rect.streamForm U h F H := by
  unfold Rect.streamForm
  have hp : ∀ x : Rect.Face U,
      (-h) x * (Rect.faceA U F x * Rect.faceB U H x -
        Rect.faceB U F x * Rect.faceA U H x) =
      -(h x * (Rect.faceA U F x * Rect.faceB U H x -
        Rect.faceB U F x * Rect.faceA U H x)) := by
    intro x
    simp only [Pi.neg_apply]
    ring
  simp_rw [hp]
  rw [Finset.sum_neg_distrib]
  ring

lemma streamOperator_neg (h : Rect.Face U → ℝ) :
    Rect.streamOperator U (-h) = -Rect.streamOperator U h := by
  apply LinearMap.ext
  intro F
  apply ext_inner_left ℝ
  intro H
  rw [Rect.streamOperator_inner, LinearMap.neg_apply, inner_neg_right,
    Rect.streamOperator_inner, streamForm_neg]

/-- Literal-grid mixed block: replacing the face height by its negative
negates the potential/flux response. -/
lemma coarseOperator_streamNeg_qp (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair 0 q)
      (coarseOperator ν hν (Rect.streamOperator U (-h)) (Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair p 0)) =
    -inner ℝ (pair 0 q)
      (coarseOperator ν hν (Rect.streamOperator U h) (Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair p 0)) := by
  rw [streamOperator_neg]
  exact coarseOperator_neg_qp ν hν (Rect.streamOperator U h)
    (Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U) q p

/-- Literal-grid flux/potential block, with the same exact sign. -/
lemma coarseOperator_streamNeg_pq (h : Rect.Face U → ℝ)
    (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (pair p 0)
      (coarseOperator ν hν (Rect.streamOperator U (-h)) (Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair 0 q)) =
    -inner ℝ (pair p 0)
      (coarseOperator ν hν (Rect.streamOperator U h) (Grid.datumConstant U)
        (Rect.potZero U) (Rect.solZero U) (pair 0 q)) := by
  rw [streamOperator_neg]
  exact coarseOperator_neg_pq ν hν (Rect.streamOperator U h)
    (Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U) p q

end Grid

end
end SignSymmetry
end FiniteCell
end SquareIce


namespace SquareIce
namespace CelisoSignSymmetry

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory
open InfiniteVolume ComponentBandBridge
open InfiniteVolume.StationaryCellTrial
open FiniteCell
open SquareIce.CellGrid

noncomputable section

/-- Odd-observable integration against an arbitrary invariant involutive
measurable equivalence.  No integrability or probability hypothesis is needed
for the algebraic cancellation of Bochner integrals. -/
lemma integral_eq_zero_of_sign {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (e : α ≃ᵐ α)
    (he : MeasurePreserving e μ μ) (f : α → ℝ)
    (hf : ∀ a, f (e a) = -f a) : ∫ a, f a ∂μ = 0 := by
  have hcomp : ∫ a, f (e a) ∂μ = ∫ a, f a ∂μ :=
    MeasurePreserving.integral_comp' (f := e) he f
  have hodd : ∫ a, f (e a) ∂μ = -∫ a, f a ∂μ := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact ae_of_all _ hf
  have hz := hcomp.symm.trans hodd
  linarith

/-- Actual local face data of a same-scale component band.  This definition
uses `B.value` directly: it does not need a global finite-range realization. -/
def bandCellFaceData {ι : Type*} (B : ActualBandData ι) (U : Rect)
    (θ : GridOffset U) (x : Lattice) (ω : Environment) : Rect.Face U → ℝ :=
  cellFaceData U θ x (fun y => B.value y ω)

@[simp] lemma bandCellFaceData_reverse {ι : Type*} (B : ActualBandData ι)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    bandCellFaceData B U θ x (SquareIce.reverse ω) =
      -bandCellFaceData B U θ x ω := by
  funext f
  change B.value _ (SquareIce.reverse ω) = -B.value _ ω
  exact B.value_reverse _ ω

/-- Reversal on the environment, leaving the independent grid offset fixed. -/
def jointReverseEquiv (U : Rect) :
    (Environment × GridOffset U) ≃ᵐ (Environment × GridOffset U) where
  toFun a := (SquareIce.reverse a.1, a.2)
  invFun a := (SquareIce.reverse a.1, a.2)
  left_inv a := by
    apply Prod.ext
    · exact SquareIce.reverse_reverse a.1
    · rfl
  right_inv a := by
    apply Prod.ext
    · exact SquareIce.reverse_reverse a.1
    · rfl
  measurable_toFun :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd
  measurable_invFun :=
    (InfiniteVolume.measurable_reverse.comp measurable_fst).prodMk measurable_snd

lemma measurePreserving_jointReverse (D : StationaryModel) (U : Rect)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π) :
    MeasurePreserving (jointReverseEquiv U) (jointLaw D U) (jointLaw D U) := by
  let : IsProbabilityMeasure (offsetLaw U) := by
    unfold offsetLaw
    infer_instance
  change MeasurePreserving (Prod.map SquareIce.reverse id)
    (D.π.prod (offsetLaw U)) (D.π.prod (offsetLaw U))
  exact hrev.prod (MeasurePreserving.id _)

/-- Exact vanishing of an actual-band potential/flux response moment at any
cell and offset, under any reversal-invariant environment law. -/
theorem integral_bandCell_qp_reverse_eq_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair 0 q)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p 0)) ∂μ = 0 := by
  apply integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl,
    bandCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp]

/-- The opposite mixed block of the actual-band coarse matrix also vanishes. -/
theorem integral_bandCell_pq_reverse_eq_zero {ι : Type*} (B : ActualBandData ι)
    {μ : Measure Environment}
    (hrev : MeasurePreserving SquareIce.reverse μ μ)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair p 0)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair 0 q)) ∂μ = 0 := by
  apply integral_eq_zero_of_sign InfiniteVolume.reverseEquiv hrev
  intro ω
  rw [show InfiniteVolume.reverseEquiv ω = SquareIce.reverse ω from rfl,
    bandCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_pq]

/-- The same two cancellations on the actual finite torus laws, without a
Gibbs or full-plane uniqueness assertion. -/
theorem integral_bandCell_qp_reverse_eq_zero_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair 0 q)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p 0)) ∂TorusLimit.finiteVolumeMeasure n = 0 :=
  integral_bandCell_qp_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) U ν hν θ x q p

theorem integral_bandCell_pq_reverse_eq_zero_finiteVolume {ι : Type*}
    (B : ActualBandData ι) (n : ℕ) [NeZero n]
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair p 0)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair 0 q)) ∂TorusLimit.finiteVolumeMeasure n = 0 :=
  integral_bandCell_pq_reverse_eq_zero B
    (CelisoSymmetry.measurePreserving_reverse_finiteVolume n) U ν hν θ x p q

/-- Offset-averaged actual-band mixed blocks.  Only environment reversal is
required; the offset law is unchanged. -/
theorem integral_joint_bandCell_qp_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) (D : StationaryModel)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    ∫ a, inner ℝ (pair 0 q)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U a.2 x a.1))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p 0)) ∂jointLaw D U = 0 := by
  apply integral_eq_zero_of_sign (jointReverseEquiv U)
    (measurePreserving_jointReverse D U hrev)
  rintro ⟨ω, θ⟩
  rw [show jointReverseEquiv U (ω, θ) = (SquareIce.reverse ω, θ) from rfl,
    bandCellFaceData_reverse,
    FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp]

/-- Literal `fieldCellFaceData … a 0` mixed-block cancellation.  The local
sign covariance is the only non-variational premise; no full `celiso` scalar
form, reflection covariance, or independence assertion is included. -/
theorem integral_fieldCell_qp_reverse_eq_zero
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (q p : EuclideanSpace ℝ (Fin 2))
    (hsign : ∀ a, fieldCellFaceData G U (jointReverseEquiv U a) 0 =
      -fieldCellFaceData G U a 0) :
    ∫ a, inner ℝ (pair 0 q)
      (coarseOperator ν hν
        (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p 0)) ∂jointLaw D U = 0 := by
  apply integral_eq_zero_of_sign (jointReverseEquiv U)
    (measurePreserving_jointReverse D U hrev)
  intro a
  rw [hsign, FiniteCell.SignSymmetry.Grid.coarseOperator_streamNeg_qp]

/-- A global realization, when available, discharges the preceding local sign
covariance from the proved actual-band reversal identity. -/
lemma fieldCellFaceData_reverse_of_realization {ι : Type*} {B : ActualBandData ι}
    (R : SameScaleFiniteRangeRealization B)
    (U : Rect) (θ : GridOffset U) (x : Lattice) (ω : Environment) :
    fieldCellFaceData R.field U (SquareIce.reverse ω, θ) x =
      -fieldCellFaceData R.field U (ω, θ) x := by
  funext f
  change R.field.data.toFun (SquareIce.reverse ω) _ =
    -R.field.data.toFun ω _
  rw [R.value_eq, R.value_eq]
  exact B.value_reverse _ ω

end
end CelisoSignSymmetry
end SquareIce


namespace SquareIce
namespace CelisoSignSymmetry

open scoped BigOperators ENNReal InnerProductSpace
open MeasureTheory ProbabilityTheory
open InfiniteVolume ComponentBandBridge
open InfiniteVolume.StationaryCellTrial
open FiniteCell
open SquareIce.CellGrid

noncomputable section

/-- Actual-band cancellation at every weak cluster point of the unconditioned
finite-torus sequence. -/
theorem integral_bandCell_qp_reverse_eq_zero_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop (nhds π))
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (q p : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair 0 q)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair p 0)) ∂(π : Measure Environment) = 0 :=
  integral_bandCell_qp_reverse_eq_zero B
    (TorusLimit.measurePreserving_reverse_of_torus_cluster hlim) U ν hν θ x q p

theorem integral_bandCell_pq_reverse_eq_zero_of_torus_cluster {ι : Type*}
    (B : ActualBandData ι) {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Filter.Tendsto (TorusLimit.torusProbability ∘ φ) Filter.atTop (nhds π))
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (θ : GridOffset U) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, inner ℝ (pair p 0)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U θ x ω))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair 0 q)) ∂(π : Measure Environment) = 0 :=
  integral_bandCell_pq_reverse_eq_zero B
    (TorusLimit.measurePreserving_reverse_of_torus_cluster hlim) U ν hν θ x p q

/-- The offset-averaged opposite mixed block follows from self-adjointness and
the proved `qp` cancellation; no additional symmetry is assumed. -/
theorem integral_joint_bandCell_pq_reverse_eq_zero {ι : Type*}
    (B : ActualBandData ι) (D : StationaryModel)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (x : Lattice)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    ∫ a, inner ℝ (pair p 0)
      (coarseOperator ν hν
        (Rect.streamOperator U (bandCellFaceData B U a.2 x a.1))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair 0 q)) ∂jointLaw D U = 0 := by
  calc
    _ = ∫ a, inner ℝ (pair 0 q)
        (coarseOperator ν hν
          (Rect.streamOperator U (bandCellFaceData B U a.2 x a.1))
          (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (pair p 0)) ∂jointLaw D U := by
      apply integral_congr_ae
      filter_upwards [] with a
      simpa only [real_inner_comm] using
        (FiniteCell.Response.coarseOperator_isSymmetric ν hν
          (Rect.streamOperator U (bandCellFaceData B U a.2 x a.1))
          (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (pair 0 q) (pair p 0))
    _ = 0 := integral_joint_bandCell_qp_reverse_eq_zero B D hrev U ν hν x q p

/-- Opposite mixed block for the literal area-uniform cell data. -/
theorem integral_fieldCell_pq_reverse_eq_zero
    (D : StationaryModel) (G : FiniteRangeFaceField)
    (hrev : MeasurePreserving SquareIce.reverse D.π D.π)
    (U : Rect) (ν : ℝ) (hν : 0 < ν)
    (p q : EuclideanSpace ℝ (Fin 2))
    (hsign : ∀ a, fieldCellFaceData G U (jointReverseEquiv U a) 0 =
      -fieldCellFaceData G U a 0) :
    ∫ a, inner ℝ (pair p 0)
      (coarseOperator ν hν
        (Rect.streamOperator U (fieldCellFaceData G U a 0))
        (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
        (pair 0 q)) ∂jointLaw D U = 0 := by
  calc
    _ = ∫ a, inner ℝ (pair 0 q)
        (coarseOperator ν hν
          (Rect.streamOperator U (fieldCellFaceData G U a 0))
          (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (pair p 0)) ∂jointLaw D U := by
      apply integral_congr_ae
      filter_upwards [] with a
      simpa only [real_inner_comm] using
        (FiniteCell.Response.coarseOperator_isSymmetric ν hν
          (Rect.streamOperator U (fieldCellFaceData G U a 0))
          (FiniteCell.Grid.datumConstant U) (Rect.potZero U) (Rect.solZero U)
          (pair 0 q) (pair p 0))
    _ = 0 := integral_fieldCell_qp_reverse_eq_zero D G hrev U ν hν q p hsign

end
end CelisoSignSymmetry
end SquareIce
