import SquareIce.Analysis.O3CelwideSmoothCutoffClient

/-!
# Sharp scalar-wide energy replacement

The weighted cell energy is the squared norm of the native residual transform.
This file proves the replacement calculation used after the stationary
comparison: the field defect and the change-of-stream defect are kept separate,
and the error is obtained from the triangle inequality without a factor-two
Young estimate. No mass-zero projection, covariance identity or numerical
scale bound is assumed.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideEnergyReplacement

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.FiniteCell
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideSmoothCutoffClient

noncomputable section

/-- The native weighted defect incurred by replacing `(F₀,J₀)` by `(F,J)`
without changing the stream operator. -/
def fieldReplacementDefect (U : Rect) (s : ℝ)
    (K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) : ℝ :=
  s * ‖F - F₀‖ ^ 2 + s⁻¹ * ‖(J - J₀) - K (F - F₀)‖ ^ 2

/-- The native weighted defect incurred by changing `K₀` to `K`, evaluated on
the actual comparison field `F`. -/
def streamReplacementDefect (U : Rect) (s : ℝ)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) (F : EdgeField U) : ℝ :=
  s⁻¹ * ‖(K - K₀) F‖ ^ 2

/-- The scaled pair whose squared norm is exactly `fieldReplacementDefect`. -/
def fieldDefectPair (U : Rect) (s : ℝ)
    (K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) : PairSpace (EdgeField U) :=
  FiniteCell.pair (Real.sqrt s • (F - F₀))
    (Real.sqrt s⁻¹ • ((J - J₀) - K (F - F₀)))

/-- The scaled pair whose squared norm is exactly `streamReplacementDefect`. -/
def streamDefectPair (U : Rect) (s : ℝ)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) (F : EdgeField U) :
    PairSpace (EdgeField U) :=
  FiniteCell.pair 0 (-Real.sqrt s⁻¹ • ((K - K₀) F))

@[simp] lemma norm_fieldDefectPair_sq (U : Rect) {s : ℝ} (hs : 0 < s)
    (K : EdgeField U →ₗ[ℝ] EdgeField U) (F₀ J₀ F J : EdgeField U) :
    ‖fieldDefectPair U s K F₀ J₀ F J‖ ^ 2 =
      fieldReplacementDefect U s K F₀ J₀ F J := by
  rw [fieldDefectPair, FiniteCell.norm_pair_sq]
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hs.le, Real.sq_sqrt (inv_nonneg.mpr hs.le)]
  rfl

@[simp] lemma norm_streamDefectPair_sq (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) (F : EdgeField U) :
    ‖streamDefectPair U s K₀ K F‖ ^ 2 = streamReplacementDefect U s K₀ K F := by
  rw [streamDefectPair, FiniteCell.norm_pair_sq]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt (inv_nonneg.mpr hs.le), zero_add]
  rfl

/-- Exact residual-transform decomposition for a field replacement. -/
lemma residualTransform_field_replacement (U : Rect) {s : ℝ} (hs : 0 < s)
    (K : EdgeField U →ₗ[ℝ] EdgeField U) (F₀ J₀ F J : EdgeField U) :
    residualTransform s hs K (FiniteCell.pair F J) =
      residualTransform s hs K (FiniteCell.pair F₀ J₀) +
        fieldDefectPair U s K F₀ J₀ F J := by
  apply FiniteCell.pair_ext
  · simp [fieldDefectPair]
    module
  · change Real.sqrt s⁻¹ • (J - K F) =
      Real.sqrt s⁻¹ • (J₀ - K F₀) +
        Real.sqrt s⁻¹ • ((J - J₀) - K (F - F₀))
    simp only [map_sub, smul_sub]
    abel

/-- Exact residual-transform decomposition for a change of stream. -/
lemma residualTransform_stream_replacement (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) (F J : EdgeField U) :
    residualTransform s hs K (FiniteCell.pair F J) =
      residualTransform s hs K₀ (FiniteCell.pair F J) +
        streamDefectPair U s K₀ K F := by
  apply FiniteCell.pair_ext
  · simp [streamDefectPair]
  · change Real.sqrt s⁻¹ • (J - K F) =
      Real.sqrt s⁻¹ • (J - K₀ F) + (-Real.sqrt s⁻¹ • ((K - K₀) F))
    simp only [LinearMap.sub_apply, smul_sub, neg_smul]
    abel

/-- Both replacement steps in one exact identity. The second component expands
to `R₀ + ((J-J₀)-K₀(F-F₀)) - (K-K₀)F`, exactly the decomposition used in the
scalar-wide argument. -/
lemma residualTransform_field_and_stream_replacement (U : Rect) {s : ℝ}
    (hs : 0 < s) (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) :
    residualTransform s hs K (FiniteCell.pair F J) =
      residualTransform s hs K₀ (FiniteCell.pair F₀ J₀) +
        fieldDefectPair U s K₀ F₀ J₀ F J + streamDefectPair U s K₀ K F := by
  rw [residualTransform_stream_replacement U hs K₀ K F J,
    residualTransform_field_replacement U hs K₀ F₀ J₀ F J, add_assoc]

private lemma norm_sq_le_sqrt_two {E : Type*} [NormedAddCommGroup E]
    (x y z : E) (h : x = y + z) :
    ‖x‖ ^ 2 ≤ (Real.sqrt (‖y‖ ^ 2) + Real.sqrt (‖z‖ ^ 2)) ^ 2 := by
  have htri : ‖x‖ ≤ ‖y‖ + ‖z‖ := by
    rw [h]
    exact norm_add_le _ _
  have hsquare : ‖x‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htri
  calc
    ‖x‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 := hsquare
    _ = (Real.sqrt (‖y‖ ^ 2) + Real.sqrt (‖z‖ ^ 2)) ^ 2 := by
      rw [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg z)]

private lemma norm_sq_le_sqrt_three {E : Type*} [NormedAddCommGroup E]
    (x y z w : E) (h : x = y + z + w) :
    ‖x‖ ^ 2 ≤ (Real.sqrt (‖y‖ ^ 2) + Real.sqrt (‖z‖ ^ 2) +
      Real.sqrt (‖w‖ ^ 2)) ^ 2 := by
  have htri : ‖x‖ ≤ ‖y‖ + ‖z‖ + ‖w‖ := by
    rw [h]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hsquare : ‖x‖ ^ 2 ≤ (‖y‖ + ‖z‖ + ‖w‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _)
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))).mpr htri
  calc
    ‖x‖ ^ 2 ≤ (‖y‖ + ‖z‖ + ‖w‖) ^ 2 := hsquare
    _ = (Real.sqrt (‖y‖ ^ 2) + Real.sqrt (‖z‖ ^ 2) +
        Real.sqrt (‖w‖ ^ 2)) ^ 2 := by
      rw [Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg z),
        Real.sqrt_sq (norm_nonneg w)]

/-- Sharp stationary-to-cell field replacement. The square-root expression is
exactly `(sqrt oldEnergy + sqrt fieldDefect)^2`; no integrability or moment
hypothesis is hidden in this deterministic step. -/
theorem streamEnergy_field_replacement_le (U : Rect) {s : ℝ} (hs : 0 < s)
    (K : EdgeField U →ₗ[ℝ] EdgeField U) (F₀ J₀ F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      (Real.sqrt (streamEnergy s K (FiniteCell.pair F₀ J₀)) +
        Real.sqrt (fieldReplacementDefect U s K F₀ J₀ F J)) ^ 2 := by
  rw [← norm_residualTransform_sq s hs K, ← norm_residualTransform_sq s hs K,
    ← norm_fieldDefectPair_sq U hs]
  exact norm_sq_le_sqrt_two _ _ _
    (residualTransform_field_replacement U hs K F₀ J₀ F J)

/-- Sharp change-of-stream estimate, with the defect evaluated on `F` itself. -/
theorem streamEnergy_stream_replacement_le (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) (F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      (Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F J)) +
        Real.sqrt (streamReplacementDefect U s K₀ K F)) ^ 2 := by
  rw [← norm_residualTransform_sq s hs K, ← norm_residualTransform_sq s hs K₀,
    ← norm_streamDefectPair_sq U hs]
  exact norm_sq_le_sqrt_two _ _ _
    (residualTransform_stream_replacement U hs K₀ K F J)

/-- The full scalar-wide energy replacement, retaining both defects separately.
This is the deterministic part of the passage from the stationary comparison
pair to the finite-cell pair with the full stream. -/
theorem streamEnergy_field_and_stream_replacement_le (U : Rect) {s : ℝ}
    (hs : 0 < s) (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      (Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) +
        Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) +
        Real.sqrt (streamReplacementDefect U s K₀ K F)) ^ 2 := by
  rw [← norm_residualTransform_sq s hs K, ← norm_residualTransform_sq s hs K₀,
    ← norm_fieldDefectPair_sq U hs, ← norm_streamDefectPair_sq U hs]
  exact norm_sq_le_sqrt_three _ _ _ _
    (residualTransform_field_and_stream_replacement U hs K₀ K F₀ J₀ F J)

/-- The two exact factor-two cross terms in the combined replacement.  The
first pairs the old residual transform with the total defect; the second pairs
the field and stream defects.  No orthogonality of either term is assumed. -/
def replacementCrossTerm (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) : ℝ :=
  2 * inner ℝ (residualTransform s hs K₀ (FiniteCell.pair F₀ J₀))
      (fieldDefectPair U s K₀ F₀ J₀ F J + streamDefectPair U s K₀ K F) +
    2 * inner ℝ (fieldDefectPair U s K₀ F₀ J₀ F J)
      (streamDefectPair U s K₀ K F)

/-- Exact inner-product (law-of-cosines) form of the combined replacement.
The two factor-two terms are retained, so subsequent conditional orthogonality
can be applied only after its actual hypotheses have been proved. -/
theorem streamEnergy_field_and_stream_replacement_eq_cosine (U : Rect) {s : ℝ}
    (hs : 0 < s) (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) =
      streamEnergy s K₀ (FiniteCell.pair F₀ J₀) +
        fieldReplacementDefect U s K₀ F₀ J₀ F J +
        streamReplacementDefect U s K₀ K F +
        replacementCrossTerm U hs K₀ K F₀ J₀ F J := by
  rw [replacementCrossTerm, ← norm_residualTransform_sq s hs K,
    residualTransform_field_and_stream_replacement U hs K₀ K F₀ J₀ F J,
    add_assoc, norm_add_sq_real, norm_add_sq_real,
    norm_residualTransform_sq, norm_fieldDefectPair_sq U hs,
    norm_streamDefectPair_sq U hs]
  ring

/-- Expanded form of the one-stream replacement, convenient for a subsequent
Cauchy--Schwarz estimate in the environment. -/
theorem streamEnergy_field_replacement_le_expanded (U : Rect) {s : ℝ}
    (hs : 0 < s) (K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      streamEnergy s K (FiniteCell.pair F₀ J₀) +
        fieldReplacementDefect U s K F₀ J₀ F J +
        2 * Real.sqrt (streamEnergy s K (FiniteCell.pair F₀ J₀)) *
          Real.sqrt (fieldReplacementDefect U s K F₀ J₀ F J) := by
  have hE : 0 ≤ streamEnergy s K (FiniteCell.pair F₀ J₀) := by
    rw [← norm_residualTransform_sq s hs K]
    positivity
  have hD : 0 ≤ fieldReplacementDefect U s K F₀ J₀ F J := by
    unfold fieldReplacementDefect
    positivity
  calc
    _ ≤ (Real.sqrt (streamEnergy s K (FiniteCell.pair F₀ J₀)) +
        Real.sqrt (fieldReplacementDefect U s K F₀ J₀ F J)) ^ 2 :=
      streamEnergy_field_replacement_le U hs K F₀ J₀ F J
    _ = _ := by rw [add_sq, Real.sq_sqrt hE, Real.sq_sqrt hD]; ring

/-- Expanded change-of-stream estimate, with the exact factor-two cross term. -/
theorem streamEnergy_stream_replacement_le_expanded (U : Rect) {s : ℝ}
    (hs : 0 < s) (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      streamEnergy s K₀ (FiniteCell.pair F J) +
        streamReplacementDefect U s K₀ K F +
        2 * Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F J)) *
          Real.sqrt (streamReplacementDefect U s K₀ K F) := by
  have hE : 0 ≤ streamEnergy s K₀ (FiniteCell.pair F J) := by
    rw [← norm_residualTransform_sq s hs K₀]
    positivity
  have hD : 0 ≤ streamReplacementDefect U s K₀ K F := by
    unfold streamReplacementDefect
    positivity
  calc
    _ ≤ (Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F J)) +
        Real.sqrt (streamReplacementDefect U s K₀ K F)) ^ 2 :=
      streamEnergy_stream_replacement_le U hs K₀ K F J
    _ = _ := by rw [add_sq, Real.sq_sqrt hE, Real.sq_sqrt hD]; ring

/-- Expanded combined replacement.  All three factor-two cross terms are
kept; this is an estimate, not an assertion that any pair is orthogonal. -/
theorem streamEnergy_field_and_stream_replacement_le_expanded (U : Rect) {s : ℝ}
    (hs : 0 < s) (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U)
    (F₀ J₀ F J : EdgeField U) :
    streamEnergy s K (FiniteCell.pair F J) ≤
      streamEnergy s K₀ (FiniteCell.pair F₀ J₀) +
        fieldReplacementDefect U s K₀ F₀ J₀ F J +
        streamReplacementDefect U s K₀ K F +
        2 * Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) *
          Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) +
        2 * Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) *
          Real.sqrt (streamReplacementDefect U s K₀ K F) +
        2 * Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) *
          Real.sqrt (streamReplacementDefect U s K₀ K F) := by
  have hE : 0 ≤ streamEnergy s K₀ (FiniteCell.pair F₀ J₀) := by
    rw [← norm_residualTransform_sq s hs K₀]
    positivity
  have hF : 0 ≤ fieldReplacementDefect U s K₀ F₀ J₀ F J := by
    unfold fieldReplacementDefect
    positivity
  have hS : 0 ≤ streamReplacementDefect U s K₀ K F := by
    unfold streamReplacementDefect
    positivity
  calc
    _ ≤ (Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) +
        Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) +
        Real.sqrt (streamReplacementDefect U s K₀ K F)) ^ 2 :=
      streamEnergy_field_and_stream_replacement_le U hs K₀ K F₀ J₀ F J
    _ = _ := by
      rw [show (Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) +
          Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) +
          Real.sqrt (streamReplacementDefect U s K₀ K F)) ^ 2 =
        Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) ^ 2 +
        Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) ^ 2 +
        Real.sqrt (streamReplacementDefect U s K₀ K F) ^ 2 +
        2 * Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) *
          Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) +
        2 * Real.sqrt (streamEnergy s K₀ (FiniteCell.pair F₀ J₀)) *
          Real.sqrt (streamReplacementDefect U s K₀ K F) +
        2 * Real.sqrt (fieldReplacementDefect U s K₀ F₀ J₀ F J) *
          Real.sqrt (streamReplacementDefect U s K₀ K F) by ring,
        Real.sq_sqrt hE, Real.sq_sqrt hF, Real.sq_sqrt hS]

/-- Specialization to the actual rectangular stream operator. -/
theorem native_streamEnergy_field_and_stream_replacement_le (U : Rect) {s : ℝ}
    (hs : 0 < s) (g₀ g : Face U → ℝ) (F₀ J₀ F J : EdgeField U) :
    streamEnergy s (streamOperator U g) (FiniteCell.pair F J) ≤
      (Real.sqrt (streamEnergy s (streamOperator U g₀) (FiniteCell.pair F₀ J₀)) +
        Real.sqrt (fieldReplacementDefect U s (streamOperator U g₀) F₀ J₀ F J) +
        Real.sqrt (streamReplacementDefect U s (streamOperator U g₀)
          (streamOperator U g) F)) ^ 2 := by
  exact streamEnergy_field_and_stream_replacement_le U hs _ _ F₀ J₀ F J

end

end SquareIce.Analysis.O3CelwideEnergyReplacement
