import SquareIce.Analysis.Comparison.TrialSymmetryStationary

/-! # Action of square symmetries on the trial fields -/

set_option autoImplicit false
set_option maxHeartbeats 650000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators ENNReal NNReal InnerProductSpace InnerProduct

namespace SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry

open SquareIce.CellGrid SquareIce.CellGrid.Rect SquareIce.FiniteCell.Perturbation
open SquareIce.Components SquareIce.TorusLimit
open SquareIce.InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open PhaseAugmented.StreamResolvent.ResolventDefect O2StationaryComparison
open SquareIce.ComponentBandBridge SquareIce.ComponentBandBridge.RealRadiusCutoff
open SquareIce.CelisoReflection SquareIce.CelisoTranspose CelisoTranspose.BandResponse
open SquareIce.CelisoReflection.GridTranspose SquareIce.CelisoReflection.GridReflection
open SquareIce.FiniteCell.Grid
open NonperiodicWalkEnergy O2AveragingWeights O2ActualBandLowFrequency RealRadiusCutoffSpectral
open O3CelwideScalarTrial O3CelwideSmoothCutoff O3WideCorrectorMacroMoments

noncomputable section

variable {D : StationaryModel} {L : ℕ}
open SquareIce.FiniteCell.SignSymmetry.Grid

private theorem axis_reflect (L b : ℕ) (x : ℤ) :
    smoothPaddedAxisCutoff L b ((L : ℤ) - x) = smoothPaddedAxisCutoff L b x := by
  have he (z : ℤ) :
      paddedAxisPlateauCutoff L b b ((L : ℤ) - z) = paddedAxisPlateauCutoff L b b z := by
    unfold paddedAxisPlateauCutoff
    split_ifs <;> first | rfl | omega | congr 2; omega
  unfold smoothPaddedAxisCutoff smoothAxis axisWindowSum
  congr 1
  refine Finset.sum_bij (fun i _ => 2 * b - i) ?_ ?_ ?_ ?_
  · intro i _
    simp only [Finset.mem_range]
    omega
  · intro i hi j hj h
    simp only [Finset.mem_range] at *
    omega
  · intro i hi
    refine ⟨2 * b - i, ?_, ?_⟩ <;> simp only [Finset.mem_range] at * <;> omega
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [show (L : ℤ) - x + i - b = L - (x + ((2 * b - i : ℕ) : ℤ) - b) by omega, he]

theorem cutoff_reflect (U : Rect) (b : ℕ) (v w : Lattice → ℝ)
    (h : ∀ z, w z = v ((U.m : ℤ) - z.1, z.2)) :
    smoothCutoffGradient U b w = reflectEdge U (smoothCutoffGradient U b v) := by
  unfold smoothCutoffGradient
  rw [reflectEdge_gradient]
  congr 1
  funext x
  have hrev : ((x.1.rev.val : ℕ) : ℤ) = (U.m : ℤ) - x.1.val := by
    rw [Fin.val_rev]
    omega
  simp only [restrictCutoffPotential, restrictVertex, reflectVertexFunction, GridReflection.reflectVertex,
    latticeSmoothCutoff, h, hrev, axis_reflect]

theorem cutoff_transpose (hL : 0 < L) (b : ℕ) (v w : Lattice → ℝ)
    (h : ∀ z, w z = v (swapPoint z)) :
    smoothCutoffGradient (squareRect L hL) b w =
      transposeEdge hL (smoothCutoffGradient (squareRect L hL) b v) := by
  unfold smoothCutoffGradient
  rw [transposeEdge_gradient]
  congr 1
  funext x
  simp only [restrictCutoffPotential, restrictVertex, transposeVertexFunction, transposeVertex,
    latticeSmoothCutoff, h, swapPoint, squareRect]
  rw [mul_comm (smoothPaddedAxisCutoff _ _ _)]

theorem curl_transpose (hL : 0 < L) (b : ℕ) (v w : Lattice → ℝ)
    (h : ∀ z, w z = -v (swapPoint z)) :
    smoothCutoffCurl (squareRect L hL) b w =
      transposeEdge hL (smoothCutoffCurl (squareRect L hL) b v) := by
  funext e
  rw [transposeEdge_apply]
  cases e <;> simp only [transposeEdgeFunction, smoothCutoffCurl_apply,
    backwardCurl, edgeDirection, edgeBase, Matrix.cons_val_zero, Matrix.cons_val_one,
    h, swapPoint, step_zero, step_one, Prod.mk_sub_mk, sub_zero, latticeSmoothCutoff, squareRect] <;> ring

theorem gradient_neg (U : Rect) (b : ℕ) (v : Lattice → ℝ) :
    smoothCutoffGradient U b (-v) = -smoothCutoffGradient U b v := by
  funext e
  change _ = -smoothCutoffGradient U b v e
  simp only [smoothCutoffGradient_apply, forwardDifference, Pi.neg_apply]
  ring

theorem curl_neg (U : Rect) (b : ℕ) (v : Lattice → ℝ) :
    smoothCutoffCurl U b (-v) = -smoothCutoffCurl U b v := by
  funext e
  change _ = -smoothCutoffCurl U b v e
  cases e <;> simp only [smoothCutoffCurl_apply, backwardCurl, edgeDirection,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.neg_apply] <;> ring

theorem gradient_pair (U : Rect) (b : ℕ) (v w : Lattice → ℝ) (c d : ℝ) :
    smoothCutoffGradient U b (c • v + d • w) =
      c • smoothCutoffGradient U b v + d • smoothCutoffGradient U b w := by
  funext e
  simp only [edgeField_add_apply, edgeField_smul_apply, smoothCutoffGradient_apply, forwardDifference,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem curl_pair (U : Rect) (b : ℕ) (v w : Lattice → ℝ) (c d : ℝ) :
    smoothCutoffCurl U b (c • v + d • w) =
      c • smoothCutoffCurl U b v + d • smoothCutoffCurl U b w := by
  funext e
  cases e <;> simp only [edgeField_add_apply, edgeField_smul_apply, smoothCutoffCurl_apply,
    backwardCurl, edgeDirection, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul] <;> ring

theorem constant_pair (U : Rect) (p : Fin 2 → ℝ) :
    constantField U p = p 0 • constantField U ![1, 0] + p 1 • constantField U ![0, 1] := by
  funext e
  cases e <;> simp [edgeField_add_apply, edgeField_smul_apply, constantField]

theorem constant_transpose (hL : 0 < L) :
    constantField (squareRect L hL) ![1, 0] =
      transposeEdge hL (constantField (squareRect L hL) ![0, 1]) := by
  funext e
  cases e <;> rfl

theorem constant_reflect (U : Rect) :
    reflectEdge U (constantField U ![1, 0]) = -constantField U ![1, 0] ∧
    reflectEdge U (constantField U ![0, 1]) = constantField U ![0, 1] := by
  constructor
  · funext e
    change _ = -constantField U ![1, 0] e
    cases e <;> first | rfl | simp [reflectEdge_apply, reflectEdgeFunction, constantField]
  · funext e
    cases e <;> first | rfl | simp [reflectEdge_apply, reflectEdgeFunction, constantField]

def field (D : StationaryModel) (u : phaseH D) (ω : Ω) (z : Lattice) : ℝ :=
  spatialReal D u z ω

theorem field_add (u v : phaseH D) (p q : ℝ) :
    ∀ᵐ ω ∂law D, field D ((p : ℂ) • u + (q : ℂ) • v) ω = p • field D u ω + q • field D v ω := by
  refine (ae_all_iff.mpr (fun z => ?_)).mono (fun ω h => funext h)
  let T := measurePreserving_augTranslate D z
  filter_upwards [ae_comp T (Lp.coeFn_add ((p : ℂ) • u) ((q : ℂ) • v)),
    ae_comp T (Lp.coeFn_smul (p : ℂ) u), ae_comp T (Lp.coeFn_smul (q : ℂ) v)] with ω h₁ h₂ h₃
  simp only [field, spatialReal, spatial, h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, smul_eq_mul,
    Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem comparisonV_pair (D : StationaryModel) (μ : ℝ) (ψ : phaseH D) (p q : ℝ) :
    comparisonV D 2 μ ψ p q =
      (p : ℂ) • comparisonV D 2 μ ψ 1 0 + (q : ℂ) • comparisonV D 2 μ ψ 0 1 := by
  simp only [comparisonV, one_smul, zero_smul, add_zero, zero_add, map_add, map_smul, smul_neg]
  abel

theorem comparisonW_pair (D : StationaryModel) (μ : ℝ) (ψ : phaseH D) (p q : ℝ) :
    comparisonW D 2 μ ψ p q =
      (p : ℂ) • comparisonW D 2 μ ψ 1 0 + (q : ℂ) • comparisonW D 2 μ ψ 0 1 := by
  simp only [comparisonW, one_smul, zero_smul, add_zero, zero_add, map_add, map_smul]

def potentialGradient (D : StationaryModel) (U : Rect) (b : ℕ) (v : phaseH D) (ω : Ω) :=
  smoothCutoffGradient U b (field D v ω)

def potentialCurl (D : StationaryModel) (U : Rect) (b : ℕ) (w : phaseH D) (ω : Ω) :=
  smoothCutoffCurl U b (field D w ω)

variable (P : E1.BalancedPlaneLimit)
local notation "D₀" => P.model

theorem reversed_fields (U : Rect) (b n l : ℕ) {v w : phaseH D₀}
    (hv : (reversal P).pull v = -v) (hw : (reversal P).pull w = -w) :
    let T := (reversal P).act
    let g := stationaryFaceRestriction D₀ U (dyadicInterval D₀ n l)
    ∀ᵐ ω ∂law D₀, g (T ω) = -g ω ∧
      potentialGradient D₀ U b v (T ω) = -potentialGradient D₀ U b v ω ∧
      potentialCurl D₀ U b w (T ω) = -potentialCurl D₀ U b w ω := by
  intro T g
  have h (u : phaseH D₀) (hu : (reversal P).pull u = -u) :
      ∀ᵐ ω ∂law D₀, field D₀ u (T ω) = -field D₀ u ω := by
    filter_upwards [(reversal P).real_zero (-1) (u := u) (v := u)
      (by simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hu])] with ω hω
    exact funext fun z => (hω z).trans (neg_one_mul _)
  have hg := (reversal P).band n l
  rw [show (reversal P).sign = -1 from rfl, neg_one_smul] at hg
  filter_upwards [h _ hg, h _ hv, h _ hw] with ω h₁ h₂ h₃
  refine ⟨funext (fun x => congrFun h₁ (x.1.val, x.2.val)), ?_, ?_⟩
  · unfold potentialGradient
    rw [h₂, gradient_neg]
  · unfold potentialCurl
    rw [h₃, curl_neg]

theorem transposed_fields {L : ℕ} (hL : 0 < L) (b n l : ℕ) {v₁ v₂ w₁ w₂ : phaseH D₀}
    (hv : (transposition P).pull v₁ = v₂) (hw : (transposition P).pull w₁ = -w₂)
    (hw' : (transposition P).pull w₂ = -w₁) :
    let U := squareRect L hL
    let T := (transposition P).act
    let g := stationaryFaceRestriction D₀ U (dyadicInterval D₀ n l)
    ∀ᵐ ω ∂law D₀, g (T ω) = -transposeFaceHeight hL (g ω) ∧
      potentialGradient D₀ U b v₁ (T ω) = transposeEdge hL (potentialGradient D₀ U b v₂ ω) ∧
      potentialCurl D₀ U b w₁ (T ω) = transposeEdge hL (potentialCurl D₀ U b w₂ ω) ∧
      potentialCurl D₀ U b w₂ (T ω) = transposeEdge hL (potentialCurl D₀ U b w₁ ω) := by
  intro U T g
  have h {u v : phaseH D₀} (hu : (transposition P).pull u = -v) :
      ∀ᵐ ω ∂law D₀, ∀ z, field D₀ u (T ω) z = -field D₀ v ω (swapPoint z) := by
    filter_upwards [(transposition P).real_zero (-1) (u := u) (v := v)
      (by simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hu])] with ω hω
    exact fun z => (hω z).trans (neg_one_mul _)
  have hg := (transposition P).band n l
  rw [show (transposition P).sign = -1 from rfl, neg_one_smul] at hg
  filter_upwards [h hg, (transposition P).real_zero 1 (u := v₁) (v := v₂)
    (by simp only [Complex.ofReal_one, one_smul, hv]), h hw, h hw'] with ω h₁ h₂ h₃ h₄
  exact ⟨funext (fun x => h₁ (x.1.val, x.2.val)), cutoff_transpose hL b _ _
    (fun z => (h₂ z).trans (one_mul _)), curl_transpose hL b _ _ h₃, curl_transpose hL b _ _ h₄⟩


def reflectAt (P : E1.BalancedPlaneLimit) (k : ℤ) (ω : Ω) :=
  (reflection P).act (augTranslate (k, 0) ω)

theorem measurePreserving_reflectAt (k : ℤ) :
    MeasurePreserving (reflectAt P k) (law D₀) (law D₀) :=
  (reflection P).mp.comp (measurePreserving_augTranslate P.model _)

private theorem reflected_field {u v : phaseH D₀} (k : ℤ) (c : ℝ) (d : Lattice)
    (h : (reflection P).pull u = (c : ℂ) • translateLp D₀ 2 d v) :
    ∀ᵐ ω ∂law D₀, ∀ z, field D₀ u (reflectAt P k ω) z =
      c * field D₀ v ω (k + d.1 - z.1, d.2 + z.2) := by
  filter_upwards [(reflection P).real (k, 0) d c h] with ω hω
  intro z
  refine (hω z).trans ?_
  have hz : d + (reflection P).point z + (k, 0) = (k + d.1 - z.1, d.2 + z.2) := by
    change d + reflectPoint z + (k, 0) = _
    apply Prod.ext <;> simp [reflectPoint]
    abel
  rw [hz]
  rfl

private theorem reflected_face {u v : phaseH D₀} (k : ℤ) (c : ℝ)
    (h : (reflection P).pull u = (c : ℂ) • v) :
    ∀ᵐ ω ∂law D₀, ∀ z, field D₀ u (reflectAt P k ω) z =
      c * field D₀ v ω (k - z.1, z.2) := by
  simpa only [Prod.fst_zero, Prod.snd_zero, add_zero, zero_add] using
    reflected_field P (u := u) (v := v) k c 0 (by rw [translateLp_zero]; exact h)

private theorem reflected_height (n l : ℕ) (k : ℤ) :
    ∀ᵐ ω ∂law D₀, ∀ z, field D₀ (dyadicInterval D₀ n l) (reflectAt P k ω) z =
      field D₀ (dyadicInterval D₀ n l) ω (k - z.1, z.2) := by
  have hh := (reflection P).band n l
  rw [show (reflection P).sign = 1 from rfl, one_smul] at hh
  simpa only [one_mul] using reflected_face P (u := dyadicInterval D₀ n l)
    (v := dyadicInterval D₀ n l) k 1 (by rw [Complex.ofReal_one, one_smul, hh])

theorem reflected_fields (U : Rect) (b n l : ℕ) {v₁ v₂ : phaseH D₀}
    (hv : (reflection P).pull v₁ = translateLp D₀ 2 (step 0) v₁)
    (hv' : (reflection P).pull v₂ = -translateLp D₀ 2 (step 0) v₂) :
    let T := reflectAt P ((U.m : ℤ) - 1)
    let g := stationaryFaceRestriction D₀ U (dyadicInterval D₀ n l)
    ∀ᵐ ω ∂law D₀, g (T ω) = reflectFaceHeight U (g ω) ∧
      potentialGradient D₀ U b v₁ (T ω) = reflectEdge U (potentialGradient D₀ U b v₁ ω) ∧
      potentialGradient D₀ U b v₂ (T ω) = -reflectEdge U (potentialGradient D₀ U b v₂ ω) := by
  intro T g
  let k := (U.m : ℤ) - 1
  filter_upwards [reflected_height P n l k, reflected_field P (u := v₁) (v := v₁)
    k 1 (step 0) (by rw [Complex.ofReal_one, one_smul, hv]),
    reflected_field P (u := v₂) (v := v₂) k (-1) (step 0)
      (by rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hv'])] with ω hg h₁ h₂
  simp only [k, step_zero, sub_add_cancel, zero_add, one_mul, neg_one_mul] at h₁ h₂
  refine ⟨?_, cutoff_reflect U b _ _ h₁, ?_⟩
  · funext x
    have hrev : k - x.1.val = (x.1.rev.val : ℤ) := by
      rw [Fin.val_rev]
      dsimp [k]
      omega
    exact (hg (x.1.val, x.2.val)).trans (by simp only [hrev]; rfl)
  · have he := cutoff_reflect U b (field D₀ v₂ ω) (-field D₀ v₂ (T ω))
      (fun z => (congrArg Neg.neg (h₂ z)).trans (neg_neg _))
    rw [gradient_neg] at he
    exact neg_eq_iff_eq_neg.mp he

/-- Reflect at the column of an individual horizontal edge. The two adjacent
faces then stay fixed, even at the bottom and top sides of the square. -/
theorem reflected_curl_column (U : Rect) (b n l : ℕ) {w₁ w₂ : phaseH D₀}
    (hw : (reflection P).pull w₁ = -w₁) (hw' : (reflection P).pull w₂ = w₂)
    (e : HEdge U) :
    let T := reflectAt P (2 * (e.1.val : ℤ))
    let g := stationaryFaceRestriction D₀ U (dyadicInterval D₀ n l)
    let x := Sum.inl e
    ∀ᵐ ω ∂law D₀,
      potentialCurl D₀ U b w₁ (T ω) x = -potentialCurl D₀ U b w₁ ω x ∧
      potentialCurl D₀ U b w₂ (T ω) x = potentialCurl D₀ U b w₂ ω x ∧
      ∀ F, streamOperator U (g (T ω)) F x = streamOperator U (g ω) F x := by
  intro T g x
  let k := 2 * (e.1.val : ℤ)
  filter_upwards [reflected_height P n l k,
    reflected_face P (u := w₁) (v := w₁) k (-1)
      (by rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, hw]),
    reflected_face P (u := w₂) (v := w₂) k 1 (by rw [Complex.ofReal_one, one_smul, hw'])]
    with ω hg h₁ h₂
  have hk : k - e.1.val = (e.1.val : ℤ) := by dsimp [k]; ring
  change ∀ z, field _ w₁ (T ω) z = _ at h₁
  change ∀ z, field _ w₂ (T ω) z = _ at h₂
  refine ⟨?_, ?_, ?_⟩
  · simp only [potentialCurl, x, smoothCutoffCurl_apply, backwardCurl, edgeBase, edgeDirection,
      Matrix.cons_val_zero, step_one, Prod.mk_sub_mk, sub_zero, h₁, hk]
    ring
  · simp only [potentialCurl, x, smoothCutoffCurl_apply, backwardCurl, edgeBase, edgeDirection,
      Matrix.cons_val_zero, step_one, Prod.mk_sub_mk, sub_zero, h₂, hk, one_mul]
  · intro F
    have hcol (j : Fin U.n) : g (T ω) (e.1, j) = g ω (e.1, j) :=
      (hg (e.1.val, j.val)).trans (by simp only [hk]; rfl)
    dsimp only [x]
    rw [(streamOperator_apply_adjacentFaces U _ _).1, (streamOperator_apply_adjacentFaces U _ _).1]
    simp only [hcol]

end
end SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry
