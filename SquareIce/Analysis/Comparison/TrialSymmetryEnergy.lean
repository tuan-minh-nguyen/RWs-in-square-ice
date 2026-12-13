import SquareIce.Analysis.Comparison.TrialSymmetryGrid

/-! # Orthogonality of the four pure planar trials -/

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
open O3WideCorrectorNativeBoundaryTransport SquareIce.InfiniteVolume.StationaryCellTrial

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {U : Rect} {T : Ω → Ω}

private theorem integral_transform (hT : MeasurePreserving T (law D) (law D))
    {f g : Ω → ℝ} (hf : Integrable f (law D)) (he : ∀ᵐ ω ∂law D, f (T ω) = g ω) :
    ∫ ω, f ω ∂law D = ∫ ω, g ω ∂law D := by
  have h := integral_map (f := f) hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hf.1)
  rw [hT.map_eq] at h
  exact h.trans (integral_congr_ae he)

private theorem integral_odd (hT : MeasurePreserving T (law D) (law D))
    {f : Ω → ℝ} (hf : Integrable f (law D)) (he : ∀ᵐ ω ∂law D, f (T ω) = -f ω) :
    (∫ ω, f ω ∂law D) = 0 := by
  have h := integral_transform hT hf he
  rw [integral_neg] at h
  exact eq_zero_of_neg_eq h.symm

theorem inner_integrable {X Y : Ω → H} (hX : MemLp X 2 (law D))
    (hY : MemLp Y 2 (law D)) : Integrable (fun ω => inner ℝ (X ω) (Y ω)) (law D) := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hX.toLp _) (hY.toLp _)).congr
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω h₁ h₂
  rw [h₁, h₂]

theorem norm_pair_integral {X Y : Ω → H} (hX : MemLp X 2 (law D))
    (hY : MemLp Y 2 (law D)) (hxy : (∫ ω, inner ℝ (X ω) (Y ω) ∂law D) = 0) (p q : ℝ) :
    (∫ ω, ‖p • X ω + q • Y ω‖ ^ 2 ∂law D) =
      p ^ 2 * (∫ ω, ‖X ω‖ ^ 2 ∂law D) + q ^ 2 * (∫ ω, ‖Y ω‖ ^ 2 ∂law D) := by
  have he (ω) : ‖p • X ω + q • Y ω‖ ^ 2 =
      p ^ 2 * ‖X ω‖ ^ 2 + q ^ 2 * ‖Y ω‖ ^ 2 + (2 * p * q) * inner ℝ (X ω) (Y ω) := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [he]
  have hx := (hX.integrable_norm_pow' (p := 2)).const_mul (p ^ 2)
  have hy := (hY.integrable_norm_pow' (p := 2)).const_mul (q ^ 2)
  erw [integral_add (hx.add hy) ((inner_integrable hX hY).const_mul _), integral_add hx hy,
    integral_const_mul, integral_const_mul, integral_const_mul, hxy, mul_zero, add_zero]

theorem norm_add_integral {X Y : Ω → H} (hX : MemLp X 2 (law D))
    (hY : MemLp Y 2 (law D)) (hT : MeasurePreserving T (law D) (law D))
    (he : ∀ᵐ ω ∂law D, inner ℝ (X (T ω)) (Y (T ω)) = -inner ℝ (X ω) (Y ω)) :
    (∫ ω, ‖X ω + Y ω‖ ^ 2 ∂law D) =
      (∫ ω, ‖X ω‖ ^ 2 ∂law D) + (∫ ω, ‖Y ω‖ ^ 2 ∂law D) := by
  simpa only [one_smul, one_pow, one_mul] using
    norm_pair_integral hX hY (integral_odd hT (inner_integrable hX hY) he) 1 1

theorem eval_memLp {X : Ω → EdgeField U} (hX : MemLp X 2 (law D)) (e : Edge U) :
    MemLp (fun ω => X ω e) 2 (law D) := by
  let ev : EdgeField U →ₗ[ℝ] ℝ :=
    { toFun := fun F => F e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact hX.continuousLinearMap_comp ev.toContinuousLinearMap

theorem memLp_operator (n l : ℕ) {F : Ω → EdgeField U} (hF : MemLp F 2 (law D)) :
    MemLp (fun ω => streamOperator U (stationaryFaceRestriction D U (dyadicInterval D n l) ω)
      (F ω)) 2 (law D) := by
  classical
  let I := (fun t : ℝ => t + 2) ⁻¹' Ioc ((2 : ℝ) ^ n) (2 ^ l)
  let M := ⌈(2 : ℝ) ^ l⌉₊
  have hI : I ⊆ Iic ((M : ℝ) + 1) := by
    intro x hx
    have h : x + 2 ≤ (2 : ℝ) ^ l := (mem_Ioc.mp hx).2
    change x ≤ (⌈(2 : ℝ) ^ l⌉₊ : ℝ) + 1
    linarith only [h, Nat.le_ceil ((2 : ℝ) ^ l)]
  let G := cellData I M hI U 0
  have he : stationaryFaceRestriction D U (dyadicInterval D n l) =ᵐ[law D] G.toFun := by
    filter_upwards [ae_stationaryFaceRestriction_dyadicInterval D U n l] with ω hω
    rw [hω]
    funext e
    simp only [G, cellData, zero_add]
    rfl
  let S := G.finite_range.toFinset
  let f (g : Face U → ℝ) := (G.toFun ⁻¹' {g}).indicator (fun ω => streamOperator U g (F ω))
  have hi : MemLp (fun ω => ∑ g ∈ S, f g ω) 2 (law D) := by
    apply memLp_finsetSum
    intro g _
    exact (hF.continuousLinearMap_comp (streamOperator U g).toContinuousLinearMap).indicator
      (G.measurable_toFun (measurableSet_singleton g))
  apply (memLp_congr_ae _).mp hi
  filter_upwards [he] with ω hω
  rw [hω, Finset.sum_eq_single (G.toFun ω)]
  · simp [f]
  · intro g _ hg
    simp [f, Ne.symm hg]
  · intro hg
    exact (hg (G.finite_range.mem_toFinset.mpr ⟨ω, rfl⟩)).elim

/-- The constant primal field and the two parts of the residual in the
scalar comparison, with the normalization of the two data included. -/
def E (U : Rect) (s : ℝ) (p : Fin 2 → ℝ) (_ : Ω) : EdgeField U :=
  (Real.sqrt s)⁻¹ • constantField U p

def X (D : StationaryModel) (U : Rect) (b : ℕ) (s : ℝ) (v : phaseH D) (ω : Ω) : EdgeField U :=
  (Real.sqrt s)⁻¹ • (s⁻¹ • potentialGradient D U b v ω)

def Y (D : StationaryModel) (U : Rect) (b n l : ℕ) (s : ℝ) (w : phaseH D)
    (p : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  (Real.sqrt s)⁻¹ • potentialCurl D U b w ω -
    streamOperator U (stationaryFaceRestriction D U (dyadicInterval D n l) ω) (E U s p ω)

def Z (D : StationaryModel) (U : Rect) (b n l : ℕ) (s : ℝ) (v : phaseH D)
    (q : Fin 2 → ℝ) (ω : Ω) : EdgeField U :=
  Real.sqrt s • constantField U q -
    streamOperator U (stationaryFaceRestriction D U (dyadicInterval D n l) ω) (X D U b s v ω)

theorem mem_X (D : StationaryModel) (U : Rect) (b : ℕ) (s : ℝ) (v : phaseH D) :
    MemLp (X D U b s v) 2 (law D) :=
  ((memLp_edgeField_two_of_coordinates U _ (memLp_smoothCutoffGradient_apply D U b v)).const_smul
    s⁻¹).const_smul (Real.sqrt s)⁻¹

theorem mem_Y (D : StationaryModel) (U : Rect) (b n l : ℕ) (s : ℝ)
    (w : phaseH D) (p : Fin 2 → ℝ) : MemLp (Y D U b n l s w p) 2 (law D) :=
  ((memLp_edgeField_two_of_coordinates U _ (memLp_smoothCutoffCurl_apply D U b w)).const_smul
    (Real.sqrt s)⁻¹).sub (memLp_operator n l (F := E U s p) (memLp_const _))

theorem mem_Z (D : StationaryModel) (U : Rect) (b n l : ℕ) (s : ℝ)
    (v : phaseH D) (q : Fin 2 → ℝ) : MemLp (Z D U b n l s v q) 2 (law D) :=
  (memLp_const _).sub (memLp_operator n l (mem_X D U b s v))

theorem square_transpose (hL : 0 < L)
    {A B : Ω → EdgeField (squareRect L hL)} (hA : MemLp A 2 (law D))
    (hT : MeasurePreserving T (law D) (law D))
    (h : ∀ᵐ ω ∂law D, A (T ω) = transposeEdge hL (B ω)) :
    (∫ ω, ‖A ω‖ ^ 2 ∂law D) = ∫ ω, ‖B ω‖ ^ 2 ∂law D := by
  apply integral_transform hT (hA.integrable_norm_pow' (p := 2))
  filter_upwards [h] with ω hω
  rw [hω, ← real_inner_self_eq_norm_sq, inner_transposeEdge, real_inner_self_eq_norm_sq]

theorem column_orthogonal (hL : 0 < L)
    {A B : Ω → EdgeField (squareRect L hL)} (hA : MemLp A 2 (law D))
    (hB : MemLp B 2 (law D)) (hT : MeasurePreserving T (law D) (law D))
    (ht : ∀ᵐ ω ∂law D, A (T ω) = transposeEdge hL (B ω) ∧ B (T ω) = transposeEdge hL (A ω))
    (hc : ∀ e : HEdge (squareRect L hL), ∃ t, MeasurePreserving t (law D) (law D) ∧
      ∀ᵐ ω ∂law D, A (t ω) (Sum.inl e) * B (t ω) (Sum.inl e) =
        -(A ω (Sum.inl e) * B ω (Sum.inl e))) :
    (∫ ω, inner ℝ (A ω) (B ω) ∂law D) = 0 := by
  let U := squareRect L hL
  have hi (e : Edge U) : Integrable (fun ω => A ω e * B ω e) (law D) :=
    (eval_memLp hA e).integrable_mul (eval_memLp hB e)
  have hh (e : HEdge U) : (∫ ω, A ω (Sum.inl e) * B ω (Sum.inl e) ∂law D) = 0 := by
    obtain ⟨t, hp, he⟩ := hc e
    exact integral_odd hp (hi _) he
  have he (e : Edge U) : (∫ ω, A ω e * B ω e ∂law D) = 0 := by
    cases e with
    | inl e => exact hh e
    | inr e =>
      refine (integral_transform hT (hi (Sum.inr e)) (g := fun ω =>
        A ω (Sum.inl (e.2, e.1)) * B ω (Sum.inl (e.2, e.1))) ?_).trans (hh _)
      filter_upwards [ht] with ω hω
      rw [hω.1, hω.2]
      exact mul_comm _ _
  simp_rw [inner_eq_edgeInner, edgeInner, mul_assoc]
  rw [integral_const_mul, integral_finsetSum _ (fun e _ => (hi e).const_mul _)]
  simp_rw [integral_const_mul, he]
  simp

theorem integral_sign_cross (P : E1.BalancedPlaneLimit) (U : Rect) (b n l : ℕ) (s : ℝ)
    (p q : Fin 2 → ℝ) {v w : phaseH P.model}
    (hv : (reversal P).pull v = -v) (hw : (reversal P).pull w = -w) :
    let D := P.model
    let A := E U s p
    let B := X D U b s v
    let C := Y D U b n l s w p
    let H := Z D U b n l s v q
    (∫ ω, ‖A ω + B ω‖ ^ 2 ∂law D) =
      (∫ ω, ‖A ω‖ ^ 2 ∂law D) + (∫ ω, ‖B ω‖ ^ 2 ∂law D) ∧
    (∫ ω, ‖C ω + H ω‖ ^ 2 ∂law D) =
      (∫ ω, ‖C ω‖ ^ 2 ∂law D) + (∫ ω, ‖H ω‖ ^ 2 ∂law D) := by
  intro D A B C H
  let T := (reversal P).act
  have h : ∀ᵐ ω ∂law D, B (T ω) = -B ω ∧ C (T ω) = -C ω ∧ H (T ω) = H ω := by
    filter_upwards [reversed_fields P U b n l hv hw] with ω hg
    have h₁ := hg.1
    have h₂ := hg.2.1
    have h₃ := hg.2.2
    simp only [B, C, H, X, Y, Z, T, D, h₁, h₂, h₃, E, streamOperator_neg,
      LinearMap.neg_apply, smul_neg, map_neg, neg_neg]
    repeat' first | trivial | apply And.intro | abel
  constructor
  · apply norm_add_integral (X := A) (memLp_const _) (mem_X _ _ _ _ _) (reversal P).mp
    filter_upwards [h] with ω hω
    change inner ℝ (A (T ω)) (B (T ω)) = -inner ℝ (A ω) (B ω)
    erw [hω.1, inner_neg_right]
    rfl
  · apply norm_add_integral (mem_Y _ _ _ _ _ _ _ _) (mem_Z _ _ _ _ _ _ _ _) (reversal P).mp
    filter_upwards [h] with ω hω
    change inner ℝ (C (T ω)) (H (T ω)) = -inner ℝ (C ω) (H ω)
    erw [hω.2.1, hω.2.2, inner_neg_left]

theorem integral_flux_cross (P : E1.BalancedPlaneLimit) (U : Rect) (b n l : ℕ) (s : ℝ)
    {v₁ v₂ : phaseH P.model}
    (hv : (reflection P).pull v₁ = translateLp P.model 2 (step 0) v₁)
    (hv' : (reflection P).pull v₂ = -translateLp P.model 2 (step 0) v₂) :
    let D := P.model
    let B₁ := X D U b s v₁
    let B₂ := X D U b s v₂
    let H₁ := Z D U b n l s v₁ ![1,0]
    let H₂ := Z D U b n l s v₂ ![0,1]
    (∫ ω, inner ℝ (B₁ ω) (B₂ ω) ∂law D) = 0 ∧
    (∫ ω, inner ℝ (H₁ ω) (H₂ ω) ∂law D) = 0 := by
  intro D B₁ B₂ H₁ H₂
  let T := reflectAt P ((U.m : ℤ) - 1)
  have h : ∀ᵐ ω ∂law D, B₁ (T ω) = reflectEdge U (B₁ ω) ∧
      B₂ (T ω) = -reflectEdge U (B₂ ω) ∧ H₁ (T ω) = -reflectEdge U (H₁ ω) ∧
      H₂ (T ω) = reflectEdge U (H₂ ω) := by
    filter_upwards [reflected_fields P U b n l hv hv'] with ω hg
    simp only [B₁, B₂, H₁, H₂, X, Z, T, D, hg.1, hg.2.1, hg.2.2, map_sub,
      reflectEdge_streamOperator, streamOperator_neg, LinearMap.neg_apply, map_smul,
      (constant_reflect U).1, (constant_reflect U).2, smul_neg, map_neg]
    repeat' first | trivial | apply And.intro | abel
  have hT := measurePreserving_reflectAt P ((U.m : ℤ) - 1)
  constructor
  · apply integral_odd hT (inner_integrable (mem_X _ _ _ _ _) (mem_X _ _ _ _ _))
    filter_upwards [h] with ω hω
    change inner ℝ (B₁ (T ω)) (B₂ (T ω)) = -inner ℝ (B₁ ω) (B₂ ω)
    erw [hω.1, hω.2.1, inner_neg_right, inner_reflectEdge]
  · apply integral_odd hT (inner_integrable (mem_Z _ _ _ _ _ _ _ _) (mem_Z _ _ _ _ _ _ _ _))
    filter_upwards [h] with ω hω
    change inner ℝ (H₁ (T ω)) (H₂ (T ω)) = -inner ℝ (H₁ ω) (H₂ ω)
    erw [hω.2.2.1, hω.2.2.2, inner_neg_left, inner_reflectEdge]


theorem integral_axis_equal (P : E1.BalancedPlaneLimit) (hL : 0 < L) (b n l : ℕ) (s : ℝ)
    {v₁ v₂ w₁ w₂ : phaseH P.model}
    (hv : (transposition P).pull v₁ = v₂) (hw : (transposition P).pull w₁ = -w₂)
    (hw' : (transposition P).pull w₂ = -w₁)
    (hr : (reflection P).pull w₁ = -w₁) (hr' : (reflection P).pull w₂ = w₂) :
    let D := P.model
    let U := squareRect L hL
    let B₁ := X D U b s v₁
    let B₂ := X D U b s v₂
    let C₁ := Y D U b n l s w₁ ![1,0]
    let C₂ := Y D U b n l s w₂ ![0,1]
    let H₁ := Z D U b n l s v₁ ![1,0]
    let H₂ := Z D U b n l s v₂ ![0,1]
    (∫ ω, ‖B₁ ω‖ ^ 2 ∂law D) = (∫ ω, ‖B₂ ω‖ ^ 2 ∂law D) ∧
    (∫ ω, ‖C₁ ω‖ ^ 2 ∂law D) = (∫ ω, ‖C₂ ω‖ ^ 2 ∂law D) ∧
    (∫ ω, ‖H₁ ω‖ ^ 2 ∂law D) = (∫ ω, ‖H₂ ω‖ ^ 2 ∂law D) ∧
    (∫ ω, inner ℝ (C₁ ω) (C₂ ω) ∂law D) = 0 := by
  intro D U B₁ B₂ C₁ C₂ H₁ H₂
  let T := (transposition P).act
  let t := transposeEdge hL
  have hc : constantField U ![0,1] = transposeEdge hL (constantField U ![1,0]) := by
    rw [constant_transpose hL, transposeEdge_involutive]
  have h : ∀ᵐ ω ∂law D, B₁ (T ω) = t (B₂ ω) ∧ C₁ (T ω) = t (C₂ ω) ∧
      H₁ (T ω) = t (H₂ ω) ∧ C₂ (T ω) = t (C₁ ω) := by
    filter_upwards [transposed_fields P hL b n l hv hw hw'] with ω hg
    have hc' : transposeEdge hL (constantField U ![1,0]) = constantField U ![0,1] := hc.symm
    have hc'' : transposeEdge hL (constantField U ![0,1]) = constantField U ![1,0] :=
      (constant_transpose hL).symm
    simp only [B₁, B₂, C₁, C₂, H₁, H₂, X, Y, E, Z, T, D, U, t,
      hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, map_sub, transposeEdge_streamOperator, map_smul,
      show transposeEdge hL (constantField (squareRect L hL) ![1,0]) = _ from hc',
      show transposeEdge hL (constantField (squareRect L hL) ![0,1]) = _ from hc'']
    trivial
  have hT := (transposition P).mp
  refine ⟨square_transpose hL (mem_X _ _ _ _ _) hT (h.mono fun _ hω => hω.1),
    square_transpose hL (mem_Y _ _ _ _ _ _ _ _) hT (h.mono fun _ hω => hω.2.1),
    square_transpose hL (mem_Z _ _ _ _ _ _ _ _) hT (h.mono fun _ hω => hω.2.2.1),
    column_orthogonal hL (mem_Y _ _ _ _ _ _ _ _) (mem_Y _ _ _ _ _ _ _ _) hT
      (h.mono fun _ hω => ⟨hω.2.1, hω.2.2.2⟩) ?_⟩
  intro e
  refine ⟨_, measurePreserving_reflectAt P (2 * (e.1.val : ℤ)), ?_⟩
  filter_upwards [reflected_curl_column P U b n l hr hr' e] with ω he
  have hz (g : Face U → ℝ) :
      streamOperator U g (E U s ![1, 0] ω) (Sum.inl e) = 0 := by
    unfold E
    rw [map_smul, edgeField_smul_apply, (streamOperator_apply_adjacentFaces U _ _).1]
    simp only [faceB_constant, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
      adjacentFaceSum, dite_eq_ite, ite_self, add_zero]
  have hsub (F J : EdgeField U) : (F - J) (Sum.inl e) = F (Sum.inl e) - J (Sum.inl e) := rfl
  change C₁ _ _ * C₂ _ _ = -(C₁ _ _ * C₂ _ _)
  have hc₁ : C₁ (reflectAt P (2 * (e.1.val : ℤ)) ω) (Sum.inl e) = -C₁ ω (Sum.inl e) := by
    dsimp only [C₁, Y]
    rw [hsub, hsub, he.2.2, show E U s ![1,0] (reflectAt P _ ω) = E U s ![1,0] ω from rfl,
      hz, edgeField_smul_apply, edgeField_smul_apply, he.1, mul_neg, sub_zero, sub_zero]
  have hc₂ : C₂ (reflectAt P (2 * (e.1.val : ℤ)) ω) (Sum.inl e) = C₂ ω (Sum.inl e) := by
    dsimp only [C₂, Y]
    rw [hsub, hsub, he.2.2, edgeField_smul_apply, edgeField_smul_apply, he.2.1]
    rfl
  rw [hc₁, hc₂, neg_mul]

end
end SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry
