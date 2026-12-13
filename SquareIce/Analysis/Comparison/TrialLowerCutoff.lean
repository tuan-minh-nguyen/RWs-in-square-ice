import SquareIce.Analysis.Comparison.TrialOrthogonality

/-! # Comparison of trial energies at two lower cutoffs -/

set_option autoImplicit false
set_option maxHeartbeats 680000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid
open SquareIce.Analysis SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency O2StationaryComparison
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Components SquareIce.TorusLimit

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open TrialSymmetry SquareIce.FiniteCell.Perturbation
variable {D : StationaryModel} {U : Rect} {n i l : ℕ}

private theorem pointwise_comparison {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (g b : Face U → ℝ) (F J A C : EdgeField U) :
    let Y := J - streamOperator U g F
    let E := Perturbation.streamEnergy s (streamOperator U g) F J
    E + 2 * s * inner ℝ F A + 2 * s⁻¹ *
      (inner ℝ Y C + inner ℝ (streamOperator U g Y) A - inner ℝ Y (streamOperator U b F)) ≤
    Perturbation.streamEnergy s (streamOperator U (fun x => b x + g x)) (F + A) (J + C) +
      δ * E + (s * δ)⁻¹ * ‖streamOperator U b A‖ ^ 2 := by
  intro Y E
  let Z := streamOperator U b A
  let R := C - streamOperator U g A - streamOperator U b F - Z
  have he : J + C - streamOperator U (fun x => b x + g x) (F + A) = Y + R := by
    rw [streamOperator_add, LinearMap.add_apply, map_add, map_add]
    dsimp only [Y, R, Z]
    abel
  have hy : 2 * inner ℝ Y Z ≤ δ * ‖Y‖ ^ 2 + δ⁻¹ * ‖Z‖ ^ 2 := by
    apply (mul_le_mul_of_nonneg_left (real_inner_le_norm Y Z) (by norm_num : (0 : ℝ) ≤ 2)).trans
    field_simp
    nlinarith only [sq_nonneg (δ * ‖Y‖ - ‖Z‖)]
  have hi : inner ℝ Y R = inner ℝ Y C + inner ℝ (streamOperator U g Y) A -
      inner ℝ Y (streamOperator U b F) - inner ℝ Y Z := by
    unfold R
    rw [inner_sub_right, inner_sub_right, inner_sub_right,
      streamOperator_skew U g, sub_neg_eq_add, real_inner_comm (streamOperator U g Y) A]
  dsimp only [E, Perturbation.streamEnergy]
  rw [he, norm_add_sq_real, norm_add_sq_real, hi, mul_inv]
  change s * ‖F‖ ^ 2 + s⁻¹ * ‖Y‖ ^ 2 + _ + _ ≤ _ + δ * (s * ‖F‖ ^ 2 + s⁻¹ * ‖Y‖ ^ 2) +
    s⁻¹ * δ⁻¹ * ‖Z‖ ^ 2
  linarith only [mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hs.le),
    show 0 ≤ s * ‖A‖ ^ 2 by positivity, show 0 ≤ s⁻¹ * ‖R‖ ^ 2 by positivity,
    show 0 ≤ δ * s * ‖F‖ ^ 2 by positivity]

private theorem integrable_energy {F J : Ω → EdgeField U} (n l : ℕ)
    (hf : MemLp F 2 (law D)) (hj : MemLp J 2 (law D)) (s : ℝ) :
    Integrable (fun ω => Perturbation.streamEnergy s
      (streamOperator U (stationaryFaceRestriction D U (dyadicInterval D n l) ω)) (F ω) (J ω))
      (law D) :=
  ((hf.integrable_norm_pow' (p := 2)).const_mul s).add
    (((hj.sub (memLp_operator n l hf)).integrable_norm_pow' (p := 2)).const_mul s⁻¹)

/-- Only the product of the two lower increments contributes to the loss. -/
theorem lower_cutoff_comparison {s δ M K : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hni : n ≤ i) (hil : i ≤ l)
    (hb : ∀ x, LowerCentered D i l (spatialReal D (dyadicInterval D n i) x))
    {F J A C : Ω → EdgeField U}
    (hF : UpperEdge D i l F) (hJ : UpperEdge D i l J)
    (ha : MemLp A 2 (law D)) (hc : MemLp C 2 (law D))
    (hA : LowerEdge D i l A) (hC : LowerEdge D i l C) :
    let g := stationaryFaceRestriction D U (dyadicInterval D i l)
    let b := stationaryFaceRestriction D U (dyadicInterval D n i)
    let f := stationaryFaceRestriction D U (dyadicInterval D n l)
    let E := fun ω => Perturbation.streamEnergy s (streamOperator U (g ω)) (F ω) (J ω)
    (∫ ω, E ω ∂law D) ≤ M →
    (∫ ω, ‖streamOperator U (b ω) (A ω)‖ ^ 2 ∂law D) ≤ K * s * δ ^ 2 →
    (∫ ω, E ω ∂law D) ≤ (∫ ω, Perturbation.streamEnergy s (streamOperator U (f ω))
      (F ω + A ω) (J ω + C ω) ∂law D) + (M + K) * δ := by
  intro g b f E hM hK
  let Y (ω : Ω) := J ω - streamOperator U (g ω) (F ω)
  let T (ω : Ω) := streamOperator U (g ω) (Y ω)
  let G (ω : Ω) := streamOperator U (b ω) (F ω)
  have hY : UpperEdge D i l Y := hJ.sub (hF.applyK hil)
  have hT : UpperEdge D i l T := hY.applyK hil
  have hG : MemLp G 2 (law D) := memLp_operator n i hF.1
  have h₁ := inner_integrable hF.1 ha
  have h₂ := inner_integrable hY.1 hc
  have h₃ := inner_integrable hT.1 ha
  have h₄ := inner_integrable hY.1 hG
  have hE : Integrable E (law D) := integrable_energy i l hF.1 hJ.1 s
  have hE' := integrable_energy n l (hF.1.add ha) (hJ.1.add hc) s
  have hZ := (memLp_operator n i ha).integrable_norm_pow' (p := 2)
  have hleft := (hE.add (h₁.const_mul (2*s))).add (((h₂.add h₃).sub h₄).const_mul (2*s⁻¹))
  have hright := (hE'.add (hE.const_mul δ)).add (hZ.const_mul (s * δ)⁻¹)
  have hh := integral_mono_ae hleft hright (by
    have he : ∀ᵐ ω ∂law D, f ω = fun x => b ω x + g ω x := by
      unfold f
      rw [← dyadicInterval_add D hni hil]
      have he' := field_add (dyadicInterval D n i) (dyadicInterval D i l) 1 1
      simp only [Complex.ofReal_one, one_smul] at he'
      filter_upwards [he'] with ω hω
      exact congrArg (fun k : Lattice → ℝ => fun x : Face U => k (x.1.val,x.2.val)) hω
    filter_upwards [he] with ω hω
    change _ ≤ Perturbation.streamEnergy s (streamOperator U (f ω)) _ _ + _ + _
    rw [hω]
    exact pointwise_comparison hs hδ (g ω) (b ω) (F ω) (J ω) (A ω) (C ω))
  erw [integral_add (hE.add (h₁.const_mul (2*s))) (((h₂.add h₃).sub h₄).const_mul (2*s⁻¹)), integral_add hE (h₁.const_mul (2*s)), integral_const_mul (2*s), integral_const_mul (2*s⁻¹),
    integral_sub (h₂.add h₃) h₄, integral_add h₂ h₃, hF.inner_zero hA, hY.inner_zero hC,
    hT.inner_zero hA, hY.inner_low_operator_zero hF
      (g := b) (fun x => hb (x.1.val,x.2.val))] at hh
  erw [integral_add (hE'.add (hE.const_mul δ)) (hZ.const_mul (s * δ)⁻¹), integral_add hE' (hE.const_mul δ), integral_const_mul δ, integral_const_mul (s * δ)⁻¹] at hh
  simp only [mul_zero, add_zero, sub_zero] at hh
  refine hh.trans ?_
  rw [add_assoc, add_mul]
  refine add_le_add le_rfl (add_le_add (by rw [mul_comm δ]; exact mul_le_mul_of_nonneg_right hM hδ.le) ?_)
  refine (mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ (s * δ)⁻¹)).trans_eq ?_
  field_simp

end
end SquareIce.FiniteCell.ShortInterval
