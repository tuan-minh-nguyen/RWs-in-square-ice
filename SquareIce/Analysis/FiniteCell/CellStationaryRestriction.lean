import SquareIce.Analysis.FiniteCell.CellEdgeMoments
import SquareIce.Analysis.Comparison.CelwideScalarTrial

/-! # Restriction of stationary fields to the finite weighted edge space -/

set_option autoImplicit false

open MeasureTheory InnerProductSpace
open scoped BigOperators ENNReal InnerProductSpace InnerProduct

namespace SquareIce.CellGrid.Rect

open InfiniteVolume PhaseAugmented PhaseAugmented.StreamResolvent
open Analysis.O3CelwideScalarTrial Analysis.O3WideCorrectorNativeBoundaryTransport

noncomputable section

/-- Restrict the two stationary rows to the positive edges of the cell. -/
def stationaryRestriction (D : StationaryModel) (U : Rect)
    (u : PiLp 2 (fun _ : Fin 2 => phaseH D)) (ω : Ω) : EdgeField U
  | Sum.inl e => spatialReal D (u 0) (e.1.val, e.2.val) ω
  | Sum.inr e => spatialReal D (u 1) (e.1.val, e.2.val) ω

theorem memLp_stationaryRestriction (D : StationaryModel) (U : Rect)
    (u : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    MemLp (stationaryRestriction D U u) 2 (law D) := by
  have h (e : Edge U) : MemLp (fun ω => stationaryRestriction D U u ω e) 2 (law D) := by
    cases e with
    | inl e => exact memLp_spatialReal D (u 0) (e.1.val, e.2.val)
    | inr e => exact memLp_spatialReal D (u 1) (e.1.val, e.2.val)
  exact memLp_edgeField_two_of_coordinates U _ h

private theorem spatial_pairing (D : StationaryModel) (u v : phaseH D) (z : Lattice)
    (hu : ∀ᵐ ω ∂law D, (u ω).im = 0) :
    (∫ ω, spatialReal D u z ω * spatialReal D v z ω ∂law D) = (⟪u, v⟫_ℂ).re := by
  rw [L2.inner_def]
  have hmem := L2.integrable_inner (𝕜 := ℂ) u v
  have hRe :
      (∫ ω, (u ω).re * (v ω).re ∂law D) = (∫ ω, ⟪u ω, v ω⟫_ℂ ∂law D).re := by
    change _ = Complex.reCLM (∫ ω, ⟪u ω, v ω⟫_ℂ ∂law D)
    rw [← Complex.reCLM.integral_comp_comm hmem]
    apply integral_congr_ae
    filter_upwards [hu] with ω hw
    simp [RCLike.inner_apply, Complex.mul_re, hw]
    ring
  exact (MeasurePreserving.integral_comp' (f := augTranslateEquiv z)
    (measurePreserving_augTranslate D z) (fun ω => (u ω).re * (v ω).re)).trans hRe

/-- The stationary inner product is the expected weighted inner product on
every rectangle. Each direction has total edge weight equal to the area. -/
theorem integral_inner_stationaryRestriction
    (D : StationaryModel) (U : Rect) (u v : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hu : ∀ i, ∀ᵐ ω ∂law D, (u i ω).im = 0) :
    (∫ ω, inner ℝ (stationaryRestriction D U u ω) (stationaryRestriction D U v ω) ∂law D) =
      (⟪u, v⟫_ℂ).re := by
  simp_rw [inner_eq_edgeInner, edgeInner]
  have h (e : Edge U) :
      Integrable (fun ω => edgeWeight U e *
        stationaryRestriction D U u ω e * stationaryRestriction D U v ω e) (law D) := by
    have h' (i : Fin 2) (z : Lattice) :
        Integrable (fun ω => edgeWeight U e * spatialReal D (u i) z ω *
          spatialReal D (v i) z ω) (law D) := by
      simpa only [mul_assoc, Pi.mul_apply] using
        ((memLp_spatialReal D (u i) z).integrable_mul
          (memLp_spatialReal D (v i) z)).const_mul (edgeWeight U e)
    cases e with
    | inl e => exact h' 0 (e.1.val, e.2.val)
    | inr e => exact h' 1 (e.1.val, e.2.val)
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun e _ => h e), Fintype.sum_sum_type]
  have hh (e : HEdge U) :
      (∫ ω, edgeWeight U (Sum.inl e) * stationaryRestriction D U u ω (Sum.inl e) *
          stationaryRestriction D U v ω (Sum.inl e) ∂law D) =
        coordWeight U.n e.2 * (⟪u 0, v 0⟫_ℂ).re := by
    simp only [stationaryRestriction, edgeWeight, mul_assoc, integral_const_mul]
    rw [spatial_pairing D _ _ _ (hu 0)]
  have hv (e : VEdge U) :
      (∫ ω, edgeWeight U (Sum.inr e) * stationaryRestriction D U u ω (Sum.inr e) *
          stationaryRestriction D U v ω (Sum.inr e) ∂law D) =
        coordWeight U.m e.1 * (⟪u 1, v 1⟫_ℂ).re := by
    simp only [stationaryRestriction, edgeWeight, mul_assoc, integral_const_mul]
    rw [spatial_pairing D _ _ _ (hu 1)]
  simp only [hh, hv, ← Finset.sum_mul, hWeight_sum, vWeight_sum,
    PiLp.inner_apply, Fin.sum_univ_two, Complex.add_re]
  field_simp [area_ne_zero U]

/-- Restriction followed by the real (L^2) identification is linear. -/
def stationaryRestrictionLp (D : StationaryModel) (U : Rect) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) →ₗ[ℝ] Lp (EdgeField U) 2 (law D) where
  toFun u := (memLp_stationaryRestriction D U u).toLp (stationaryRestriction D U u)
  map_add' u v := by
    have h (i : Fin 2) (z : Lattice) :
        spatialReal D ((u + v) i) z =ᵐ[law D]
          fun ω => spatialReal D (u i) z ω + spatialReal D (v i) z ω := by
      simp only [PiLp.add_apply]
      filter_upwards [ae_comp (measurePreserving_augTranslate D z) (Lp.coeFn_add (u i) (v i))]
        with ω hω
      simp only [spatialReal, spatial, hω, Pi.add_apply, Complex.add_re]
    have he (e : Edge U) : ∀ᵐ ω ∂law D,
        stationaryRestriction D U (u + v) ω e =
          stationaryRestriction D U u ω e + stationaryRestriction D U v ω e := by
      cases e with
      | inl e => exact h 0 (e.1.val, e.2.val)
      | inr e => exact h 1 (e.1.val, e.2.val)
    apply Lp.ext
    rw [← MemLp.toLp_add]
    filter_upwards [(memLp_stationaryRestriction D U (u + v)).coeFn_toLp,
      ((memLp_stationaryRestriction D U u).add (memLp_stationaryRestriction D U v)).coeFn_toLp,
      ae_all_iff.mpr he] with ω h₁ h₂ h₃
    rw [h₁, h₂]
    exact funext h₃
  map_smul' t u := by
    have h (i : Fin 2) (z : Lattice) :
        spatialReal D ((t • u) i) z =ᵐ[law D]
          fun ω => t * spatialReal D (u i) z ω := by
      simp only [PiLp.smul_apply]
      filter_upwards [ae_comp (measurePreserving_augTranslate D z) (Lp.coeFn_smul t (u i))]
        with ω hω
      simp only [spatialReal, spatial, hω, Pi.smul_apply, Complex.smul_re, smul_eq_mul]
    have he (e : Edge U) : ∀ᵐ ω ∂law D,
        stationaryRestriction D U (t • u) ω e = t * stationaryRestriction D U u ω e := by
      cases e with
      | inl e => exact h 0 (e.1.val, e.2.val)
      | inr e => exact h 1 (e.1.val, e.2.val)
    apply Lp.ext
    rw [← MemLp.toLp_const_smul]
    filter_upwards [(memLp_stationaryRestriction D U (t • u)).coeFn_toLp,
      ((memLp_stationaryRestriction D U u).const_smul t).coeFn_toLp,
      ae_all_iff.mpr he] with ω h₁ h₂ h₃
    simp only [RingHom.id_apply] at ⊢
    rw [h₁, h₂]
    exact funext h₃

theorem coeFn_stationaryRestrictionLp (D : StationaryModel) (U : Rect)
    (u : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    stationaryRestrictionLp D U u =ᵐ[law D] stationaryRestriction D U u :=
  (memLp_stationaryRestriction D U u).coeFn_toLp

theorem inner_stationaryRestrictionLp
    (D : StationaryModel) (U : Rect) (u v : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hu : ∀ i, ∀ᵐ ω ∂law D, (u i ω).im = 0) :
    inner ℝ (stationaryRestrictionLp D U u) (stationaryRestrictionLp D U v) =
      (⟪u, v⟫_ℂ).re := by
  rw [L2.inner_def, ← integral_inner_stationaryRestriction D U u v hu]
  apply integral_congr_ae
  filter_upwards [coeFn_stationaryRestrictionLp D U u, coeFn_stationaryRestrictionLp D U v]
    with ω h₁ h₂
  rw [h₁, h₂]

theorem norm_sq_stationaryRestrictionLp
    (D : StationaryModel) (U : Rect) (u : PiLp 2 (fun _ : Fin 2 => phaseH D))
    (hu : ∀ i, ∀ᵐ ω ∂law D, (u i ω).im = 0) :
    ‖stationaryRestrictionLp D U u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stationaryRestrictionLp D U u u hu]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

end
end SquareIce.CellGrid.Rect
