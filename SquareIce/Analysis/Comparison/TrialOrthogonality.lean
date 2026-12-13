import SquareIce.Analysis.Comparison.TrialCentering
import SquareIce.Analysis.Comparison.TrialSymmetryEnergy

/-! # Orthogonality of the lower increments and the upper trial fields -/

set_option autoImplicit false
set_option maxHeartbeats 185000

open MeasureTheory Set InnerProductSpace
open scoped BigOperators InnerProductSpace ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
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

open TrialSymmetry
variable {D : StationaryModel} {n i l : ℕ} {U : Rect} {F J : Ω → EdgeField U}

local instance (U : Rect) : MeasurableSpace (EdgeField U) := borel _
local instance (U : Rect) : BorelSpace (EdgeField U) := ⟨rfl⟩

/-- An upper trial field with finite second moment. -/
def UpperEdge (D : StationaryModel) (i l : ℕ) (F : Ω → EdgeField U) : Prop :=
  MemLp F 2 (law D) ∧ ∃ f : (↥(Finset.Ico i l) → Lattice → ℝ) → EdgeField U,
    Measurable f ∧ F =ᵐ[law D] fun ω => f (upperFields i l ω)

theorem UpperEdge.const (V : EdgeField U) : UpperEdge D i l (fun _ => V) :=
  ⟨memLp_const _, fun _ => V, measurable_const, Filter.EventuallyEq.rfl⟩

theorem UpperEdge.sub (h : UpperEdge D i l F) (h' : UpperEdge D i l J) :
    UpperEdge D i l (fun ω => F ω - J ω) := by
  obtain ⟨hf,f,hfm,he⟩ := h
  obtain ⟨hj,g,hgm,he'⟩ := h'
  exact ⟨hf.sub hj, _, hfm.sub hgm, he.sub he'⟩

private theorem measurable_action {V : Type} [MeasurableSpace V]
    {a : V → Face U → ℝ} {f : V → EdgeField U} (ha : Measurable a) (hf : Measurable f)
    {T : (Face U → ℝ) × EdgeField U → EdgeField U} (h : Continuous T) :
    Measurable (fun y => T (a y, f y)) :=
  h.measurable.comp (ha.prodMk hf)

theorem UpperEdge.applyK (h : UpperEdge D i l F) (hil : i ≤ l) :
    UpperEdge D i l (fun ω => streamOperator U
      (stationaryFaceRestriction D U (dyadicInterval D i l) ω) (F ω)) := by
  obtain ⟨hf,f,hfm,he⟩ := h
  obtain ⟨g,hg,he'⟩ := (readsBands_increment D hil).real
  let A (y : ↥(Finset.Ico i l) → Lattice → ℝ) (x : Face U) := g y (x.1.val, x.2.val)
  have hA : Measurable A := measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp hg
  have ht : Measurable (fun y => streamOperator U (A y) (f y)) :=
    measurable_action hA hfm (continuous_streamOperator_apply U)
  refine ⟨memLp_operator i l hf, _, ht, ?_⟩
  filter_upwards [he, he'] with ω h₁ h₂
  have h₃ : stationaryFaceRestriction D U (dyadicInterval D i l) ω = A (upperFields i l ω) :=
    congrArg (fun k : Lattice → ℝ => fun x : Face U => k (x.1.val, x.2.val)) h₂
  exact congrArg₂ (fun a b => streamOperator U a b) h₃ h₁

theorem upper_gradient {v : phaseH D} (h : ReadsBands i l v) (U : Rect) (b : ℕ) (s : ℝ) :
    UpperEdge D i l (X D U b s v) := by
  obtain ⟨f,hf,he⟩ := h.real
  let T := fun y => (Real.sqrt s)⁻¹ • (s⁻¹ • smoothCutoffGradient U b y)
  have ht : Continuous T :=
    ((continuous_gradient_trial U b).const_smul s⁻¹).const_smul (Real.sqrt s)⁻¹
  exact ⟨mem_X D U b s v, _, ht.measurable.comp hf, he.mono fun _ hω => congrArg T hω⟩

theorem upper_curl {v : phaseH D} (h : ReadsBands i l v) (U : Rect) (b : ℕ) (s : ℝ) :
    UpperEdge D i l (fun ω => (Real.sqrt s)⁻¹ • potentialCurl D U b v ω) := by
  obtain ⟨f,hf,he⟩ := h.real
  let T := fun y => (Real.sqrt s)⁻¹ • smoothCutoffCurl U b y
  have ht : Continuous T := (continuous_curl_trial U b).const_smul (Real.sqrt s)⁻¹
  exact ⟨(memLp_edgeField_two_of_coordinates U _
    (memLp_smoothCutoffCurl_apply D U b v)).const_smul (Real.sqrt s)⁻¹,
    _, ht.measurable.comp hf, he.mono fun _ hω => congrArg T hω⟩

def LowerEdge (D : StationaryModel) (i l : ℕ) (J : Ω → EdgeField U) : Prop :=
  ∀ e, LowerCentered D i l (fun ω => J ω e)

theorem lower_edge_zero : LowerEdge D i l (fun _ => (0 : EdgeField U)) := by
  intro e Z _ _
  change Integrable (fun ω => (0 : ℝ) * Z ω) _ ∧ (∫ ω, (0 : ℝ) * Z ω ∂law D) = 0
  simp

theorem lower_gradient {v : phaseH D} (h : ∀ x, LowerCentered D i l (spatialReal D v x))
    (U : Rect) (b : ℕ) (s : ℝ) : LowerEdge D i l (X D U b s v) := by
  intro e
  simp only [X, potentialGradient, edgeField_smul_apply, smoothCutoffGradient_apply,
    forwardDifference, field]
  exact ((((h _).mul _).sub ((h _).mul _)).mul _).mul _

theorem lower_curl {v : phaseH D} (h : ∀ x, LowerCentered D i l (spatialReal D v x))
    (U : Rect) (b : ℕ) (s : ℝ) :
    LowerEdge D i l (fun ω => (Real.sqrt s)⁻¹ • potentialCurl D U b v ω) := by
  intro e
  cases e <;> simp only [potentialCurl, edgeField_smul_apply, smoothCutoffCurl_apply, backwardCurl,
    edgeDirection, Matrix.cons_val_zero, Matrix.cons_val_one, field] <;>
    exact (((h _).mul _).sub ((h _).mul _)).mul _

theorem UpperEdge.inner_zero (h : UpperEdge D i l F) (hj : LowerEdge D i l J) :
    (∫ ω, inner ℝ (F ω) (J ω) ∂law D) = 0 := by
  obtain ⟨hf,f,hfm,he⟩ := h
  have hs (e : Edge U) :
      Integrable (fun ω => edgeWeight U e * J ω e * F ω e) (law D) ∧
      (∫ ω, edgeWeight U e * J ω e * F ω e ∂law D) = 0 := by
    let T : EdgeField U →ₗ[ℝ] ℝ := { toFun := fun H => H e
                                     map_add' := fun _ _ => rfl
                                     map_smul' := fun _ _ => rfl }
    apply ((hj e).mul _)
    · exact ⟨_, T.continuous_of_finiteDimensional.measurable.comp hfm,
        he.mono fun _ hω => congrArg T hω⟩
    exact (eval_memLp hf e).integrable (by norm_num)
  simp_rw [show ∀ ω, inner ℝ (F ω) (J ω) = inner ℝ (J ω) (F ω) from fun _ => real_inner_comm _ _]
  change (∫ ω, edgeInner U (J ω) (F ω) ∂law D) = 0
  unfold edgeInner
  rw [integral_const_mul, integral_finsetSum _ (fun e _ => (hs e).1)]
  simp [fun e => (hs e).2]

theorem UpperEdge.inner_low_operator_zero (h : UpperEdge D i l F) (hj : UpperEdge D i l J)
    {g : Ω → Face U → ℝ} (hg : ∀ x, LowerCentered D i l (fun ω => g ω x)) :
    (∫ ω, inner ℝ (F ω) (streamOperator U (g ω) (J ω)) ∂law D) = 0 := by
  obtain ⟨hf,f,hfm,he⟩ := h
  obtain ⟨hj,j,hjm,he'⟩ := hj
  have hs (x : Face U) :
      let T (V W : EdgeField U) := faceA U V x * faceB U W x - faceB U V x * faceA U W x
      Integrable (fun ω => g ω x * T (F ω) (J ω)) (law D) ∧
      (∫ ω, g ω x * T (F ω) (J ω) ∂law D) = 0 := by
    intro T
    let A : EdgeField U →ₗ[ℝ] ℝ := { toFun := fun V => faceA U V x
                                     map_add' := fun _ _ => faceA_add _ _ _ _
                                     map_smul' := by intros; simp [faceA, edgeField_smul_apply]; ring }
    let B : EdgeField U →ₗ[ℝ] ℝ := { toFun := fun V => faceB U V x
                                     map_add' := fun _ _ => faceB_add _ _ _ _
                                     map_smul' := by intros; simp [faceB, edgeField_smul_apply]; ring }
    apply hg x
    · have ha := A.continuous_of_finiteDimensional.measurable
      have hb := B.continuous_of_finiteDimensional.measurable
      refine ⟨_, ((ha.comp hfm).mul (hb.comp hjm)).sub ((hb.comp hfm).mul (ha.comp hjm)), ?_⟩
      filter_upwards [he, he'] with ω h₁ h₂
      rw [h₁,h₂]
      rfl
    exact ((hf.continuousLinearMap_comp A.toContinuousLinearMap).integrable_mul
      (hj.continuousLinearMap_comp B.toContinuousLinearMap)).sub
      ((hf.continuousLinearMap_comp B.toContinuousLinearMap).integrable_mul
        (hj.continuousLinearMap_comp A.toContinuousLinearMap))
  simp only [streamOperator_inner, streamForm]
  rw [integral_const_mul, integral_finsetSum _ (fun x _ => (hs x).1)]
  simp [fun x => (hs x).2]

end
end SquareIce.FiniteCell.ShortInterval
