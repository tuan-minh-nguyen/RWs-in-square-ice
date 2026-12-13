import SquareIce.Analysis.Comparison.LongTrialVariation
import SquareIce.Analysis.Comparison.LongMatrixEstimate

/-! # Symmetries of the two planar comparison potentials -/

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

/-- A symmetry of the law together with its action on translations and heights. -/
structure Symmetry (D : StationaryModel) where
  act : Ω → Ω
  mp : MeasurePreserving act (law D) (law D)
  point : Lattice → Lattice
  twice : Function.Involutive point
  shifts : ∀ z ω, augTranslate z (act ω) = act (augTranslate (point z) ω)
  sign : ℂ
  height : ∀ I M, I ⊆ Iic ((M : ℕ) + 1 : ℝ) → ∀ ω,
    (phaseValue I M (act ω).2 0 (act ω).1 : ℂ) = sign * (phaseValue I M ω.2 0 ω.1 : ℂ)
  box : ∀ r z, z ∈ covarianceBox r → point z ∈ covarianceBox r
  weight : ∀ r z, weights r (point z) = weights r z

def reversal (P : E1.BalancedPlaneLimit) : Symmetry P.model where
  act ω := (SquareIce.reverse ω.1, ω.2)
  mp := P.measurePreserving_reverse.prod (MeasurePreserving.id phaseLaw)
  point := id
  twice _ := rfl
  shifts _ _ := rfl
  sign := -1
  height _ _ h ω := by
    rw [phaseValue_reverse h, Complex.ofReal_neg, neg_one_mul]
  box _ _ h := h
  weight _ _ := rfl

def transposition (P : E1.BalancedPlaneLimit) : Symmetry P.model where
  act ω := (transposeEnvironment ω.1, ω.2)
  mp := P.measurePreserving_transpose.prod (MeasurePreserving.id phaseLaw)
  point := swapPoint
  twice := swapPoint_involutive
  shifts z ω := by
    apply Prod.ext
    · change translate z (transposeEnvironment ω.1) =
        transposeEnvironment (translate (swapPoint z) ω.1)
      rw [transposeEnvironment_translate, swapPoint_involutive]
    · simp [augTranslate, phaseIncrement, swapPoint, add_comm]
  sign := -1
  height _ _ h ω := by
    have h₀ := phaseValue_transpose h ω.2 0 ω.1
    rw [show swapPoint (0 : Lattice) = 0 from rfl] at h₀
    rw [h₀, Complex.ofReal_neg, neg_one_mul]
  box r z hz := (covarianceBox_image_swapPoint r) ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩
  weight r z := (weights_symmetries r z.1 z.2).2.2

def reflection (P : E1.BalancedPlaneLimit) : Symmetry P.model where
  act ω := (reflectEnvironment ω.1, ω.2)
  mp := P.measurePreserving_reflect.prod (MeasurePreserving.id phaseLaw)
  point := reflectPoint
  twice := reflectPoint_involutive
  shifts z ω := by
    apply Prod.ext
    · change translate z (reflectEnvironment ω.1) =
        reflectEnvironment (translate (reflectPoint z) ω.1)
      rw [reflectEnvironment_translate, reflectPoint_involutive]
    · have h : ∀ a : Phase, -a = a := by decide
      simp [augTranslate, phaseIncrement, reflectPoint, h]
  sign := 1
  height _ _ h ω := by
    have h₀ := phaseValue_reflect h ω.2 0 ω.1
    rw [show reflectPoint (0 : Lattice) = 0 by simp [reflectPoint]] at h₀
    rw [h₀, one_mul]
  box r z hz := by
    change z ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r) at hz
    change reflectPoint z ∈ (Finset.Icc (-(r : ℤ)) r ×ˢ Finset.Icc (-(r : ℤ)) r)
    simp only [reflectPoint, Finset.mem_product, Finset.mem_Icc] at *
    omega
  weight r z := (weights_symmetries r z.1 z.2).1

def Symmetry.pull (T : Symmetry D) : phaseH D →ₗᵢ[ℂ] phaseH D :=
  Lp.compMeasurePreservingₗᵢ ℂ T.act T.mp

theorem Symmetry.coe_pull (T : Symmetry D) (u : phaseH D) :
    T.pull u =ᵐ[law D] fun ω => u (T.act ω) := Lp.coeFn_compMeasurePreserving u T.mp

theorem Symmetry.shift (T : Symmetry D) (z : Lattice) (u : phaseH D) :
    T.pull (translateLp D 2 z u) = translateLp D 2 (T.point z) (T.pull u) := by
  apply Lp.ext
  filter_upwards [T.coe_pull (translateLp D 2 z u), ae_comp T.mp (coeFn_translateLp D 2 z u),
    coeFn_translateLp D 2 (T.point z) (T.pull u),
    ae_comp (measurePreserving_augTranslate D (T.point z)) (T.coe_pull u)]
      with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, T.shifts]

theorem Symmetry.observable (T : Symmetry D) {I : Set ℝ} {K : ℕ}
    (h : I ⊆ Iic ((K : ℝ) + 1)) :
    T.pull (RealRadiusCutoffSpectral.observable D I K h) = T.sign • RealRadiusCutoffSpectral.observable D I K h := by
  have ho := translateLp_observable D h 0
  rw [translateLp_zero] at ho
  apply Lp.ext
  filter_upwards [T.coe_pull (RealRadiusCutoffSpectral.observable D I K h), ae_comp T.mp ho, ho,
    Lp.coeFn_smul T.sign (RealRadiusCutoffSpectral.observable D I K h)] with ω h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄, Pi.smul_apply, h₃]
  exact T.height I K h ω

def core (D : StationaryModel) (a n m : ℕ) : phaseH D :=
  ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
    weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)

theorem Symmetry.core_eq (T : Symmetry D) (a n m : ℕ) :
    T.pull (core D a n m) = T.sign • core D a n m := by
  unfold core
  rw [map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hu : T.pull (planarDyadicObservable D j) = T.sign • planarDyadicObservable D j :=
    T.observable (planarDyadicRadius_preimage_subset j)
  simp only [map_sum, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, T.shift, hu, Finset.smul_sum]
  refine Finset.sum_bij (fun z _ => T.point z) (T.box _) ?_ ?_ ?_
  · intro z _ y _ h
    exact T.twice.injective h
  · intro z hz
    exact ⟨T.point z, T.box _ _ hz, T.twice z⟩
  · intro z _
    rw [T.weight, smul_comm]

theorem Symmetry.band (T : Symmetry D) (n l : ℕ) :
    T.pull (dyadicInterval D n l) = T.sign • dyadicInterval D n l := by
  unfold dyadicInterval planarObservable
  exact T.observable _

private theorem commute_walk {μ : ℝ} (hμ : 0 < μ) (A : phaseH D →ₗᵢ[ℂ] phaseH D)
    (hc : ∀ u, A (phaseDirichlet D 2 u) = phaseDirichlet D 2 (A u)) (u : phaseH D) :
    A (walkResolvent D 2 μ u) = walkResolvent D 2 μ (A u) := by
  let v := walkResolvent D 2 μ u
  have h : phaseMassiveOperator D 2 μ (A v) = A (phaseMassiveOperator D 2 μ v) := by
    simp only [phaseMassiveOperator, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_add, map_smul, hc]
  dsimp only [v] at h
  rw [phaseMassiveOperator_walkResolvent_apply D 2 hμ] at h
  exact (walkResolvent_phaseMassiveOperator_apply D 2 hμ _).symm.trans
    (congrArg (walkResolvent D 2 μ) h)

theorem shift_walk {μ : ℝ} (hμ : 0 < μ) (x : Lattice) (u : phaseH D) :
    translateLp D 2 x (walkResolvent D 2 μ u) = walkResolvent D 2 μ (translateLp D 2 x u) := by
  apply commute_walk hμ
  intro v
  simp only [phaseDirichlet, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_sub, map_smul, ← translateLp_add, add_comm x]

variable (P : E1.BalancedPlaneLimit) {μ : ℝ}

private theorem reverse_walk (hμ : 0 < μ) (u : phaseH P.model) :
    (reversal P).pull (walkResolvent P.model 2 μ u) =
      walkResolvent P.model 2 μ ((reversal P).pull u) := by
  apply commute_walk hμ
  intro v
  simp only [phaseDirichlet, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, map_smul, Symmetry.shift]
  rfl

private theorem transpose_walk (hμ : 0 < μ) (u : phaseH P.model) :
    (transposition P).pull (walkResolvent P.model 2 μ u) =
      walkResolvent P.model 2 μ ((transposition P).pull u) := by
  apply commute_walk hμ
  intro v
  have h₀ : (transposition P).point (step 0) = step 1 := rfl
  have h₁ : (transposition P).point (step 1) = step 0 := rfl
  have h₂ : (transposition P).point (-step 0) = -step 1 := rfl
  have h₃ : (transposition P).point (-step 1) = -step 0 := rfl
  simp only [phaseDirichlet, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, map_smul, Symmetry.shift, h₀, h₁, h₂, h₃]
  abel

private theorem reflect_walk (hμ : 0 < μ) (u : phaseH P.model) :
    (reflection P).pull (walkResolvent P.model 2 μ u) =
      walkResolvent P.model 2 μ ((reflection P).pull u) := by
  apply commute_walk hμ
  intro v
  have h₀ : (reflection P).point (step 0) = -step 0 := rfl
  have h₁ : (reflection P).point (step 1) = step 1 := rfl
  have h₂ : (reflection P).point (-step 0) = step 0 := rfl
  have h₃ : (reflection P).point (-step 1) = -step 1 := rfl
  simp only [phaseDirichlet, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    LinearIsometry.coe_toContinuousLinearMap, map_sub, map_smul, Symmetry.shift, h₀, h₁, h₂, h₃]
  abel

theorem reverse_potentials (hμ : 0 < μ) (a n m : ℕ) (p q : ℂ) :
    let ψ := core P.model a n m
    (reversal P).pull (comparisonV P.model 2 μ ψ p q) = -comparisonV P.model 2 μ ψ p q ∧
    (reversal P).pull (comparisonW P.model 2 μ ψ p q) = -comparisonW P.model 2 μ ψ p q := by
  intro ψ
  have hu : (reversal P).pull ψ = -ψ := by
    unfold ψ
    rw [Symmetry.core_eq, show (reversal P).sign = -1 from rfl, neg_one_smul]
  have h (z : Lattice) : (reversal P).point z = z := rfl
  simp only [comparisonV, comparisonW, phaseForcingOne, phaseForcingTwo, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap, map_neg, reverse_walk P hμ,
    map_add, map_smul, map_sub, Symmetry.shift, h, hu]
  constructor <;> module

theorem transpose_potentials (hμ : 0 < μ) (a n m : ℕ) :
    let ψ := core P.model a n m
    (transposition P).pull (comparisonV P.model 2 μ ψ 1 0) = comparisonV P.model 2 μ ψ 0 1 ∧
    (transposition P).pull (comparisonW P.model 2 μ ψ 1 0) = -comparisonW P.model 2 μ ψ 0 1 ∧
    (transposition P).pull (comparisonW P.model 2 μ ψ 0 1) = -comparisonW P.model 2 μ ψ 1 0 := by
  intro ψ
  have hu : (transposition P).pull ψ = -ψ := by
    unfold ψ
    rw [Symmetry.core_eq, show (transposition P).sign = -1 from rfl, neg_one_smul]
  have h₀ : (transposition P).point (step 0) = step 1 := rfl
  have h₁ : (transposition P).point (step 1) = step 0 := rfl
  have h₂ : (transposition P).point (-step 0) = -step 1 := rfl
  have h₃ : (transposition P).point (-step 1) = -step 0 := rfl
  have h₄ : (transposition P).point (-(step 0 + step 1)) = -(step 0 + step 1) := rfl
  simp only [comparisonV, comparisonW, phaseForcingOne, phaseForcingTwo, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    one_smul, zero_smul, zero_add, add_zero, map_neg, transpose_walk P hμ, map_add, map_sub,
    Symmetry.shift, hu, h₀, h₁, h₂, h₃, h₄]
  refine ⟨?_, ?_, ?_⟩ <;> abel

theorem reflect_potentials (hμ : 0 < μ) (a n m : ℕ) :
    let ψ := core P.model a n m
    let X := translateLp P.model 2 (step 0)
    (reflection P).pull (comparisonV P.model 2 μ ψ 1 0) = X (comparisonV P.model 2 μ ψ 1 0) ∧
    (reflection P).pull (comparisonV P.model 2 μ ψ 0 1) = -X (comparisonV P.model 2 μ ψ 0 1) ∧
    (reflection P).pull (comparisonW P.model 2 μ ψ 1 0) = -comparisonW P.model 2 μ ψ 1 0 ∧
    (reflection P).pull (comparisonW P.model 2 μ ψ 0 1) = comparisonW P.model 2 μ ψ 0 1 := by
  intro ψ X
  have hu : (reflection P).pull ψ = ψ := by
    unfold ψ
    rw [Symmetry.core_eq, show (reflection P).sign = 1 from rfl, one_smul]
  have h₀ : (reflection P).point (step 0) = -step 0 := rfl
  have h₁ : (reflection P).point (step 1) = step 1 := rfl
  have h₂ : (reflection P).point (-step 0) = step 0 := rfl
  have h₃ : (reflection P).point (-step 1) = -step 1 := rfl
  have h₄ : (reflection P).point (-(step 0 + step 1)) = -step 1 + step 0 := rfl
  have h₅ : -(step 0 + step 1) + step 0 = -step 1 := by abel
  simp only [X, comparisonV, comparisonW, phaseForcingOne, phaseForcingTwo, sub_apply, add_apply,
    ContinuousLinearMap.id_apply, LinearIsometry.coe_toContinuousLinearMap,
    one_smul, zero_smul, zero_add, add_zero, map_neg, reflect_walk P hμ, shift_walk hμ, map_add,
    map_sub, Symmetry.shift, hu, h₀, h₁, h₂, h₃, h₄, ← translateLp_add, neg_add_cancel,
    translateLp_zero, h₅]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | abel

/-- A composition with a symmetry and a translation, evaluated on the whole lattice. -/
theorem Symmetry.real (T : Symmetry D) (x d : Lattice) (c : ℝ) {u v : phaseH D}
    (h : T.pull u = (c : ℂ) • translateLp D 2 d v) :
    ∀ᵐ ω ∂law D, ∀ z, spatialReal D u z (T.act (augTranslate x ω)) =
      c * spatialReal D v (d + T.point z + x) ω := by
  have hp (z : Lattice) := (measurePreserving_augTranslate D (T.point z)).comp
    (measurePreserving_augTranslate D x)
  apply ae_all_iff.2
  intro z
  have hh := T.coe_pull u
  rw [h] at hh
  filter_upwards [ae_comp (hp z) hh,
    ae_comp (hp z) (Lp.coeFn_smul (c : ℂ) (translateLp D 2 d v)),
    ae_comp (hp z) (coeFn_translateLp D 2 d v)] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₂ h₃
  simp only [spatialReal, spatial, T.shifts, ← h₁, h₂, Pi.smul_apply, h₃, augTranslate_add,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem Symmetry.real_zero (T : Symmetry D) (c : ℝ) {u v : phaseH D}
    (h : T.pull u = (c : ℂ) • v) :
    ∀ᵐ ω ∂law D, ∀ z, spatialReal D u z (T.act ω) = c * spatialReal D v (T.point z) ω := by
  simpa only [augTranslate_zero, zero_add, add_zero] using
    T.real 0 0 c (u := u) (v := v) (by rw [translateLp_zero]; exact h)

end
end SquareIce.Analysis.RealPlanarRadiusSpectral.TrialSymmetry
