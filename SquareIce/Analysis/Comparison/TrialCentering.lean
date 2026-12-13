import SquareIce.Analysis.Comparison.LongTrialMeasurability
import SquareIce.Analysis.Comparison.LongGauge
import SquareIce.Analysis.Comparison.LongIntermediateScales

/-! # Conditional centring of the lower dyadic intervals and their resolvents -/

set_option autoImplicit false
set_option maxHeartbeats 680000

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
open SquareIce.ComponentBandBridge SaturatedActualPhase

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {D : StationaryModel} {n i l : ℕ} {X Y : Ω → ℝ}

/-- A scalar observable of the dyadic fields above the intermediate cutoff. -/
def UpperObservable (D : StationaryModel) (i l : ℕ) (X : Ω → ℝ) : Prop :=
  ∃ f : (↥(Finset.Ico i l) → Lattice → ℝ) → ℝ, Measurable f ∧
    X =ᵐ[law D] fun ω => f (upperFields i l ω)

/-- Vanishing expectation against every integrable upper observable. -/
def LowerCentered (D : StationaryModel) (i l : ℕ) (X : Ω → ℝ) : Prop :=
  ∀ Y : Ω → ℝ, UpperObservable D i l Y → Integrable Y (law D) →
    Integrable (fun ω => X ω * Y ω) (law D) ∧ (∫ ω, X ω * Y ω ∂law D) = 0

theorem LowerCentered.congr (h : LowerCentered D i l X) (h' : X =ᵐ[law D] Y) :
    LowerCentered D i l Y := by
  intro Z hZ hi
  have he : (fun ω => X ω * Z ω) =ᵐ[law D] fun ω => Y ω * Z ω :=
    h'.mul Filter.EventuallyEq.rfl
  exact ⟨(h Z hZ hi).1.congr he, (integral_congr_ae he.symm).trans (h Z hZ hi).2⟩

theorem LowerCentered.add (h : LowerCentered D i l X) (h' : LowerCentered D i l Y) :
    LowerCentered D i l (fun ω => X ω + Y ω) := by
  intro Z hZ hi
  obtain ⟨h₁,e₁⟩ := h Z hZ hi
  obtain ⟨h₂,e₂⟩ := h' Z hZ hi
  simp only [add_mul]
  exact ⟨h₁.add h₂, by rw [integral_add h₁ h₂, e₁, e₂, add_zero]⟩

theorem LowerCentered.mul (h : LowerCentered D i l X) (c : ℝ) :
    LowerCentered D i l (fun ω => c * X ω) := by
  intro Z hZ hi
  obtain ⟨h₁,e₁⟩ := h Z hZ hi
  simp only [mul_assoc]
  exact ⟨h₁.const_mul _, by rw [integral_const_mul, e₁, mul_zero]⟩

theorem LowerCentered.sub (h : LowerCentered D i l X) (h' : LowerCentered D i l Y) :
    LowerCentered D i l (fun ω => X ω - Y ω) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (h'.mul (-1))

private theorem lower_band_centered (S : CoherentE3Input D)
    (hf : ∀ j : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt j.1 ω)
    {R L : ℝ} (hRL : R ≤ L) (hL : L ≤ (2 : ℝ) ^ i) (x : Lattice) :
    let hI : (fun r : ℝ => r + 2) ⁻¹' Ioc R L ⊆ Iic ((⌈L⌉₊ : ℝ) + 1) := by
      rw [preimage_add_two_Ioc]
      exact fun _ h => h.2.trans (by linarith [Nat.le_ceil L])
    LowerCentered D i l (fun ω => (phaseField (Ioc R L) ⌈L⌉₊ hI).toFun ω.2 ω.1 x) := by
  intro hI Y hY hi
  let G := phaseField (Ioc R L) ⌈L⌉₊ hI
  have hm : Measurable (fun ω : Ω => G.toFun ω.2 ω.1 x) :=
    measurable_from_prod_countable_left (fun σ => G.measurable_toFun σ x)
  refine ⟨hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun ω => G.norm_le ω.2 ω.1 x), ?_⟩
  obtain ⟨f, hfm, he⟩ := hY
  let Z (ω : Ω) := EuclideanSpace.single (0 : Fin 4) (Y ω)
  let I (j : ↥(Finset.Ico i l)) := Ioc ((2 : ℝ) ^ j.val) (2 ^ (j.val + 1))
  let K (j : ↥(Finset.Ico i l)) := ⌈(2 : ℝ) ^ (j.val + 1)⌉₊
  obtain ⟨hdis, hsub⟩ := planar_long_upper_intervals i l
  have hZ (σ : Phase) : ∃ F : (↥(Finset.Ico i l) → Lattice → ℝ) → Euc4, Measurable F ∧
      (fun ω => Z (ω, σ)) =ᵐ[D.π] fun ω => F (upperFields i l (ω, σ)) := by
    have hc : Continuous (EuclideanSpace.single (0 : Fin 4) : ℝ → Euc4) := by
      let T : ℝ →ₗ[ℝ] Euc4 := { toFun := EuclideanSpace.single 0
                                map_add' := by intro a b; ext j; simp; split <;> simp
                                map_smul' := by intro a b; ext j; simp }
      exact T.continuous_of_finiteDimensional
    refine ⟨_, hc.measurable.comp hfm, ?_⟩
    filter_upwards [Measure.ae_ae_of_ae_prod he] with ω hω
    exact congrArg (EuclideanSpace.single (0 : Fin 4)) ((PhaseAugmented.ae_phaseLaw_iff _).mp hω σ)
  let F (_ : Face (smallSquare 1 one_pos) → ℝ) (z : Euc4) := z 0
  have hF : ∀ g, Measurable (F g) := fun _ => (PiLp.continuous_apply 2 _ _).measurable
  have hread (g) (ω : Ω) : F g (Z ω) = Y ω := by simp [F, Z]
  have hz := integral_planarBand_mul_oldCell_upper_eq_zero S hf (smallSquare 1 one_pos) 0 x hRL
    (show L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil L])
    (show R - 2 ≤ (⌈R⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil R]) I K
    (fun j => planarDyadicRadius_preimage_subset j.val) hdis
    (fun j _ hj => lt_of_le_of_lt hL (hsub j hj)) Z hZ F hF
  simp only [hread] at hz
  exact hz hi

private def CenteredField (i l : ℕ) (u : phaseH D) : Prop :=
  (∃ B : ℝ, ∀ᵐ ω ∂law D, ‖u ω‖ ≤ B) ∧ ∀ x, LowerCentered D i l (spatialReal D u x)

variable {u v : phaseH D}

private theorem CenteredField.shift (h : CenteredField i l u) (x : Lattice) :
    CenteredField i l (translateLp D 2 x u) := by
  obtain ⟨⟨B, hB⟩, h⟩ := h
  constructor
  · refine ⟨B, ?_⟩
    filter_upwards [coeFn_translateLp D 2 x u, ae_comp (measurePreserving_augTranslate D x) hB]
      with ω h₁ h₂
    rwa [h₁]
  intro y
  apply (h (x + y)).congr
  filter_upwards [ae_comp (measurePreserving_augTranslate D y) (coeFn_translateLp D 2 x u)] with ω hω
  simp only [spatialReal, spatial, augTranslate_add, hω]

private theorem CenteredField.add (h : CenteredField i l u) (h' : CenteredField i l v) :
    CenteredField i l (u + v) := by
  obtain ⟨B, hB⟩ := h.1
  obtain ⟨C, hC⟩ := h'.1
  constructor
  · refine ⟨B + C, ?_⟩
    filter_upwards [hB, hC, Lp.coeFn_add u v] with ω h₁ h₂ hω
    rw [hω, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
  intro x
  apply ((h.2 x).add (h'.2 x)).congr
  filter_upwards [ae_comp (measurePreserving_augTranslate D x) (Lp.coeFn_add u v)] with ω hω
  simp only [spatialReal, spatial, hω, Pi.add_apply, Complex.add_re]

private theorem CenteredField.smul (h : CenteredField i l u) (c : ℝ) :
    CenteredField i l (c • u) := by
  obtain ⟨B, hB⟩ := h.1
  constructor
  · refine ⟨‖c‖ * B, ?_⟩
    filter_upwards [hB, Lp.coeFn_smul c u] with ω h₁ hω
    rw [hω, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  intro x
  apply ((h.2 x).mul c).congr
  filter_upwards [ae_comp (measurePreserving_augTranslate D x) (Lp.coeFn_smul c u)] with ω hω
  simp only [spatialReal, spatial, hω, Pi.smul_apply, Complex.smul_re, smul_eq_mul]

private theorem CenteredField.neg (h : CenteredField i l u) : CenteredField i l (-u) := by
  simpa using h.smul (-1)

private theorem CenteredField.sub (h : CenteredField i l u) (h' : CenteredField i l v) :
    CenteredField i l (u - v) := by simpa only [sub_eq_add_neg] using h.add h'.neg

private theorem centered_sum {ι : Type} (s : Finset ι) (f : ι → phaseH D)
    (h : ∀ j ∈ s, CenteredField i l (f j)) : CenteredField i l (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨⟨0, ?_⟩, fun x => ?_⟩
    · filter_upwards [Lp.coeFn_zero ℂ 2 (law D)] with ω hω
      simp only [hω, Pi.zero_apply, norm_zero, le_refl]
    have hz : LowerCentered D i l (fun _ => 0) := by
      intro Y _ _
      simp
    apply hz.congr
    filter_upwards [ae_comp (measurePreserving_augTranslate D x) (Lp.coeFn_zero ℂ 2 (law D))]
      with ω hω
    simp only [spatialReal, spatial, hω, Pi.zero_apply, Complex.zero_re]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))


private theorem CenteredField.resolvent (h : CenteredField i l u) {μ : ℝ} (hμ : 0 < μ) :
    CenteredField i l (walkResolvent D 2 μ u) := by
  obtain ⟨⟨B, hB⟩, hc⟩ := h
  let k := complexWalkKernel μ
  let a (z : Lattice) := ‖k z‖ * B
  have ha : Summable a := (summable_complexWalkKernel hμ).norm.mul_right B
  have hb (x : Lattice) : ∀ᵐ ω ∂law D, ∀ z : Lattice,
      ‖k z * spatial D u (z + x) ω‖ ≤ a z := by
    refine ae_all_iff.mpr (fun z => ?_)
    filter_upwards [ae_comp (measurePreserving_augTranslate D (z + x)) hB] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  let v := walkResolvent D 2 μ u
  have he (x : Lattice) : ∀ᵐ ω ∂law D, HasSum
      (fun z => k z * spatial D u (z + x) ω) (spatial D v x ω) := by
    filter_upwards [ae_comp (measurePreserving_augTranslate D x)
      (coeFn_convolutionOperator D 2 (summable_complexWalkKernel hμ) u), hb x] with ω hw hω
    have hs := (Summable.of_norm_bounded ha hω).hasSum
    simpa only [spatial, augTranslate_add, v, walkResolvent, hw, k] using hs
  have hv (x : Lattice) : ∀ᵐ ω ∂law D, ‖spatial D v x ω‖ ≤ ∑' z, a z := by
    filter_upwards [he x, hb x] with ω hw hω
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hω ha
    rw [← hw.tsum_eq]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hω ha)
  constructor
  · refine ⟨∑' z, a z, ?_⟩
    simpa only [spatial, augTranslate_zero] using hv 0
  intro x Y hY hi
  have hm : AEStronglyMeasurable (spatialReal D v x) (law D) :=
    Complex.continuous_re.comp_aestronglyMeasurable (memLp_spatial D v x).aestronglyMeasurable
  refine ⟨hi.bdd_mul hm ((hv x).mono fun ω hω => (Complex.abs_re_le_norm _).trans hω), ?_⟩
  let F (z : Lattice) (ω : Ω) := (k z * spatial D u (z + x) ω).re * Y ω
  have hF (z : Lattice) : Integrable (F z) (law D) ∧ (∫ ω, F z ω ∂law D) = 0 := by
    simpa only [F, k, complexWalkKernel, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, spatialReal] using
      ((hc (z + x)).mul (SquareIce.MassiveHeat.massiveWalkKernel μ z)) Y hY hi
  have H := hasSum_integral_of_dominated_convergence (F := F) (μ := law D)
    (f := fun ω => spatialReal D v x ω * Y ω) (fun z ω => a z * ‖Y ω‖)
    (fun z => (hF z).1.aestronglyMeasurable)
    (fun z => (hb x).mono fun ω hω => by
      rw [show F z ω = _ from rfl, norm_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans (hω z)) (norm_nonneg _))
    (ae_of_all _ fun ω => ha.mul_right ‖Y ω‖)
    (by simp_rw [tsum_mul_right]; exact hi.norm.const_mul _)
    ((he x).mono fun ω hω => (Complex.reCLM.hasSum hω).mul_right _)
  simp_rw [fun z => (hF z).2] at H
  exact H.unique hasSum_zero

private theorem centered_interval (S : CoherentE3Input D)
    (hf : ∀ j : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt j.1 ω)
    {j : ℕ} (hnj : n ≤ j) (hji : j ≤ i) :
    CenteredField i l (dyadicInterval D n j) := by
  let G := phaseField (Ioc ((2 : ℝ)^n) (2^j)) ⌈(2 : ℝ)^j⌉₊ (by
    rw [preimage_add_two_Ioc]
    exact fun _ h => h.2.trans (by linarith [Nat.le_ceil ((2 : ℝ)^j)]))
  have he (x : Lattice) : spatial D (dyadicInterval D n j) x =ᵐ[law D]
      fun ω => (G.toFun ω.2 ω.1 x : ℂ) :=
    (coeFn_translateLp D 2 x _).symm.trans
      (AugmentedCutoffSpectral.translateLp_fieldObservable D G x)
  constructor
  · refine ⟨G.bound, ?_⟩
    filter_upwards [he 0] with ω hω
    simp only [spatial, augTranslate_zero] at hω
    rw [hω, Complex.norm_real]
    exact G.norm_le _ _ _
  intro x
  apply (lower_band_centered (i := i) (l := l) S hf
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnj)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hji) x).congr
  filter_upwards [he x] with ω hω
  exact (congrArg Complex.re hω).symm

theorem lower_trials_centered (S : CoherentE3Input D)
    (hf : ∀ j : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt j.1 ω)
    (a : ℕ) (hni : n ≤ i) {μ : ℝ} (hμ : 0 < μ) :
    let ψ := ∑ j ∈ Finset.Ico n i, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
      weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
    (∀ x, LowerCentered D i l (spatialReal D (dyadicInterval D n i) x)) ∧
    (∀ x, LowerCentered D i l (spatialReal D (comparisonV D 2 μ ψ 1 0) x)) ∧
    (∀ x, LowerCentered D i l (spatialReal D (comparisonW D 2 μ ψ 1 0) x)) := by
  intro ψ
  have hu : CenteredField i l ψ := by
    apply centered_sum
    intro j hj
    apply centered_sum
    intro z _
    exact ((centered_interval (l := l) S hf (Nat.le_succ j) (Finset.mem_Ico.mp hj).2).shift z).smul _
  simp only [comparisonV, comparisonW, one_smul, zero_smul, add_zero]
  exact ⟨(centered_interval S hf hni le_rfl).2,
    (((((hu.shift _).sub (hu.shift _)).add (hu.shift _)).sub hu |>.resolvent hμ).neg).2,
    (((hu.shift _).sub (hu.shift _)).resolvent hμ).2⟩

end
end SquareIce.FiniteCell.ShortInterval
