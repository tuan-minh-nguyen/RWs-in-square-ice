import SquareIce.Analysis.PlanarLongMatrixEstimate
import SquareIce.Analysis.PlanarLongTrialVariation
import SquareIce.InfiniteVolume.PhaseZeroScalarCoefficientBridge
import SquareIce.InfiniteVolume.CellHeightContinuity

/-! # Dependence of the two trial fields on the upper radius intervals -/

set_option autoImplicit false
set_option maxHeartbeats 320000

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume StationaryCellTrial PhaseAugmented PhaseAugmented.StreamResolvent
open SquareIce.FiniteCell.Grid SquareIce.FiniteCell.Response
open SquareIce.Analysis SquareIce.Analysis.RealPlanarRadiusSpectral
open SquareIce.Analysis.O3CelwideScalarTrial SquareIce.Analysis.O3CelwideSmoothCutoff
open SquareIce.Analysis.O3WideCorrectorMacroMoments
open SquareIce.Analysis.NonperiodicWalkEnergy SquareIce.Analysis.O2AveragingWeights
open SquareIce.Analysis.O2ActualBandLowFrequency O2StationaryComparison
open SquareIce.ComponentBandBridge.RealPlanarRadiusCutoff

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {D : StationaryModel} {n m l : ℕ}

/-- The full family of planar fields with radii between the two dyadic endpoints. -/
def upperFields (n l : ℕ) (ω : Ω) (i : ↥(Finset.Ico n l)) : Lattice → ℝ :=
  (phaseField (Ioc ((2 : ℝ) ^ i.val) (2 ^ (i.val + 1))) ⌈(2 : ℝ) ^ (i.val + 1)⌉₊
    (planarDyadicRadius_preimage_subset i.val)).toFun ω.2 ω.1

private def ReadsBands (n l : ℕ) (u : Lp ℂ 2 (law D)) : Prop :=
  ∀ x : Lattice, ∃ f : (↥(Finset.Ico n l) → Lattice → ℝ) → ℂ,
    Measurable f ∧ spatial D u x =ᵐ[law D] fun ω => f (upperFields n l ω)

variable {u v : Lp ℂ 2 (law D)}

private theorem ReadsBands.translate (hu : ReadsBands n l u) (z : Lattice) :
    ReadsBands n l (translateLp D 2 z u) := by
  intro x
  obtain ⟨f, hf, he⟩ := hu (z + x)
  refine ⟨f, hf, ?_⟩
  filter_upwards [PhaseAugmented.ae_comp (measurePreserving_augTranslate D x)
    (coeFn_translateLp D 2 z u), he] with ω hω h
  simp only [spatial, augTranslate_add] at *
  exact hω.trans h

private theorem ReadsBands.smul (hu : ReadsBands n l u) (c : ℂ) :
    ReadsBands n l (c • u) := by
  intro x
  obtain ⟨f, hf, he⟩ := hu x
  refine ⟨fun y => c • f y, hf.const_smul c, ?_⟩
  filter_upwards [PhaseAugmented.ae_comp (measurePreserving_augTranslate D x)
    (Lp.coeFn_smul c u), he] with ω hω h
  exact hω.trans (congrArg (c • ·) h)

private theorem ReadsBands.add (hu : ReadsBands n l u) (hv : ReadsBands n l v) :
    ReadsBands n l (u + v) := by
  intro x
  obtain ⟨f, hf, he⟩ := hu x
  obtain ⟨g, hg, he'⟩ := hv x
  refine ⟨fun y => f y + g y, hf.add hg, ?_⟩
  filter_upwards [PhaseAugmented.ae_comp (measurePreserving_augTranslate D x)
    (Lp.coeFn_add u v), he, he'] with ω hω h h'
  exact hω.trans (congrArg₂ (· + ·) h h')

private theorem ReadsBands.neg (hu : ReadsBands n l u) : ReadsBands n l (-u) := by
  simpa using hu.smul (-1)

private theorem ReadsBands.sub (hu : ReadsBands n l u) (hv : ReadsBands n l v) :
    ReadsBands n l (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add hv.neg

private theorem readsBands_sum {ι : Type} (s : Finset ι) (f : ι → Lp ℂ 2 (law D))
    (h : ∀ i ∈ s, ReadsBands n l (f i)) : ReadsBands n l (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    intro x
    refine ⟨fun _ => 0, measurable_const, ?_⟩
    exact PhaseAugmented.ae_comp (measurePreserving_augTranslate D x) (Lp.coeFn_zero _ _ _)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem readsBands_dyadic {i : ℕ} (hi : i ∈ Finset.Ico n l) :
    ReadsBands n l (planarDyadicObservable D i) := by
  intro x
  refine ⟨fun y => (y ⟨i, hi⟩ x : ℂ),
    Complex.measurable_ofReal.comp ((measurable_pi_apply x).comp (measurable_pi_apply _)), ?_⟩
  exact (coeFn_translateLp D 2 x (planarDyadicObservable D i)).symm.trans
    (AugmentedCutoffSpectral.translateLp_fieldObservable D
      (phaseField _ _ (planarDyadicRadius_preimage_subset i)) x)

private theorem ReadsBands.resolvent (hu : ReadsBands n l u) {μ : ℝ} (hμ : 0 < μ) :
    ReadsBands n l (walkResolvent D 2 μ u) := by
  intro x
  choose f hf he using hu
  refine ⟨fun y => ∑' z : Lattice, complexWalkKernel μ z * f (z + x) y,
    Measurable.tsum (fun z => measurable_const.mul (hf (z + x))), ?_⟩
  filter_upwards [PhaseAugmented.ae_comp (measurePreserving_augTranslate D x)
    (coeFn_convolutionOperator D 2 (summable_complexWalkKernel hμ) u),
    ae_all_iff.mpr he] with ω hω h
  refine hω.trans (tsum_congr fun z => ?_)
  simpa only [spatial, augTranslate_add] using congrArg (complexWalkKernel μ z * ·) (h (z + x))

private theorem readsBands_trials (D : StationaryModel) (a : ℕ) (hml : m ≤ l)
    {μ : ℝ} (hμ : 0 < μ) :
    let ψ := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
      weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
    ReadsBands n l (comparisonV D 2 μ ψ 1 0) ∧ ReadsBands n l (comparisonW D 2 μ ψ 1 0) := by
  intro ψ
  have hu : ReadsBands n l ψ := by
    apply readsBands_sum
    intro i hi
    apply readsBands_sum
    intro z _
    exact ((readsBands_dyadic (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,
      lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hml⟩)).translate z).smul _
  simp only [comparisonV, comparisonW, one_smul, zero_smul, add_zero]
  exact ⟨((((hu.translate _).sub (hu.translate _)).add (hu.translate _)).sub hu
    |>.resolvent hμ).neg, ((hu.translate _).sub (hu.translate _)).resolvent hμ⟩

private theorem ReadsBands.real (hu : ReadsBands n l u) :
    ∃ f : (↥(Finset.Ico n l) → Lattice → ℝ) → Lattice → ℝ, Measurable f ∧
      (fun ω x => spatialReal D u x ω) =ᵐ[law D] fun ω => f (upperFields n l ω) := by
  choose g hg he using hu
  refine ⟨fun y x => (g x y).re,
    measurable_pi_lambda _ (fun x => Complex.measurable_re.comp (hg x)), ?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω h
  exact funext fun x => congrArg Complex.re (h x)

private theorem readsBands_increment (D : StationaryModel) (hnl : n ≤ l) :
    ReadsBands n l (dyadicInterval D n l) := by
  have he : (∑ i ∈ Finset.Ico n l, planarDyadicObservable D i) = dyadicInterval D n l :=
    sum_planarDyadicObservable_eq_Ioc D hnl
      (show (2 : ℝ) ^ l - 2 ≤ (⌈(2 : ℝ) ^ l⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil ((2 : ℝ) ^ l)])
  rw [← he]
  exact readsBands_sum _ _ fun _ hi => readsBands_dyadic hi

private theorem continuous_edges {X : Type} [TopologicalSpace X] {U : Rect}
    (F : X → EdgeField U) (h : ∀ e, Continuous fun x => F x e) : Continuous F := by
  let T : (Edge U → ℝ) →ₗ[ℝ] EdgeField U :=
    { toFun := fun a => a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact T.continuous_of_finiteDimensional.comp (continuous_pi h)

private theorem continuous_gradient_trial (U : Rect) (w : ℕ) :
    Continuous (smoothCutoffGradient U w) := by
  apply continuous_edges
  intro e
  simp only [smoothCutoffGradient_apply, forwardDifference]
  fun_prop

private theorem continuous_curl_trial (U : Rect) (w : ℕ) :
    Continuous (smoothCutoffCurl U w) := by
  apply continuous_edges
  intro e
  simp only [smoothCutoffCurl_apply, backwardCurl]
  generalize edgeDirection e = i
  fin_cases i <;> simp <;> fun_prop

private theorem continuous_linear {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →ₗ[ℝ] Y) :
    Continuous T := T.continuous_of_finiteDimensional

private theorem continuous_normalized_block {W N r : ℕ} (hW : 0 < W) (hN : 0 < N)
    (hr : 0 < r) (q : Fin W × Fin W) (s : ℝ) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    Continuous fun x : EdgeField U × EdgeField U =>
      normalizedTileDatum s (blockMeanDatum W N r hW hN hr x.1 x.2 q) := by
  intro U
  let V := largeSquare W (N * r) hW (Nat.mul_pos hN hr)
  let e : U = V := by simp only [U, V, partitionSquare, Nat.mul_assoc]
  have hc {X Y : Rect} (e : X = Y) : Continuous fun a : EdgeField X => (e ▸ a : EdgeField Y) := by
    subst Y
    exact continuous_id
  let T : EdgeField V →ₗ[ℝ] EdgeField (smallSquare (N * r) (Nat.mul_pos hN hr)) :=
    { toFun := restrictTileEdge W (N * r) hW (Nat.mul_pos hN hr) q
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have ha := ((datumMean _).continuous_of_finiteDimensional.comp
    T.continuous_of_finiteDimensional).comp (hc e)
  have ht : Continuous (datumDiagonalScale (Real.sqrt s)) :=
    continuous_linear _
  exact (datum2Basis.reindex (finSumFinEquiv (m := 2) (n := 2))).repr.continuous.comp
    (ht.comp
      ((WithLp.prod_continuous_toLp 2 _ _).comp
        ((ha.comp continuous_fst).prodMk (ha.comp continuous_snd))))

private theorem ae_fixed_phase {X : Type} {f g : Ω → X} (σ : Phase)
    (h : f =ᵐ[law D] g) : (fun ω => f (ω, σ)) =ᵐ[D.π] fun ω => g (ω, σ) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hω
  exact (PhaseZeroScalarBridge.ae_phaseLaw_iff _).mp hω σ

private theorem measurable_residual {X Y E : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [NormedAddCommGroup E] {F J : X → E} (hF : Continuous F) (hJ : Continuous J)
    {K : Y × E → E} (hK : Continuous K) {B : E × E → Euc4} (hB : Continuous B)
    {f : (↥(Finset.Ico n l) → Lattice → ℝ) → X}
    {g : (↥(Finset.Ico n l) → Lattice → ℝ) → Y} (hf : Measurable f) (hg : Measurable g)
    {v : Ω → X} {w : Ω → Y} (hv : v =ᵐ[law D] fun ω => f (upperFields n l ω))
    (hw : w =ᵐ[law D] fun ω => g (upperFields n l ω)) (σ : Phase) :
    ∃ b : (↥(Finset.Ico n l) → Lattice → ℝ) → Euc4, Measurable b ∧
      (fun ω => B (F (v (ω, σ)), J (v (ω, σ)) - K (w (ω, σ), F (v (ω, σ))))) =ᵐ[D.π]
        fun ω => b (upperFields n l (ω, σ)) := by
  let A (z : X × Y) := B (F z.1, J z.1 - K (z.2, F z.1))
  have hA : Continuous A := hB.comp ((hF.comp continuous_fst).prodMk
    ((hJ.comp continuous_fst).sub (hK.comp (continuous_snd.prodMk (hF.comp continuous_fst)))))
  refine ⟨fun y => A (f y, g y), hA.measurable.comp (hf.prodMk hg), ?_⟩
  filter_upwards [ae_fixed_phase σ hv, ae_fixed_phase σ hw] with ω h₁ h₂
  exact congrArg A (congrArg₂ Prod.mk h₁ h₂)

private theorem upper_block_data {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    (hnl : n ≤ l) (s : ℝ) (hu : ReadsBands n l u)
    (F J : (Lattice → ℝ) → EdgeField (largeSquare (W * N) r (Nat.mul_pos hW hN) hr))
    (hF : Continuous F) (hJ : Continuous J) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let R : ℝ := 2 ^ n
    let L : ℝ := 2 ^ l
    let T := planarChangedCellTileData (Nat.mul_pos hW hN) hr 0
      (show R ≤ L from pow_le_pow_right₀ (by norm_num) hnl)
      (show L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil L])
    let v := fun ω z => spatialReal D u z ω
    let Y := fun ω => J (v ω) - streamOperator U ((T ω).newField - (T ω).oldField) (F (v ω))
    let Z := fun q ω => normalizedTileDatum s (blockMeanDatum W N r hW hN hr (F (v ω)) (Y ω) q)
    ∀ q σ, ∃ f : (↥(Finset.Ico n l) → Lattice → ℝ) → Euc4, Measurable f ∧
      (fun ω => Z q (ω, σ)) =ᵐ[D.π] fun ω => f (upperFields n l (ω, σ)) := by
  intro U R L T v Y Z q σ
  obtain ⟨f, hf, he⟩ := hu.real
  obtain ⟨g, hg, he'⟩ := (readsBands_increment D hnl).real
  let A (y : ↥(Finset.Ico n l) → Lattice → ℝ) (i : Face U) := g y (i.1.val, i.2.val)
  have hA : Measurable A := measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp hg
  have hψ : (fun ω => (T ω).newField - (T ω).oldField) =ᵐ[law D]
      fun ω => A (upperFields n l ω) := by
    refine (ae_dyadicInterval_eq_changedCell D hnl (Nat.mul_pos hW hN) hr).symm.trans ?_
    filter_upwards [he'] with ω h
    exact congrArg (fun k : Lattice → ℝ => fun i : Face U => k (i.1.val, i.2.val)) h
  exact measurable_residual hF hJ (continuous_streamOperator_apply U)
    (continuous_normalized_block hW hN hr q s) hf hA he hψ σ

/-- Both normalized block data are measurable in the disjoint dyadic
intervals above the intermediate radius, for every checkerboard phase. -/
theorem planar_trial_upper_block_data {W N r : ℕ} (hW : 0 < W) (hN : 0 < N) (hr : 0 < r)
    (D : StationaryModel) (hnl : n ≤ l) (hml : m ≤ l) (a b : ℕ) (s : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    let U := largeSquare (W * N) r (Nat.mul_pos hW hN) hr
    let R : ℝ := 2 ^ n
    let L : ℝ := 2 ^ l
    let T := planarChangedCellTileData (Nat.mul_pos hW hN) hr 0
      (show R ≤ L from pow_le_pow_right₀ (by norm_num) hnl)
      (show L - 2 ≤ (⌈L⌉₊ : ℝ) + 1 by linarith [Nat.le_ceil L])
    let t := (Real.sqrt s)⁻¹
    let u := ∑ j ∈ Finset.Ico n m, ∑ z ∈ covarianceBox ⌊averagingRadius a j⌋₊,
      weights ⌊averagingRadius a j⌋₊ z • translateLp D 2 z (planarDyadicObservable D j)
    let v := comparisonV D 2 μ u 1 0
    let w := comparisonW D 2 μ u 1 0
    let f (ω : Ω) := smoothCutoffGradient U b (fun z => spatialReal D v z ω)
    let j (ω : Ω) := smoothCutoffCurl U b (fun z => spatialReal D w z ω)
    let e := constantField U ![1, 0]
    ∀ F J : Ω → EdgeField U,
    (F = (fun _ => t • e) ∧ J = (fun ω => t • j ω)) ∨
    (F = (fun ω => t • (s⁻¹ • f ω)) ∧ J = (fun _ => Real.sqrt s • e)) →
    let Y := fun ω => J ω - streamOperator U ((T ω).newField - (T ω).oldField) (F ω)
    let Z := fun q ω => normalizedTileDatum s (blockMeanDatum W N r hW hN hr (F ω) (Y ω) q)
    ∀ q σ, ∃ f : (↥(Finset.Ico n l) → Lattice → ℝ) → Euc4, Measurable f ∧
      (fun ω => Z q (ω, σ)) =ᵐ[D.π] fun ω => f (upperFields n l (ω, σ)) := by
  intro U R L T t u v w f j e F J h
  obtain ⟨hv, hw⟩ := readsBands_trials (n := n) D a hml hμ
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact upper_block_data hW hN hr hnl s hw (fun _ => t • e)
      (fun y => t • smoothCutoffCurl U b y) continuous_const
      ((continuous_curl_trial U b).const_smul t)
  · exact upper_block_data hW hN hr hnl s hv
      (fun y => t • (s⁻¹ • smoothCutoffGradient U b y)) (fun _ => Real.sqrt s • e)
      (((continuous_gradient_trial U b).const_smul s⁻¹).const_smul t) continuous_const

end
end SquareIce.FiniteCell.ShortInterval
