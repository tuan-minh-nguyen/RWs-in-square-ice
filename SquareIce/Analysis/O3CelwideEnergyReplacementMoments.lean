import SquareIce.Analysis.O3CelwideEnergyReplacement
import SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

/-!
# Integrable finite-cell energy replacement

Coordinate `L²` control of stationary trial fields gives integrability of the
literal weighted energies, both replacement defects, and every replacement
cross term.  This is a moment/restriction result only: no conditional
orthogonality or disappearance of a cross term is asserted.
-/

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open MeasureTheory

namespace SquareIce.Analysis.O3CelwideEnergyReplacementMoments

open SquareIce SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.O3CelwideScalarTrial
open SquareIce.Analysis.O3CelwideEnergyReplacement
open SquareIce.Analysis.O3WideCorrectorNativeBoundaryTransport

noncomputable section

/-- Every coordinate of a spatial `Lp` potential used in `trialF` belongs to
that same `Lp` space.  The cutoff is an arbitrary deterministic vertex field. -/
theorem memLp_spatial_trialF_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (U : Rect)
    (χ : Vertex U → ℝ) (scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => trialF U scoef q χ
      (fun x => spatialReal D u (x.1.val, x.2.val) ω) e) p (law D) := by
  cases e with
  | inl e =>
      let x₀ : Vertex U := (e.1.castSucc, e.2)
      let x₁ : Vertex U := (e.1.succ, e.2)
      have h₁ := (memLp_spatialReal D u (x₁.1.val, x₁.2.val) (p := p)).const_mul (χ x₁)
      have h₀ := (memLp_spatialReal D u (x₀.1.val, x₀.2.val) (p := p)).const_mul (χ x₀)
      have h := (memLp_const (c := scoef ^ (-1 / 2 : ℝ) * q 0)
        (μ := law D) (p := p)).add ((h₁.sub h₀).const_mul (scoef ^ (-3 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [trialF, edgeField_add_apply, edgeField_smul_apply,
        constantField_h, gradient_h, x₀, x₁, Pi.add_apply, Pi.sub_apply]
  | inr e =>
      let x₀ : Vertex U := (e.1, e.2.castSucc)
      let x₁ : Vertex U := (e.1, e.2.succ)
      have h₁ := (memLp_spatialReal D u (x₁.1.val, x₁.2.val) (p := p)).const_mul (χ x₁)
      have h₀ := (memLp_spatialReal D u (x₀.1.val, x₀.2.val) (p := p)).const_mul (χ x₀)
      have h := (memLp_const (c := scoef ^ (-1 / 2 : ℝ) * q 1)
        (μ := law D) (p := p)).add ((h₁.sub h₀).const_mul (scoef ^ (-3 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [trialF, edgeField_add_apply, edgeField_smul_apply,
        constantField_v, gradient_v, x₀, x₁, Pi.add_apply, Pi.sub_apply]

/-- Zero extension of a deterministic cutoff times a spatial real `Lp`
potential remains coordinatewise `Lp`. -/
theorem memLp_extend_cutoff_spatialReal {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (U : Rect)
    (χ : Vertex U → ℝ) (i j : ℕ) :
    MemLp (fun ω => extendVertices U
      (fun x => χ x * spatialReal D u (x.1.val, x.2.val) ω) i j) p (law D) := by
  unfold extendVertices
  split_ifs with hi hj
  · let x : Vertex U := (⟨i, hi⟩, ⟨j, hj⟩)
    exact (memLp_spatialReal D u (x.1.val, x.2.val) (p := p)).const_mul (χ x)
  · exact memLp_const 0
  · exact memLp_const 0

/-- Every coordinate of the spatial `Lp` potential used in `trialJ` belongs to
that same `Lp` space. -/
theorem memLp_spatial_trialJ_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (D : StationaryModel) (u : Lp ℂ p (law D)) (U : Rect)
    (χ : Vertex U → ℝ) (scoef : ℝ) (q : Fin 2 → ℝ) (e : Edge U) :
    MemLp (fun ω => trialJ U scoef q χ
      (fun x => spatialReal D u (x.1.val, x.2.val) ω) e) p (law D) := by
  cases e with
  | inl e =>
      have h₁ := memLp_extend_cutoff_spatialReal D u U χ e.1.val e.2.val
      have h₀ := memLp_extend_cutoff_spatialReal D u U χ e.1.val (e.2.val - 1)
      have h := (memLp_const (c := scoef ^ (1 / 2 : ℝ) * q 0)
        (μ := law D) (p := p)).add ((h₁.sub h₀).const_mul (scoef ^ (-1 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [trialJ, edgeField_add_apply, edgeField_smul_apply,
        constantField_h, finiteBackwardCurl, Pi.add_apply, Pi.sub_apply]
  | inr e =>
      have h₁ := memLp_extend_cutoff_spatialReal D u U χ (e.1.val - 1) e.2.val
      have h₀ := memLp_extend_cutoff_spatialReal D u U χ e.1.val e.2.val
      have h := (memLp_const (c := scoef ^ (1 / 2 : ℝ) * q 1)
        (μ := law D) (p := p)).add ((h₁.sub h₀).const_mul (scoef ^ (-1 / 2 : ℝ)))
      apply (memLp_congr_ae (ae_of_all _ (fun ω => ?_))).2 h
      simp only [trialJ, edgeField_add_apply, edgeField_smul_apply,
        constantField_v, finiteBackwardCurl, Pi.add_apply, Pi.sub_apply]

/-- Coordinate `L²` control gives `L²` control in the exact weighted edge-field
norm, with the project-specific inner product. -/
theorem memLp_edgeField_two_of_coordinates
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (U : Rect)
    (F : α → EdgeField U) (hF : ∀ e, MemLp (fun a => F a e) 2 μ) :
    MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_edgeField_of_coordinates U F (fun e => (hF e).1))).2
  exact integrable_edgeField_norm_sq_of_memLp_two μ U F hF

/-- A linear map between finite-dimensional real normed spaces preserves
`L²`. -/
theorem memLp_linearMap_two {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) (K : E →ₗ[ℝ] F) :
    MemLp (fun a => K (f a)) 2 μ := by
  exact hf.continuousLinearMap_comp (LinearMap.toContinuousLinearMap K)

/-- Two `L²` functions have an integrable real inner product. -/
theorem integrable_inner_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun a => inner ℝ (f a) (g a)) μ := by
  let X := hf.toLp f
  let Y := hg.toLp g
  have h := L2.integrable_inner (𝕜 := ℝ) X Y
  apply h.congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with a hfa hga
  rw [hfa, hga]

/-- The `L²` direct sum of two `L²` fields is `L²`. -/
theorem memLp_pair_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    MemLp (fun a => FiniteCell.pair (f a) (g a)) 2 μ := by
  have hmeas : AEStronglyMeasurable (fun a => FiniteCell.pair (f a) (g a)) μ := by
    exact (WithLp.prod_continuous_toLp (p := (2 : ℝ≥0∞)) (α := E) (β := E)).comp_aestronglyMeasurable
      (hf.1.prodMk hg.1)
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have h := ((memLp_two_iff_integrable_sq_norm hf.1).1 hf).add
    ((memLp_two_iff_integrable_sq_norm hg.1).1 hg)
  apply h.congr
  filter_upwards [] with a
  simp only [FiniteCell.norm_pair_sq, Pi.add_apply]

/-- Integrability of a literal rectangular stream energy follows from `L²`
control of its two fields. -/
theorem integrable_streamEnergy_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (s : ℝ) (K : EdgeField U →ₗ[ℝ] EdgeField U)
    {F J : α → EdgeField U} (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    Integrable (fun a => FiniteCell.streamEnergy s K (FiniteCell.pair (F a) (J a))) μ := by
  have hr := (memLp_two_iff_integrable_sq_norm hF.1).1 hF
  have hres := (memLp_two_iff_integrable_sq_norm (hJ.sub (memLp_linearMap_two hF K)).1).1
    (hJ.sub (memLp_linearMap_two hF K))
  apply ((hr.const_mul s).add (hres.const_mul s⁻¹)).congr
  filter_upwards [] with a
  simp only [FiniteCell.streamEnergy, FiniteCell.withLp_fst_pair,
    FiniteCell.withLp_snd_pair, Pi.add_apply, Pi.sub_apply]


/-- The field-replacement defect is integrable whenever both old and new
fields are coordinatewise `L²`. -/
theorem integrable_fieldReplacementDefect_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (s : ℝ) (K : EdgeField U →ₗ[ℝ] EdgeField U)
    {F₀ J₀ F J : α → EdgeField U}
    (hF₀ : MemLp F₀ 2 μ) (hJ₀ : MemLp J₀ 2 μ)
    (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    Integrable (fun a => fieldReplacementDefect U s K (F₀ a) (J₀ a) (F a) (J a)) μ := by
  have hX := hF.sub hF₀
  have hY := (hJ.sub hJ₀).sub (memLp_linearMap_two hX K)
  have hXsq := (memLp_two_iff_integrable_sq_norm hX.1).1 hX
  have hYsq := (memLp_two_iff_integrable_sq_norm hY.1).1 hY
  apply ((hXsq.const_mul s).add (hYsq.const_mul s⁻¹)).congr
  filter_upwards [] with a
  simp only [fieldReplacementDefect, Pi.add_apply, Pi.sub_apply]

/-- The change-of-stream defect is integrable on the actual new field. -/
theorem integrable_streamReplacementDefect_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (s : ℝ)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) {F : α → EdgeField U}
    (hF : MemLp F 2 μ) :
    Integrable (fun a => streamReplacementDefect U s K₀ K (F a)) μ := by
  have hZ := memLp_linearMap_two hF (K - K₀)
  have hZsq := (memLp_two_iff_integrable_sq_norm hZ.1).1 hZ
  apply (hZsq.const_mul s⁻¹).congr
  filter_upwards [] with a
  simp only [streamReplacementDefect, LinearMap.sub_apply]

/-- The old residual transform is `L²`. -/
theorem memLp_residualTransform_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) {s : ℝ} (_hs : 0 < s)
    (K : EdgeField U →ₗ[ℝ] EdgeField U) {F J : α → EdgeField U}
    (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    MemLp (fun a => FiniteCell.residualTransform s _hs K (FiniteCell.pair (F a) (J a))) 2 μ := by
  have hR := (hJ.sub (memLp_linearMap_two hF K)).const_smul (Real.sqrt s⁻¹)
  exact memLp_pair_two (hF.const_smul (Real.sqrt s)) hR

/-- The scaled field-defect pair is `L²`. -/
theorem memLp_fieldDefectPair_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (s : ℝ)
    (K : EdgeField U →ₗ[ℝ] EdgeField U) {F₀ J₀ F J : α → EdgeField U}
    (hF₀ : MemLp F₀ 2 μ) (hJ₀ : MemLp J₀ 2 μ)
    (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    MemLp (fun a => fieldDefectPair U s K (F₀ a) (J₀ a) (F a) (J a)) 2 μ := by
  have hX := (hF.sub hF₀).const_smul (Real.sqrt s)
  have hY := ((hJ.sub hJ₀).sub
    (memLp_linearMap_two (hF.sub hF₀) K)).const_smul (Real.sqrt s⁻¹)
  exact memLp_pair_two hX hY

/-- The scaled stream-defect pair is `L²`. -/
theorem memLp_streamDefectPair_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) (s : ℝ)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) {F : α → EdgeField U}
    (hF : MemLp F 2 μ) :
    MemLp (fun a => streamDefectPair U s K₀ K (F a)) 2 μ := by
  have hZ := (memLp_linearMap_two hF (K - K₀)).const_smul (-Real.sqrt s⁻¹)
  exact memLp_pair_two MemLp.zero hZ

/-- Both factor-two replacement cross terms are integrable.  They are retained
verbatim, not cancelled by an unproved conditional-orthogonality assertion. -/
theorem integrable_replacementCrossTerm_two {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) {F₀ J₀ F J : α → EdgeField U}
    (hF₀ : MemLp F₀ 2 μ) (hJ₀ : MemLp J₀ 2 μ)
    (hF : MemLp F 2 μ) (hJ : MemLp J 2 μ) :
    Integrable (fun a => replacementCrossTerm U hs K₀ K (F₀ a) (J₀ a) (F a) (J a)) μ := by
  have hT := memLp_residualTransform_two U hs K₀ hF₀ hJ₀
  have hA := memLp_fieldDefectPair_two U s K₀ hF₀ hJ₀ hF hJ
  have hB := memLp_streamDefectPair_two U s K₀ K hF
  have h₁ := integrable_inner_two hT (hA.add hB)
  have h₂ := integrable_inner_two hA hB
  apply ((h₁.const_mul 2).add (h₂.const_mul 2)).congr
  filter_upwards [] with a
  simp only [replacementCrossTerm, Pi.add_apply]

/-- Expected exact cosine identity for the full field-and-stream replacement.
All four displayed summands are separately integrable, so no integral is
assigned a value by convention for lack of integrability. -/
theorem integral_streamEnergy_field_and_stream_replacement_eq_cosine
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) {F₀ J₀ F J : α → EdgeField U}
    (hF₀ : ∀ e, MemLp (fun a => F₀ a e) 2 μ)
    (hJ₀ : ∀ e, MemLp (fun a => J₀ a e) 2 μ)
    (hF : ∀ e, MemLp (fun a => F a e) 2 μ)
    (hJ : ∀ e, MemLp (fun a => J a e) 2 μ) :
    (∫ a, FiniteCell.streamEnergy s K (FiniteCell.pair (F a) (J a)) ∂μ) =
      (∫ a, FiniteCell.streamEnergy s K₀ (FiniteCell.pair (F₀ a) (J₀ a)) ∂μ) +
      (∫ a, fieldReplacementDefect U s K₀ (F₀ a) (J₀ a) (F a) (J a) ∂μ) +
      (∫ a, streamReplacementDefect U s K₀ K (F a) ∂μ) +
      (∫ a, replacementCrossTerm U hs K₀ K (F₀ a) (J₀ a) (F a) (J a) ∂μ) := by
  have hF₀w := memLp_edgeField_two_of_coordinates μ U F₀ hF₀
  have hJ₀w := memLp_edgeField_two_of_coordinates μ U J₀ hJ₀
  have hFw := memLp_edgeField_two_of_coordinates μ U F hF
  have hJw := memLp_edgeField_two_of_coordinates μ U J hJ
  have hE := integrable_streamEnergy_two U s K hFw hJw
  have hE₀ := integrable_streamEnergy_two U s K₀ hF₀w hJ₀w
  have hD := integrable_fieldReplacementDefect_two U s K₀ hF₀w hJ₀w hFw hJw
  have hS := integrable_streamReplacementDefect_two U s K₀ K hFw
  have hX := integrable_replacementCrossTerm_two U hs K₀ K hF₀w hJ₀w hFw hJw
  calc
    (∫ a, FiniteCell.streamEnergy s K (FiniteCell.pair (F a) (J a)) ∂μ) =
        ∫ a, (FiniteCell.streamEnergy s K₀ (FiniteCell.pair (F₀ a) (J₀ a)) +
          fieldReplacementDefect U s K₀ (F₀ a) (J₀ a) (F a) (J a) +
          streamReplacementDefect U s K₀ K (F a) +
          replacementCrossTerm U hs K₀ K (F₀ a) (J₀ a) (F a) (J a)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact streamEnergy_field_and_stream_replacement_eq_cosine U hs K₀ K
        (F₀ a) (J₀ a) (F a) (J a)
    _ = _ := by
      have htop := integral_add ((hE₀.add hD).add hS) hX
      have hleft := integral_add (hE₀.add hD) hS
      have hbase := integral_add hE₀ hD
      simp only [Pi.add_apply] at htop hleft hbase
      rw [htop, hleft, hbase]


/-- Expected square-root triangle bound for the same replacement.  The
square-root majorant is integrable because each residual/defect pair is `L²`;
all three mixed products remain present. -/
theorem integral_streamEnergy_field_and_stream_replacement_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (U : Rect) {s : ℝ} (hs : 0 < s)
    (K₀ K : EdgeField U →ₗ[ℝ] EdgeField U) {F₀ J₀ F J : α → EdgeField U}
    (hF₀ : ∀ e, MemLp (fun a => F₀ a e) 2 μ)
    (hJ₀ : ∀ e, MemLp (fun a => J₀ a e) 2 μ)
    (hF : ∀ e, MemLp (fun a => F a e) 2 μ)
    (hJ : ∀ e, MemLp (fun a => J a e) 2 μ) :
    (∫ a, FiniteCell.streamEnergy s K (FiniteCell.pair (F a) (J a)) ∂μ) ≤
      ∫ a, (Real.sqrt (FiniteCell.streamEnergy s K₀
          (FiniteCell.pair (F₀ a) (J₀ a))) +
        Real.sqrt (fieldReplacementDefect U s K₀ (F₀ a) (J₀ a) (F a) (J a)) +
        Real.sqrt (streamReplacementDefect U s K₀ K (F a))) ^ 2 ∂μ := by
  let T := fun a => FiniteCell.residualTransform s hs K₀ (FiniteCell.pair (F₀ a) (J₀ a))
  let A := fun a => fieldDefectPair U s K₀ (F₀ a) (J₀ a) (F a) (J a)
  let B := fun a => streamDefectPair U s K₀ K (F a)
  have hF₀w := memLp_edgeField_two_of_coordinates μ U F₀ hF₀
  have hJ₀w := memLp_edgeField_two_of_coordinates μ U J₀ hJ₀
  have hFw := memLp_edgeField_two_of_coordinates μ U F hF
  have hJw := memLp_edgeField_two_of_coordinates μ U J hJ
  have hE := integrable_streamEnergy_two U s K hFw hJw
  have hE₀ := integrable_streamEnergy_two U s K₀ hF₀w hJ₀w
  have hD := integrable_fieldReplacementDefect_two U s K₀ hF₀w hJ₀w hFw hJw
  have hS := integrable_streamReplacementDefect_two U s K₀ K hFw
  have hT : MemLp T 2 μ := memLp_residualTransform_two U hs K₀ hF₀w hJ₀w
  have hA : MemLp A 2 μ := memLp_fieldDefectPair_two U s K₀ hF₀w hJ₀w hFw hJw
  have hB : MemLp B 2 μ := memLp_streamDefectPair_two U s K₀ K hFw
  have hTA : Integrable (fun a => ‖T a‖ * ‖A a‖) μ := hT.norm.integrable_mul hA.norm
  have hTB : Integrable (fun a => ‖T a‖ * ‖B a‖) μ := hT.norm.integrable_mul hB.norm
  have hAB : Integrable (fun a => ‖A a‖ * ‖B a‖) μ := hA.norm.integrable_mul hB.norm
  have hrootT (a : α) : Real.sqrt (FiniteCell.streamEnergy s K₀
      (FiniteCell.pair (F₀ a) (J₀ a))) = ‖T a‖ := by
    rw [← FiniteCell.norm_residualTransform_sq s hs K₀, Real.sqrt_sq (norm_nonneg _)]
  have hrootA (a : α) : Real.sqrt (fieldReplacementDefect U s K₀
      (F₀ a) (J₀ a) (F a) (J a)) = ‖A a‖ := by
    rw [← norm_fieldDefectPair_sq U hs, Real.sqrt_sq (norm_nonneg _)]
  have hrootB (a : α) : Real.sqrt (streamReplacementDefect U s K₀ K (F a)) = ‖B a‖ := by
    rw [← norm_streamDefectPair_sq U hs, Real.sqrt_sq (norm_nonneg _)]
  have hsum := ((((hE₀.add hD).add hS).add (hTA.const_mul 2)).add
    (hTB.const_mul 2)).add (hAB.const_mul 2)
  have hMaj : Integrable (fun a =>
      (Real.sqrt (FiniteCell.streamEnergy s K₀ (FiniteCell.pair (F₀ a) (J₀ a))) +
        Real.sqrt (fieldReplacementDefect U s K₀ (F₀ a) (J₀ a) (F a) (J a)) +
        Real.sqrt (streamReplacementDefect U s K₀ K (F a))) ^ 2) μ := by
    apply hsum.congr
    filter_upwards [] with a
    rw [hrootT a, hrootA a, hrootB a]
    simp only [Pi.add_apply]
    rw [← FiniteCell.norm_residualTransform_sq s hs K₀,
      ← norm_fieldDefectPair_sq U hs, ← norm_streamDefectPair_sq U hs]
    ring
  apply integral_mono hE hMaj
  intro a
  exact streamEnergy_field_and_stream_replacement_le U hs K₀ K
    (F₀ a) (J₀ a) (F a) (J a)

end
end SquareIce.Analysis.O3CelwideEnergyReplacementMoments
