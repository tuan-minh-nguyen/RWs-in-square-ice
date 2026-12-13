import SquareIce.Analysis.Occupation.OccupationAndDrift
import SquareIce.Analysis.Martingale.BracketBound
import SquareIce.Analysis.Occupation.DivergenceEstimate

/-! # Second moments and the mean bracket for Corollary 1.2 -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter MeasureTheory Set
open scoped ENNReal Topology NNReal
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial.TiledU4
open SquareIce.ComponentBandBridge.CumulativeFairResidual

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

lemma integral_of_nonneg_bound {f : α → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have hi := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal.aemeasurable
    ((h.trans_lt ENNReal.ofReal_lt_top).ne)
  simp_rw [ENNReal.toReal_ofReal (hn _)] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)] at h
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hB).mp h⟩

private lemma second_of_eighth [IsProbabilityMeasure μ] {f : α → ℝ} (hm : Measurable f)
    {B K : ℝ} (hK : 0 < K) (hi : Integrable (fun x => f x ^ 8) μ)
    (h : (∫ x, f x ^ 8 ∂μ) ≤ B * K ^ 4) :
    Integrable (fun x => f x ^ 2) μ ∧ (∫ x, f x ^ 2 ∂μ) ≤ (1 + B) * K := by
  have hp (x) : f x ^ 2 ≤ (K ^ 4 + f x ^ 8) / K ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total (f x ^ 2) K with hle | hle
    · exact (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ K ^ 3)).trans
        (by nlinarith only [show 0 ≤ f x ^ 8 by positivity])
    · have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le hle 3) (sq_nonneg (f x))
      nlinarith only [ht, show 0 ≤ K ^ 4 by positivity]
  have hI := ((integrable_const (K ^ 4)).add hi).div_const (K ^ 3)
  refine ⟨hI.mono' (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hp x),
    (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hI (ae_of_all _ hp)).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (integrable_const _) hi, integral_const,
    probReal_univ, one_smul, div_le_iff₀ (by positivity)]
  linarith only [h]

/-- We estimate the potential at the selected vertex by the maximum in Proposition 6.12. -/
theorem integral_commonPotential_sq_le (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (hU : U n = smallSquare r hr) {s C ε R : ℝ}
    (hs : 0 < s) (hC : 0 < C) {p : EuclideanSpace ℝ (Fin 2)}
    (h : PlanarLocalEstimates D hr R s C ε p) :
    (∫ a, commonPotential U n R (pair p (s • p)) a ^ 2 ∂commonLaw D U) ≤
      2 * (C * r * s ^ 3) ^ 2 := by
  let P := pair p (s • p)
  let G := planarAugmentedFaceField R
  let A := augmentedJointCellDataMapOfFiniteRange G (planarAugmentedFaceField_finite_range R) (U n) 0
  let B (g : Face (U n) → ℝ) := ‖(localPotential (U n) 1 one_pos g P).1‖ ^ 8
  let f (a : Ω × GridOffset (U n)) := augmentedTiledPotentialValue G (U n) 1 one_pos P a 0
  have hm : Measurable f := measurable_augmentedTiledPotentialValue_zero _ _ _ _ _
  let ν := (law D).prod (offsetLaw (U n))
  have hI := A.integrable_comp (μ := ν) B
  have h8 (a) : f a ^ 8 ≤ B (A.toFun a) := by
    rw [← (show Even (8 : ℕ) by decide).pow_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm
      (localPotential (U n) 1 one_pos (A.toFun a) P).1 (gridVertex (U n) a.2 0)) 8
  have hi : Integrable (fun a => f a ^ 8) ν := hI.mono' (hm.pow_const 8).aestronglyMeasurable
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ f a ^ 8)]; exact h8 a)
  have hj : (∫ a, B (A.toFun a) ∂ν) ^ (1 / 8 : ℝ) ≤ C * r * s ^ 3 := by
    change (∫ a, B (augmentedCellFaceData G (U n) a 0) ∂(law D).prod (offsetLaw (U n))) ^ _ ≤ _
    rw [planar_offset_mean_eq D R (U n) B]
    unfold B
    rw [hU]
    exact h.2.2.1
  have h0 : 0 ≤ ∫ a, B (A.toFun a) ∂ν := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hb := pow_le_pow_left₀ (Real.rpow_nonneg h0 _) hj 8
  rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h0 (by decide : (8 : ℕ) ≠ 0)] at hb
  have hk := (integral_mono hi hI h8).trans hb
  have hp := measurePreserving_commonProjection D U n
  change (∫ a, f (commonProjection U n a) ^ 2 ∂commonLaw D U) ≤ _
  rw [← integral_map hp.measurable.aemeasurable (hm.pow_const 2).aestronglyMeasurable, hp.map_eq]
  simpa only [one_add_one_eq_two] using (second_of_eighth hm (B := 1) (K := (C * r * s ^ 3) ^ 2) (by positivity)
    hi (by rw [one_mul, ← pow_mul]; exact hk)).2


private lemma second_of_maximal_eighth [IsProbabilityMeasure μ] {F : α → ℝ → ℝ}
    {M T H u : ℝ} (hM : 0 < M) (hT : 0 < T) (hH : 0 < H)
    (hu : u ∈ Icc (0:ℝ) (2*T)) (hm : Measurable (fun q => F q u))
    (h : (∫⁻ q, ⨆ t : Icc (0:ℝ) (2*T), ENNReal.ofReal (F q t.val ^ 8) ∂μ) ≤
      ENNReal.ofReal (M * T ^ 4 * H ^ 8)) :
    Integrable (fun q => F q u ^ 2) μ ∧
      (∫ q, F q u ^ 2 ∂μ) ≤ (1+M) * (T * H ^ 2) := by
  have h8 : (∫⁻ q, ENNReal.ofReal (F q u ^ 8) ∂μ) ≤ ENNReal.ofReal (M * T ^ 4 * H ^ 8) := by
    apply le_trans _ h
    apply lintegral_mono
    intro q
    exact le_iSup (fun t : Icc (0:ℝ) (2*T) => ENNReal.ofReal (F q t.val ^ 8)) ⟨u,hu⟩
  have hi := integral_of_nonneg_bound (hm.pow_const 8) (fun q => by positivity)
    (by positivity : 0 ≤ M * T ^ 4 * H ^ 8) h8
  exact second_of_eighth hm (B := M) (K := T * H ^ 2) (by positivity) hi.1
    (hi.2.trans_eq (by ring))

/-- We apply the maximal eighth moment in Lemma 6.14 at one deterministic time.
We allow any unit vector so that the same estimate applies on the diagonal. -/
theorem exists_commonOmittedForcing_second {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model)
    {C C₀ a K γ A : ℝ} {x : ℕ} (ha : 0 < a) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x)) :
    ∃ B > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ p : EuclideanSpace ℝ (Fin 2), ‖p‖ ^ 2 = 1 →
      ∀ u : ℝ, 0 ≤ u → u ≤ 2 * 2 ^ n →
      let U := occupationCells plane.model A
      let s := occupationScale plane.model A n
      let R := occupationCutoff plane.model x C₀ A n
      let v := commonOmittedForcing U R p.ofLp
      let f := fun q : CommonEnvironment U × QuenchedSpace => commonOccupation U v q.1 0 u q.2
      Integrable (fun q => f q ^ 2) (commonQuenchedLaw plane.model U 0) ∧
        (∫ q, f q ^ 2 ∂commonQuenchedLaw plane.model U 0) ≤ B * (2 ^ n * Real.log (2+s) ^ 2) := by
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (lt_min ha (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨B, hB, h⟩ := hparam hγ hγ₁ hA hδ (lt_min_iff.mp hδ').1 (lt_min_iff.mp hδ').2
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨M, hM, hmax⟩ := exists_planarOmittedForcing_eighth S hS plane.measurePreserving_reverse
    (lt_max_of_lt_left hK : 0 < max K B) (by norm_num : (0 : ℝ) < 2)
  refine ⟨1 + M, by positivity, ?_⟩
  filter_upwards [h] with n hn
  intro p hp u hu hu' U s R v f
  obtain ⟨hT, _, hs, _, _, _, _, _, _, _, _, L, hL, hL₁, _, _, hl, _, hlog, _⟩ := hn
  have he : R = L := hL.csInf_eq
  have hlog' : 0 < Real.log (2 + s) := Real.log_pos (by change 1 ≤ s at hs; linarith)
  let T := (2 : ℝ) ^ n
  have hmax' : (∫⁻ q, ⨆ t : Icc (0 : ℝ) (2 * T), ENNReal.ofReal
      (commonOccupation U v q.1 0 t.val q.2 ^ 8) ∂commonQuenchedLaw plane.model U 0) ≤
      ENNReal.ofReal (M * T ^ 4 * Real.log (2+s) ^ 8) := by
    unfold v commonOmittedForcing
    rw [he, common_phase_eighth plane.model U (planarOmittedForcing L p.ofLp)
      (measurable_planarOmittedForcing L p.ofLp) 0 (2*T)]
    exact hmax hL₁ hT hs (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)))
      (hlog.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog'.le)) p hp 0
  have hm : Measurable f := measurable_commonOccupation U (measurable_commonOmittedForcing U R p.ofLp) 0 u
  have ht : 0 < T := zero_lt_one.trans_le hT
  exact second_of_maximal_eighth
    (F := fun q : CommonEnvironment U × QuenchedSpace => fun t => commonOccupation U v q.1 0 t q.2)
    (μ := commonQuenchedLaw plane.model U 0) hM ht hlog' (u := u) ⟨hu,hu'⟩ hm hmax'



variable (U : ℕ → Rect) (n : ℕ) (R : ℝ) (P : Datum2) (D : StationaryModel)

include D in
lemma measurable_bracket_density :
    Measurable (commonBracketDensity U n R P) := by
  apply Finset.measurable_sum
  intro i _
  have h := measurable_commonGradient U n R P i
  exact (((measurable_currentForwardRate 0 i).comp measurable_fst.fst).mul (h.pow_const 2)).add
    (((measurable_currentBackwardRate 0 i).comp measurable_fst.fst).mul
      ((h.comp (measurePreserving_commonTranslate D U _).measurable).pow_const 2))

private lemma bracket_divergence_mean :
    let V := commonDivergence U (commonBracketCurrent U n R P)
    Integrable V (commonLaw D U) ∧ (∫ a, V a ∂commonLaw D U) = 0 := by
  let F := commonBracketCurrent U n R P
  let μ := commonLaw D U
  have hf (i) : Integrable (F i) μ :=
    (commonBracketCurrent_memLp U n R P D i).integrable (by norm_num)
  have ht (i) := measurePreserving_commonTranslate D U (-step i)
  have hi (i) : Integrable (fun a => F i (commonTranslate U (-step i) a) - F i a) μ :=
    ((ht i).integrable_comp_of_integrable (hf i)).sub (hf i)
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  unfold commonDivergence
  rw [integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_eq_zero
  intro i _
  have hj : Integrable (fun a => F i (commonTranslate U (-step i) a)) μ :=
    (ht i).integrable_comp_of_integrable (hf i)
  rw [integral_sub hj (hf i)]
  apply sub_eq_zero.mpr
  rw [← integral_map (ht i).measurable.aemeasurable
    (measurable_commonBracketCurrent U n R P i).aestronglyMeasurable, (ht i).map_eq]

private lemma bracket_mean_difference {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    let d := commonDensity U n R P s false
    let g := commonDensity U n R P s true
    let μ := commonLaw D U
    |(∫ a, commonBracketDensity U n R P a ∂μ) - (∫ a, d a ∂μ) / 2| ≤
      η * (∫ a, d a ∂μ) + s / η * ∫ a, g a ∂μ := by
  intro d g μ
  let b := commonBracketDensity U n R P
  let v := commonDivergence U (commonBracketCurrent U n R P)
  have hd := commonDensity_integrable D U n R P s false
  have hg := commonDensity_integrable D U n R P s true
  obtain ⟨hv, hv0⟩ := bracket_divergence_mean U n R P D
  have hi : Integrable (fun a => d a / 2 - v a / 2) μ :=
    (hd.div_const 2).sub (hv.div_const 2)
  have hj : Integrable (fun a => η * d a + s / η * g a) μ :=
    (hd.const_mul η).add (hg.const_mul (s / η))
  have he (a) : |b a - (d a / 2 - v a / 2)| ≤ η * d a + s / η * g a := by
    rw [show b a = d a / 2 - v a / 2 + commonBracketError U n R P a from
      (common_qbrack U n R P hs a).1, add_sub_cancel_left]
    exact commonBracketError_le U n R P hs hη a
  have hb : Integrable b μ := (hi.add hj).mono' (measurable_bracket_density U n R P D).aestronglyMeasurable
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (commonBracketDensity_nonneg U n R P a)]
      exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans (he a))))
  have hl : |∫ a, b a - (d a / 2 - v a / 2) ∂μ| ≤ ∫ a, η * d a + s / η * g a ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono (hb.sub hi).abs hj he)
  rw [integral_sub hb hi, integral_sub (hd.div_const _) (hv.div_const _), integral_div,
    integral_div, show (∫ a, v a ∂μ) = 0 from hv0, zero_div, sub_zero,
    integral_add (hd.const_mul η) (hg.const_mul _), integral_const_mul, integral_const_mul] at hl
  exact hl

/-- We average the stationary bracket identity and use the two means in
Proposition 6.12. The mean divergence vanishes by translation invariance. -/
theorem common_bracket_mean_bound {r : ℕ} (hr : 0 < r) (ho : Odd r)
    (hU : U n = smallSquare r hr) {s C ε η B : ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hs : 1 ≤ s) (hC : 1 ≤ C) (hε : ε ≤ 1) (hp : ‖p‖ ^ 2 = 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hB : 0 < B) (hεB : ε ≤ B * η ^ 2)
    (h : PlanarLocalEstimates D hr R s C ε p) :
    |(∫ a, commonBracketDensity U n R (pair p (s • p)) a ∂commonLaw D U) - s| ≤
      C * (10 + 2 * B) * s * η := by
  let P := pair p (s • p)
  let d := ∫ a, commonDensity U n R P s false a ∂commonLaw D U
  let g := ∫ a, commonDensity U n R P s true a ∂commonLaw D U
  have hs₀ := zero_lt_one.trans_le hs
  have hc := zero_lt_one.trans_le hC
  obtain ⟨hg, hd⟩ := commonDensity_bounds D U n hr ho hU hs hC hε (by nlinarith only [hp]) h
  have hd' : |d - 2 * s| ≤ C * s * ε := by
    unfold d
    rw [commonDensity_mean D U n (by rw [hU]; exact ho) (by rw [hU]; exact ho) R P s false, hU]
    have hm := (occupationDensity_means D hr ho h).2
    rw [hp, mul_one] at hm
    exact hm
  have h1 : |d / 2 - s| ≤ C * s * B * η := by
    have he : ε ≤ B * η := hεB.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [hη, hη₁]) hB.le)
    have hm := hd'.trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [abs_le] at hm ⊢
    constructor <;> linarith only [hm]
  have h2 : s / η * g ≤ C * s * B * η := by
    refine (mul_le_mul_of_nonneg_left
      (hg.trans (mul_le_mul_of_nonneg_left hεB hc.le)) (show 0 ≤ s / η by positivity)).trans_eq ?_
    field_simp
  refine (abs_sub_le _ (d / 2) _).trans (le_trans
    (add_le_add (bracket_mean_difference U n R P D hs₀ hη) h1) ?_)
  change η * d + s / η * g + _ ≤ _
  linarith only [h2, mul_le_mul_of_nonneg_left hd hη.le]

end
end SquareIce.FiniteCell.ShortInterval
