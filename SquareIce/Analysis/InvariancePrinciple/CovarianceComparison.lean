import SquareIce.Analysis.InvariancePrinciple.CovarianceIsometry
import SquareIce.Analysis.Martingale.JumpFourth

/-! # Mean square comparison with the corrected martingale -/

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

open SquareIce.FullPlaneWalk.RealizedTrajectory.Canonical
open SquareIce.FullPlaneWalk.PhysicalOccupationBracket
open SquareIce.FullPlaneWalk.ContinuousNaturalFiltration

/-- Projection on the direction $p$ of the walk starting at zero. -/
def projectedPosition (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (z : QuenchedSpace) : ℝ :=
  let x := walkState 0 z.2 ((realizedJumpClock z.1).count t)
  p 0 * x.1 + p 1 * x.2

private lemma measurable_projectedPosition (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Measurable (projectedPosition p t) := by
  have h : Measurable (fun z : QuenchedSpace => (realizedJumpClock z.1).count t) := by
    rw [show (fun z : QuenchedSpace => (realizedJumpClock z.1).count t) =
      (fun z => ClockBridge.realizedCount z.1 (Real.toNNReal t)) from
      funext fun z => ClockBridge.realizedRealCount_eq_toNNReal z.1 t]
    exact (measurable_realizedCount (Real.toNNReal t)).comp measurable_fst
  exact (measurable_of_countable (fun x : Lattice => p 0 * x.1 + p 1 * x.2)).comp
    ((measurable_subordinatedState 0).comp (h.prodMk measurable_snd))

private lemma comparison {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X M G : α → ℝ} (hX : Measurable X)
    (hI : Integrable (fun q => M q ^ 2) μ) (hG : Integrable G μ)
    (he : ∀ q, (X q - M q) ^ 2 ≤ G q)
    {η A B N : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hm : |(∫ q, M q ^ 2 ∂μ) - N| ≤ A * N * η)
    (hg : (∫ q, G q ∂μ) ≤ B * N * η ^ 2) :
    Integrable (fun q => X q ^ 2) μ ∧
      |(∫ q, X q ^ 2 ∂μ) - N| ≤ (1 + 2 * A + 2 * B) * N * η := by
  have hJ : Integrable (fun q => X q ^ 2) μ := ((hI.add hG).const_mul (2 : ℝ)).mono'
    (hX.pow_const 2).aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change X q ^ 2 ≤ 2 * (M q ^ 2 + G q)
      nlinarith only [he q, sq_nonneg (X q - 2 * M q)])
  have h (q) : |η * (X q ^ 2 - M q ^ 2)| ≤ η ^ 2 * M q ^ 2 + 2 * G q := by
    rw [abs_le]
    have he' := mul_le_mul_of_nonneg_right hη₁ (sq_nonneg (X q - M q))
    constructor
    · nlinarith only [he q, sq_nonneg (η * M q + (X q - M q)),
        sq_nonneg (X q - M q), mul_nonneg hη.le (sq_nonneg (X q - M q))]
    · nlinarith only [he q, he', sq_nonneg (η * M q - (X q - M q))]
  have hl : |∫ q, η * (X q ^ 2 - M q ^ 2) ∂μ| ≤ ∫ q, η ^ 2 * M q ^ 2 + 2 * G q ∂μ :=
    abs_integral_le_integral_abs.trans (integral_mono (((hJ.sub hI).const_mul η).abs)
      ((hI.const_mul _).add (hG.const_mul _)) h)
  rw [integral_const_mul, integral_sub hJ hI, abs_mul, abs_of_pos hη,
    integral_add (hI.const_mul _) (hG.const_mul _), integral_const_mul, integral_const_mul] at hl
  have hm' := (le_abs_self _).trans hm
  have hm₁ : (∫ q, M q ^ 2 ∂μ) ≤ N + A*N := by
    linarith only [hm', mul_le_mul_of_nonneg_left hη₁ (mul_nonneg hA hN)]
  refine ⟨hJ, (abs_sub_le _ (∫ q, M q ^ 2 ∂μ) _).trans ((add_le_add_right hm _).trans ?_)⟩
  apply le_of_mul_le_mul_left _ hη
  linarith only [hl, hg, mul_le_mul_of_nonneg_left hm₁ (sq_nonneg η)]

private lemma projectedPosition_error (U : ℕ → Rect) (n : ℕ) (R s : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (q : CommonEnvironment U × QuenchedSpace) :
    let P := pair p (s • p)
    let v := commonOmittedForcing U R p.ofLp
    let w := commonDivergence U (commonResidual U n R P + commonDriftCurrent U n R P)
    let F := commonPotential U n R P
    let M := commonCompensatedSum U (commonGradient U n R P) q.1 0 t q.2
    (projectedPosition p t q.2 - M) ^ 2 ≤
      4 * (F q.1 ^ 2 + F (commonTimeState U 0 t q) ^ 2 +
      commonOccupation U v q.1 0 t q.2 ^ 2 + commonOccupation U w q.1 0 t q.2 ^ 2) := by
  intro P v w F M
  let Y (u : ℝ) := commonTimeState U 0 u q
  let D (a) := (∑ i : Axis, p i * commonDrift U i a) + commonGenerator U F a
  let I (f) := commonOccupation U f q.1 0 t q.2
  have hi (f : CommonEnvironment U → ℝ) :
      Integrable (fun u => f (Y u)) (volume.restrict (Ioc 0 t)) :=
    (realizedJumpClock q.2.1).integrableOn_Ioc_subordinate
      (fun k => f (commonTranslate U (walkState 0 q.2.2 k) q.1))
  have hd : -2 * I D = I v + I w := by
    change -2 * (∫ u, D (Y u) ∂volume.restrict (Ioc 0 t)) =
      (∫ u, v (Y u) ∂volume.restrict (Ioc 0 t)) + ∫ u, w (Y u) ∂volume.restrict (Ioc 0 t)
    rw [← integral_const_mul, ← integral_add (hi v) (hi w)]
    exact integral_congr_ae (ae_of_all _ fun _ => common_drift_decomposition_linear U n R P _)
  have hm : M = projectedPosition p t q.2 + F (commonTimeState U 0 t q) - F q.1 - I D :=
    common_qmart U n R P q.1 t q.2
  have he : projectedPosition p t q.2 - M =
      (F q.1 - F (commonTimeState U 0 t q)) - (I v + I w) / 2 := by linarith only [hd, hm]
  rw [he]
  have h (a b c d : ℝ) : ((a-b) - (c+d)/2)^2 ≤ 4 * (a^2 + b^2 + c^2 + d^2) := by
    nlinarith only [sq_nonneg (a+b), sq_nonneg (c-d), sq_nonneg ((a-b)+(c+d)/2),
      sq_nonneg c, sq_nonneg d]
  exact h _ _ _ _


private lemma log_sq_le {s δ : ℝ} (hs : 1 ≤ s) (hδ : δ < 1/8) :
    Real.log (2+s)^2 ≤ 32 * s^(1-δ) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hl := Real.log_le_rpow_div (show 0 ≤ 2+s by positivity) (by norm_num : (0:ℝ) < 1/4)
  have ht : ((2+s)^(1/4:ℝ)) ^ (2:ℕ) = Real.sqrt (2+s) := by
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2+s), Real.sqrt_eq_rpow]
    norm_num
  have h₁ : Real.sqrt (2+s) ≤ 2 * Real.sqrt s := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt hp.le]; linarith⟩
  have h₂ : Real.sqrt s ≤ s^(1-δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  refine (pow_le_pow_left₀ (Real.log_nonneg (by linarith : 1 ≤ 2+s)) hl 2).trans ?_
  rw [div_pow, ht]
  norm_num
  linarith

private lemma potential_scale {r T t s B C δ : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hs : 1 ≤ s) (hB : 0 < B) (hδ : δ < 1/8) (hr : r ^ 2 / T ≤ B * s ^ (-29 : ℝ)) :
    2 * (C * r * s ^ 3) ^ 2 ≤ (2 * C ^ 2 * B) * t * s ^ (1-δ) := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have ht₀ := hT.trans_le ht
  have h₁ := (div_le_iff₀ hT).mp hr
  have h₂ : s ^ (-29 : ℝ) * (s ^ (3 : ℕ)) ^ 2 ≤ s ^ (1-δ) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num; linarith)
  calc
    _ = (2 * C ^ 2 * r ^ 2) * (s ^ 3) ^ 2 := by ring
    _ ≤ (2 * C ^ 2 * (B * s ^ (-29 : ℝ) * T)) * (s ^ 3) ^ 2 := by gcongr
    _ = 2 * C ^ 2 * B * T * (s ^ (-29 : ℝ) * (s ^ 3) ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- We estimate the two potential values, the omitted forcing and the
divergence at one time. We retain uniformity over the full dyadic interval. -/
theorem projectedPosition_second_bound (D : StationaryModel) (U : ℕ → Rect) (n : ℕ)
    {r : ℕ} (hr : 0 < r) (ho : Odd r) (hU : U n = smallSquare r hr)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ^ 2 = 1)
    {R s C ε T t B V W δ : ℝ} (hT : 0 < T) (ht : T ≤ t) (hs : 1 ≤ s)
    (hB : 0 < B) (hC : 1 ≤ C) (hV : 0 < V) (hW : 0 < W) (hδ : 0 < δ) (hδ' : δ < 1/8)
    (hε : ε ≤ 1) (hε' : ε ≤ B * s^(-δ)) (hrT : (r:ℝ)^2 / T ≤ B * s^(-29 : ℝ))
    (hl : PlanarLocalEstimates D hr R s C ε p) :
    let P := pair p (s • p)
    let v := commonOmittedForcing U R p.ofLp
    let w := commonDivergence U (commonResidual U n R P + commonDriftCurrent U n R P)
    let μ := commonQuenchedLaw D U 0
    let I (f) := fun q : CommonEnvironment U × QuenchedSpace => commonOccupation U f q.1 0 t q.2
    Integrable (fun q => I v q ^ 2) μ ∧
      (∫ q, I v q ^ 2 ∂μ) ≤ V * (T * Real.log (2+s)^2) →
    (∫⁻ q, ENNReal.ofReal (I w q ^ 2) ∂μ) ≤ ENNReal.ofReal (W*t*s^(1-δ)) →
    let K := 1 + 2 * (C*(10+2*B)) + 2 * (4 * (2*C^2*B + 2*C^2*B + 32*V + W))
    Integrable (fun q => projectedPosition p t q.2 ^ 2) μ ∧
      |(∫ q, projectedPosition p t q.2 ^ 2 ∂μ) - t*s| ≤ K * (t*s) * s^(-δ/2) := by
  intro P v w μ I hv hw K
  have ht₀ := hT.trans_le ht
  have hs₀ := zero_lt_one.trans_le hs
  have hc := zero_lt_one.trans_le hC
  let η := s^(-δ/2)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  have hsq : η^2 = s^(-δ) := by
    unfold η
    rw [← Real.rpow_mul_natCast hs₀.le]
    norm_num
  have hpow : s^(1-δ) = s * η^2 := by
    rw [hsq, sub_eq_add_neg, Real.rpow_add hs₀, Real.rpow_one]
  let F := commonPotential U n R P
  let M := fun q : CommonEnvironment U × QuenchedSpace =>
    commonCompensatedSum U (commonGradient U n R P) q.1 0 t q.2
  have hM := measurable_commonCompensatedSum U n R P D 0 t
  obtain ⟨hMI, hME⟩ := integral_commonCompensatedSum_sq U n R P D
    (by rw [hU]; exact ho) (by rw [hU]; exact ho) ht₀.le hM
  have hm : |(∫ q, M q ^ 2 ∂μ) - t*s| ≤ C*(10+2*B)*(t*s)*η := by
    have h := common_bracket_mean_bound U n R D hr ho hU hs hC hε hp hη hη' hB
      (by rw [hsq]; exact hε') hl
    change (∫ q, M q ^ 2 ∂μ) = _ at hME
    rw [hME, ← mul_sub, abs_mul, abs_of_pos ht₀]
    exact (mul_le_mul_of_nonneg_left h ht₀.le).trans_eq (by ring)
  have hwM : Measurable (I w) := measurable_commonOccupation U
    (measurable_commonDivergence D U fun i =>
      (measurable_commonResidual U n R P i).add (measurable_commonDriftCurrent U n R P D i)) 0 t
  obtain ⟨hwI, hwB⟩ := integral_of_nonneg_bound (hwM.pow_const 2) (fun q => sq_nonneg _)
    (by positivity : 0 ≤ W*t*s^(1-δ)) hw
  have hπ : MeasurePreserving Prod.fst μ (commonLaw D U) :=
    ⟨measurable_fst, Measure.fst_compProd (commonLaw D U) (commonWalk U 0)⟩
  have hτ := measurePreserving_commonTimeState D U 0 ht₀.le
  have hF {f} (h : MeasurePreserving f μ (commonLaw D U)) :
      Integrable (fun q => F (f q) ^ 2) μ ∧
        (∫ q, F (f q) ^ 2 ∂μ) ≤ (2*C^2*B)*t*s^(1-δ) := by
    refine ⟨h.integrable_comp_of_integrable (commonPotential_memLp U n R P D 2).integrable_sq, ?_⟩
    rw [← integral_map h.measurable.aemeasurable
      ((measurable_commonPotential U n R P).pow_const 2).aestronglyMeasurable, h.map_eq]
    exact (integral_commonPotential_sq_le D U n hr hU hs₀ hc hl).trans
      (potential_scale hT ht hs hB hδ' hrT)
  have hvB : (∫ q, I v q ^ 2 ∂μ) ≤ 32*V*t*s^(1-δ) := by
    refine hv.2.trans ?_
    calc
      _ ≤ V * (t * (32*s^(1-δ))) := by gcongr; exact log_sq_le hs hδ'
      _ = _ := by ring
  let G (q : CommonEnvironment U × QuenchedSpace) :=
    4 * (F q.1 ^ 2 + F (commonTimeState U 0 t q) ^ 2 + I v q ^ 2 + I w q ^ 2)
  have hi := (hF hπ).1
  have hj := (hF hτ).1
  have hG : Integrable G μ := (((hi.add hj).add hv.1).add hwI).const_mul _
  have hGB : (∫ q, G q ∂μ) ≤ 4 * (2*C^2*B + 2*C^2*B + 32*V + W) * (t*s) * η^2 := by
    have h₁ : Integrable (fun q => F q.1 ^ 2 + F (commonTimeState U 0 t q) ^ 2) μ :=
      hi.add hj
    have h₂ : Integrable (fun q => F q.1 ^ 2 + F (commonTimeState U 0 t q) ^ 2 + I v q ^ 2) μ :=
      h₁.add hv.1
    unfold G
    rw [integral_const_mul, integral_add h₂ hwI, integral_add h₁ hv.1, integral_add hi hj]
    refine (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (hF hπ).2 (hF hτ).2) hvB) hwB)
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    rw [hpow]
    ring
  exact comparison ((measurable_projectedPosition p t).comp measurable_snd) hMI hG
    (projectedPosition_error U n R s p t) hη hη' (by positivity) (by positivity) hm hGB

end
end SquareIce.FiniteCell.ShortInterval
