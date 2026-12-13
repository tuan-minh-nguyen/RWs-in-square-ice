import SquareIce.Analysis.Drift.DriftQuenched
import SquareIce.Analysis.InvariancePrinciple.Covariance
import SquareIce.Analysis.InvariancePrinciple.DyadicTransfer
import SquareIce.Analysis.Martingale.CompensatedMaximum
import SquareIce.Analysis.Martingale.CompensatedPath
import SquareIce.Probability.J1.StrongCorrectorRemoval

/-! # Passage from the compensated walk to Theorem 1.1 -/

set_option autoImplicit false
set_option maxHeartbeats 600000

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- We evaluate both paths at the same times in the definition of the
Skorokhod distance. The uniform error is measured in physical time. -/
private lemma j1_compensated_le (U : ℕ → Rect) (n : ℕ) (R s : ℝ)
    (w : CommonEnvironment U) (H : ℝ≥0) (z : QuenchedSpace)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (he : ∀ t ∈ Icc (0:ℝ) (H*2^n), ‖euclideanEmbed (commonWalkPosition t z) -
      commonVectorCompensatedSum U n R s w t z‖ ≤ ε * b) :
    j1Dist (scaledSquareIcePath H (2^n) b 0 z)
      (scaledCompensatedPath U n R s b w H z) ≤ ε := by
  refine (j1Dist_le_identityPathDist _ _).trans ?_
  unfold identityPathDist
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (show pathDistortion _ _ _ ≤ ENNReal.ofReal ε from ?_)).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  refine iSup_le fun t => (min_le_right _ _).trans ?_
  rw [OrderIso.refl_apply, scaledCompensatedPath_apply,
    scaledSquareIcePath_apply_of_ne_zero (by positivity), NNReal.coe_pow, NNReal.coe_ofNat,
    edist_dist, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hb)]
  apply ENNReal.ofReal_le_ofReal
  rw [inv_mul_le_iff₀ hb, mul_comm b]
  exact he _ ⟨mul_nonneg (by positivity) t.2.1,
    by rw [mul_comm (H:ℝ)]; exact mul_le_mul_of_nonneg_left t.2.2 (by positivity)⟩

/-- The normalized two-dimensional compensated walk on the dyadic sequence. -/
def dyadicCompensatedPath (D : StationaryModel) (x : ℕ) (C₀ A T₀ : ℝ)
    (w : CommonEnvironment (occupationCells D A)) (H : ℝ≥0) (n : ℕ) :=
  scaledCompensatedPath (occupationCells D A) n (occupationCutoff D x C₀ A n)
    (occupationScale D A n) (planarSpatialScale D T₀ (2 ^ n)) w H

open SquareIce.Analysis.RealPlanarTransverseScale in
set_option maxHeartbeats 400000 in
/-- We integrate out the two auxiliary coordinates and extend the quenched
limit from dyadic times to arbitrary times. We then integrate over the arrow
law and apply the covariance estimate of Corollary 1.2. -/
theorem qip_of_ae_dyadic {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    (T₀ : ℝ) (M : StandardPlanarBrownianModel) (U : ℕ → Rect)
    (hd : ∀ᵐ w ∂commonLaw plane.model U, ∀ H : ℝ≥0, TendstoInDistribution
      (fun (n : ℕ) z => scaledSquareIcePath H (2^n) (planarSpatialScale plane.model T₀ (2^n)) 0 z)
      atTop (M.path H) (fun _ => independentQuenchedLaw w.1.1 0) M.P) :
    qip plane.model (planarAmplitude plane.model T₀) := by
  have hq : ∀ᵐ ω ∂plane.model.π,
      QuenchedLocalJ1Convergence plane.model (planarAmplitude plane.model T₀) M ω 0 := by
    unfold commonLaw at hd
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hd)] with ω hω
    obtain ⟨_, hτ⟩ := hω.exists
    obtain ⟨_, hθ⟩ := hτ.exists
    exact quenchedLocalJ1_of_dyadic plane S hS P hmix T₀ M ω 0 hθ
  exact ⟨M, hq, annealedLocalJ1Convergence_of_ae_quenched plane.model _ M
    (fun H T => stronglyMeasurable_scaledSquareIcePath H T _ 0) hq,
    planar_normalized_identity_covariance plane S hS P hmix T₀⟩

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hC : 1 ≤ C) (hK : 0 < K)
    (hparam : PlanarOccupationParameters plane.model S.beta x C C₀ a K)
    (hocc : PlanarOccupationEstimate plane.model x C₀ a γ)
    (hd : PlanarDriftEstimate plane.model x C₀ γ)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8)

include S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA hδ hδa hδ'

/-- Uniform approximation in quenched probability on every compact interval.
We control the maximum of the compensated walk directly, before invoking
any functional limit theorem. -/
theorem ae_planar_uniform_approximation (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    let b (n : ℕ) := planarSpatialScale D T₀ (2 ^ n)
    ∀ᵐ w ∂commonLaw D U,
      let μ := independentQuenchedLaw w.1.1 0
      let M n := commonVectorCompensatedSum U n (occupationCutoff D x C₀ A n) (occupationScale D A n) w
      ∀ H ε : ℝ, 0 < ε → Tendsto (fun n => μ.real
        {z | ∃ t ∈ Icc 0 (H*2^n), ε*b n < ‖euclideanEmbed (commonWalkPosition t z) - M n t z‖})
          atTop (𝓝 0) := by
  intro D U b
  filter_upwards [ae_planar_remove_corrector plane S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ' T₀,
    ae_planar_compensated_maximum plane S hS P hmix hC hparam hocc hγ hγ₁ hA hδ hδa hδ' T₀,
    ae_summable_planar_drift plane S hS P hmix hC hK hparam hocc hd hγ hγ₁ hA hδ hδa hδ' T₀]
    with w hr hm hd'
  intro μ M H ε hε
  obtain ⟨m,h⟩ := exists_nat_gt (max H 0)
  obtain ⟨hmH,hm₀⟩ := max_lt_iff.mp h
  have hp : 0 < m := by exact_mod_cast hm₀
  let L (n : ℕ) : ℝ≥0 := ⟨(m:ℝ)*2^n, by positivity⟩
  have ht := hr L (hm m hp) (fun η hη => (hd' m η hm₀ hη).tendsto_atTop_zero) ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) ht
  rintro z ⟨t, ht, hx⟩
  exact ⟨t, ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_right hmH.le (by positivity))⟩, hx⟩


/-- The only distributional limit used here is that of the compensated walks.
We remove the corrector, extend the time scale, integrate out all auxiliary
variables, and prove the annealed limit for the same Brownian motion. -/
theorem qip_of_compensated_limit (T₀ : ℝ) (M : StandardPlanarBrownianModel)
    (hlim : ∀ᵐ w ∂commonLaw plane.model (occupationCells plane.model A),
      ∀ H : ℝ≥0, TendstoInDistribution (dyadicCompensatedPath plane.model x C₀ A T₀ w H)
        atTop (M.path H) (fun _ => independentQuenchedLaw w.1.1 0) M.P) :
    qip plane.model (planarAmplitude plane.model T₀) := by
  have hA₀ := occupation_exponent_pos hγ hA
  let U := occupationCells plane.model A
  apply qip_of_ae_dyadic plane S hS P hmix T₀ M U
  filter_upwards [hlim, ae_planar_uniform_approximation plane S hS P hmix hC hK hparam hocc hd
    hγ hγ₁ hA hδ hδa hδ' T₀] with w hw he
  intro H
  refine tendstoInDistribution_j1_of_tendstoDistInMeasure_of_aestronglyMeasurable
    _ _ (hw H) ?_
    (fun n => (stronglyMeasurable_scaledCompensatedPath U n (occupationCutoff plane.model x C₀ A n)
      (occupationScale plane.model A n) (planarSpatialScale plane.model T₀ (2^n)) w H).aestronglyMeasurable)
    (fun n => (stronglyMeasurable_scaledSquareIcePath H (2^n) _ 0).aestronglyMeasurable)
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ (he H _ hp)
  filter_upwards [eventually_one_le_planarSpatialScale plane S hS P hmix T₀ hA₀] with n hn
  refine measureReal_mono ?_
  intro z hz
  by_contra h
  have h' : ∀ t ∈ Icc (0:ℝ) (H*2^n),
      ‖euclideanEmbed (commonWalkPosition t z) - commonVectorCompensatedSum U n
        (occupationCutoff plane.model x C₀ A n) (occupationScale plane.model A n) w t z‖ ≤
        ε/2 * planarSpatialScale plane.model T₀ (2^n) :=
    fun t ht => le_of_not_gt fun hgt => h ⟨t, ht, hgt⟩
  exact (not_lt_of_ge hz) ((j1_compensated_le U n _ _ w H z (zero_lt_one.trans_le hn) hp h').trans_lt
    (half_lt_self hε))

end
end SquareIce.FiniteCell.ShortInterval
