import SquareIce.Analysis.PlanarCorrectorExit
import SquareIce.Analysis.PlanarCorrectorSummability

/-! # Quenched comparison on the dyadic sequence

For almost every augmented environment we compare the original walk
and the compensated walk simultaneously at all finite time horizons.
We then state the convergence criterion for removal of the corrector.
-/

set_option autoImplicit false
set_option maxHeartbeats 750000

open Filter MeasureTheory Set
open scoped NNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)
    {β C C₀ a K γ A δ : ℝ} {x : ℕ}
    (hparam : PlanarOccupationParameters plane.model β x C C₀ a K)
    (hγ : 0 < γ) (hγ₁ : γ < 1) (hA : 100 < γ * (A - x))
    (hδ : 0 < δ) (hδa : δ < a) (hδ' : δ < 1 / 8)

include S hS P hmix

/-- The dyadic spatial scale eventually exceeds one, so we can absorb
the overshoot of a single nearest-neighbour step. -/
theorem eventually_one_le_planarSpatialScale (T₀ : ℝ) (hA₀ : 0 < A) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ planarSpatialScale plane.model T₀ (2 ^ n) := by
  have hs := tendsto_occupationScale plane S hS P hmix hA₀
  have hb := tendsto_planarSpatialScale_dyadic plane S hS P hmix T₀ hA₀
  filter_upwards [hs.eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually (eventually_ge_atTop 2),
    hb.eventually (lt_mem_nhds zero_lt_one), hb.eventually (ge_mem_nhds (by norm_num : (1:ℝ) < 2))]
    with n hn ht hb₁ hb₂
  let b := planarSpatialScale plane.model T₀ (2 ^ n)
  have hpos : 0 ≤ b := by unfold b; rw [planarSpatialScale, paperSpatialScale_eq]; exact Real.sqrt_nonneg _
  have hb₀ : b ≠ 0 := by
    intro h
    change 0 < _ / b ^ 2 at hb₁
    simp [h] at hb₁
  have h : 2 * 1 ≤ 2 * b ^ 2 :=
    (mul_le_mul ht hn zero_le_one (by positivity)).trans
      ((div_le_iff₀ (sq_pos_of_ne_zero hb₀)).mp hb₂)
  change 1 ≤ b
  nlinarith only [h, hpos]

include hparam hγ hγ₁ hA hδ hδa hδ'

/-- The comparison is uniform in the horizon. We may in particular
choose the physical times $m2^n$ for every positive integer $m$. -/
theorem ae_planar_walk_comparison (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    ∀ᵐ w ∂commonLaw D U, ∀ L ε : ℝ, 0 < L → 0 < ε → ∀ᶠ n : ℕ in atTop,
      let s := occupationScale D A n
      let R := occupationCutoff D x C₀ A n
      let b := planarSpatialScale D T₀ (2 ^ n)
      let μ := independentQuenchedLaw w.1.1 0
      let M := commonVectorCompensatedSum U n R s w
      ∀ H : ℝ≥0,
        μ.real {z | ∃ t ∈ Icc (0:ℝ) H, ε*b < ‖euclideanEmbed (commonWalkPosition t z) - M t z‖} ≤
          μ.real {z | ∃ t ∈ Icc (0:ℝ) H, (L-ε)*b ≤ ‖M t z‖} +
          μ.real {z | ∃ t ∈ Icc (0:ℝ) H, ε/2*b < ‖commonVectorDrift U n R s w t z‖} := by
  intro D U
  have hA₀ : 0 < A := by
    have ht := pos_of_mul_pos_right
      (show 0 < γ * (A - (x : ℝ)) by linarith only [hA]) hγ.le
    linarith only [ht, Nat.cast_nonneg (α := ℝ) x]
  filter_upwards [ae_planar_corrector_maximum plane S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ' T₀]
    with w hw
  intro L ε hL hε
  filter_upwards [eventually_one_le_planarSpatialScale plane S hS P hmix T₀ hA₀,
    hw (L+1) (ε/8) (by positivity)] with n hn hmax
  intro s R b μ M H
  exact common_walk_comparison U n R s w hL hn hε
    (fun y hy i => hmax y hy (EuclideanSpace.single i 1) (by norm_num)) H μ

/-- Once the compensated walks are bounded in probability on each
compact interval and the integrated drifts vanish, the scaled walks
and their compensated versions are uniformly close in probability. -/
theorem ae_planar_remove_corrector (T₀ : ℝ) :
    let D := plane.model
    let U := occupationCells D A
    let b (n : ℕ) := planarSpatialScale D T₀ (2 ^ n)
    ∀ᵐ w ∂commonLaw D U,
      let μ := independentQuenchedLaw w.1.1 0
      let M n := commonVectorCompensatedSum U n (occupationCutoff D x C₀ A n) (occupationScale D A n) w
      let V n := commonVectorDrift U n (occupationCutoff D x C₀ A n) (occupationScale D A n) w
      ∀ H : ℕ → ℝ≥0,
        (∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
          μ.real {z | ∃ t ∈ Icc (0:ℝ) (H n), K*b n ≤ ‖M n t z‖} ≤ η) →
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n =>
          μ.real {z | ∃ t ∈ Icc (0:ℝ) (H n), ε*b n < ‖V n t z‖}) atTop (𝓝 0)) →
        ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ.real
          {z | ∃ t ∈ Icc (0:ℝ) (H n), ε*b n < ‖euclideanEmbed (commonWalkPosition t z) - M n t z‖})
            atTop (𝓝 0) := by
  intro D U b
  filter_upwards [ae_planar_walk_comparison plane S hS P hmix hparam hγ hγ₁ hA hδ hδa hδ' T₀]
    with w hw
  intro μ M V H hm hv ε hε
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun _ =>
    h.trans_le measureReal_nonneg, ?_⟩
  intro η hη
  obtain ⟨J,hJ,hJ'⟩ := hm (η/2) (by positivity)
  filter_upwards [hw (J+ε) ε (by positivity) hε, hJ',
    (hv (ε/2) (by positivity)).eventually (gt_mem_nhds (show 0 < η/2 by positivity))]
    with n hn hn' hn''
  refine (hn (H n)).trans_lt ?_
  rw [add_sub_cancel_right]
  exact (add_lt_add_of_le_of_lt hn' hn'').trans_eq (by ring)

end
end SquareIce.FiniteCell.ShortInterval
