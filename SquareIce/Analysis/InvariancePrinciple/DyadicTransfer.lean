import SquareIce.Analysis.InvariancePrinciple.PathRescaling
import SquareIce.Analysis.Normalization.Normalization
import SquareIce.Probability.ScaledSquareIceArrivalMeasurability

/-! # Quenched convergence at arbitrary times in Theorem 1.1

Along any sequence of times going to infinity we pass to a subsequence on
which the ratios to the preceding dyadic times converge. We rescale the
walk and its Brownian limit on the same compact time interval and identify
the limiting law by Brownian scaling.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Filter Set
open scoped Topology NNReal
open SquareIce.InfiniteVolume PhaseAugmented
open SquareIce.TorusLimit SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer
open SquareIce.Analysis.RealPlanarTransverseScale
open SquareIce.FullPlaneWalk RealTimeCountDeconditioning QuenchedJ1

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

private lemma tendsto_of_convergent_dyadic_ratios {E : Type*} {f : ℝ≥0 → E} {l : Filter E}
    (h : ∀ (T : ℕ → ℝ≥0) (k : ℕ → ℕ) (c : ℕ → ℝ) (r : ℝ), Tendsto k atTop atTop →
      (∀ n, c n ∈ Icc (1:ℝ) 2) → (∀ n, c n * (2:ℝ) ^ k n = T n) →
      r ∈ Icc (1:ℝ) 2 → Tendsto c atTop (𝓝 r) → Tendsto (f ∘ T) atTop l) :
    Tendsto f atTop l := by
  rw [tendsto_iff_forall_eventually_mem]
  intro A hA
  by_contra hbad
  rw [eventually_atTop] at hbad
  push Not at hbad
  choose T hT hb using fun n : ℕ => hbad ((2:ℝ≥0)^n)
  have ht (n : ℕ) : (2:ℝ)^n ≤ T n := by exact_mod_cast hT n
  choose k hk hk' using fun n : ℕ =>
    exists_nat_pow_near ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans (ht n))
      (by norm_num : (1:ℝ) < 2)
  have hkn : Tendsto k atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      ((ht n).trans_lt (hk' n)))
  let c (n : ℕ) := (T n:ℝ) / (2:ℝ) ^ k n
  have hc (n : ℕ) : c n ∈ Icc (1:ℝ) 2 := by
    have hp : 0 < (2:ℝ) ^ k n := by positivity
    refine ⟨(one_le_div hp).mpr (hk n), (div_le_iff₀ hp).mpr ?_⟩
    simpa only [pow_succ, mul_comm] using (hk' n).le
  obtain ⟨r, hr, φ, hφ, hcr⟩ := isCompact_Icc.tendsto_subseq hc
  have hl := h (T ∘ φ) (k ∘ φ) (c ∘ φ) r (hkn.comp hφ.tendsto_atTop)
    (fun n => hc (φ n)) (fun n => div_mul_cancel₀ _ (by positivity)) hr hcr
  obtain ⟨n, hn⟩ := (hl.eventually_mem hA).exists
  exact hb (φ n) hn

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] (plane : E1.BalancedPlaneLimit) {μ₀ : Measure Ω₀}
    {arrows : Ω₀ → Environment} {height : Ω₀ → Lattice → ℤ}
    (S : UnpinnedDKKLM.SourceInput plane.model μ₀ arrows height)
    (hS : CoherentE3Input plane.model) (P : OppositeCircuitBound plane.model)
    (hmix : RaySpinka.ConditionalLocalMixing plane.model)

include S hS P hmix

/-- Step 5 of the proof of Theorem 1.1 for a fixed arrow environment. -/
theorem quenchedLocalJ1_of_dyadic (T₀ : ℝ) (M : StandardPlanarBrownianModel)
    (ω : Environment) (start : Lattice)
    (hd : ∀ U : ℝ≥0, TendstoInDistribution
      (fun (n : ℕ) z => scaledSquareIcePath U (2^n) (planarSpatialScale plane.model T₀ (2^n)) start z)
      atTop (M.path U) (fun _ => independentQuenchedLaw ω start) M.P) :
    QuenchedLocalJ1Convergence plane.model (planarAmplitude plane.model T₀) M ω start := by
  intro U
  let μ := independentQuenchedLaw ω start
  let b (t : ℝ≥0) := paperSpatialScale (planarAmplitude plane.model T₀) t
  have hmeas (t : ℝ≥0) : AEMeasurable (scaledSquareIcePath U t (b t) start) μ :=
    (stronglyMeasurable_scaledSquareIcePath U t (b t) start).measurable.aemeasurable
  refine ⟨hmeas, M.aemeasurable_path U, ?_⟩
  apply tendsto_of_convergent_dyadic_ratios
  intro T k c r hk hc he hr hcr
  have hr₀ := zero_lt_one.trans_le hr.1
  let N := rescaledBrownian M hr₀
  let a (n : ℕ) := planarSpatialScale plane.model T₀ (2 ^ k n)
  have hratio : Tendsto (fun n => b (T n) / a n) atTop (𝓝 (Real.sqrt r)) := by
    have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hk
    refine (tendsto_planarSpatialScale_ratio plane S hS P hmix T₀ ht hcr hr₀).congr ?_
    intro n
    change planarSpatialScale plane.model T₀ (c n * 2 ^ k n) / a n = _
    rw [he, ← paperSpatialScale_planarAmplitude]
  have hX : TendstoInDistribution
      (fun n => scaledSquareIcePath (2*U) (2 ^ k n) (a n) start) atTop
      (M.path (2*U)) (fun _ => μ) M.P :=
    ⟨fun n => (hd (2*U)).forall_aemeasurable (k n), M.aemeasurable_path (2*U),
      (hd (2*U)).tendsto.comp hk⟩
  have hY : TendstoInDistribution
      (fun n => scaledSquareIcePath U (T n) (b (T n)) start) atTop
      (N.path U) (fun _ => μ) N.P := by
    refine tendstoInDistribution_of_pathwise hX (fun n => hmeas (T n)) (N.aemeasurable_path U) ?_
    intro ξ j z hj hz
    exact tendsto_scaledSquareIcePath_rescaled U M ξ start
      (d := fun n => 2 ^ k (j n)) (T := T ∘ j) (c := c ∘ j)
      (a := a ∘ j) (b := fun n => b (T (j n))) (fun _ => by positivity)
      (fun n => hc (j n)) (fun n => by simpa using he (j n)) hr (hcr.comp hj)
      (hratio.comp hj) z hz
  have hident : (⟨N.P.map (N.path U), Measure.isProbabilityMeasure_map (N.aemeasurable_path U)⟩ :
      ProbabilityMeasure _) =
      ⟨M.P.map (M.path U), Measure.isProbabilityMeasure_map (M.aemeasurable_path U)⟩ :=
    Subtype.ext (N.j1PathLaw_eq U M)
  rw [← hident]
  exact hY.tendsto

end
end SquareIce.FiniteCell.ShortInterval
