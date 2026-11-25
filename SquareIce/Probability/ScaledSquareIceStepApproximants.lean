import SquareIce.Probability.ScaledSquareIceEvaluationMeasurability

/-!
# Measurable finite-grid step paths

A finite vector of values determines a càdlàg step path through the regular
jump-clock mechanism.  The identity time change gives a finite-sum bound on
its `J₁` distance.  Consequently the finite-data path map is continuous for
the genuine `J₁` topology, and its square-ice specializations are strongly
measurable.  This file does not assert the missing mesh-to-`J₁` convergence
of the sampled paths to the original path.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- The nonexplosive clock whose jumps are `δ, 2δ, …`. -/
private def uniformJumpClock (δ : ℝ) (hδ : 0 < δ) : JumpClock where
  jumpTime n := ((n : ℝ) + 1) * δ
  first_pos := by simpa using hδ
  strictMono := by
    intro a b hab
    have hab' : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.add_lt_add_right hab 1
    exact mul_lt_mul_of_pos_right hab' hδ
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    refine ⟨n, (div_lt_iff₀ hδ).mp ?_⟩
    exact hn.trans (by norm_num)

@[simp] private lemma uniformJumpClock_jumpTime (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (uniformJumpClock δ hδ).jumpTime n = ((n : ℝ) + 1) * δ := rfl

/-- Saturate a natural clock count into the finite index type. -/
private def saturatedGridIndex (N n : ℕ) : Fin (N + 1) :=
  ⟨min n N, Nat.lt_succ_of_le (min_le_right _ _)⟩

@[simp] private lemma saturatedGridIndex_of_le {N n : ℕ} (hn : n ≤ N) :
    saturatedGridIndex N n = ⟨n, Nat.lt_succ_of_le hn⟩ := by
  simp [saturatedGridIndex, min_eq_left hn]

/-- Extend a finite vector to a natural sequence by holding its last value. -/
private def extendGridValues {E : Type*} {N : ℕ} (v : Fin (N + 1) → E) (n : ℕ) : E :=
  v (saturatedGridIndex N n)

/-- The whole-real right-continuous step path associated with a finite value
vector.  Between jumps it uses the corresponding grid sample. -/
private def uniformGridRealtime {E : Type*} [TopologicalSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (v : Fin (N + 1) → E) (t : ℝ) : E :=
  extendGridValues v ((uniformJumpClock δ hδ).count t)

private lemma isCadlagPath_uniformGridRealtime {E : Type*} [TopologicalSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (v : Fin (N + 1) → E) :
    JumpClock.IsCadlagPath (uniformGridRealtime δ hδ N v) :=
  (uniformJumpClock δ hδ).isCadlagPath_subordinate (extendGridValues v)

/-- Restrict the finite-vector step path to the literal bounded horizon. -/
def uniformGridStepPath {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (v : Fin (N + 1) → E) : CadlagInterval U E :=
  restrictRealPath U (uniformGridRealtime δ hδ N v)
    (isCadlagPath_uniformGridRealtime δ hδ N v)

@[simp] lemma uniformGridStepPath_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (v : Fin (N + 1) → E) (t : Horizon U) :
    uniformGridStepPath (U := U) δ hδ N v t =
      v (saturatedGridIndex N ((uniformJumpClock δ hδ).count t.1)) := rfl

/-- The identity time change controls two finite-grid paths by the sum of
their finite coordinate errors.  This is an exact `J₁` estimate, not an
assertion about their distance from an unsampled càdlàg path. -/
theorem j1EDist_uniformGridStepPath_le {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (v w : Fin (N + 1) → E) :
    j1EDist (uniformGridStepPath (U := U) δ hδ N v) (uniformGridStepPath (U := U) δ hδ N w) ≤
      ∑ k, boundedEDist (v k) (w k) := by
  calc
    j1EDist (uniformGridStepPath (U := U) δ hδ N v) (uniformGridStepPath (U := U) δ hδ N w) ≤
        distortion (uniformGridStepPath (U := U) δ hδ N v)
          (uniformGridStepPath (U := U) δ hδ N w) (OrderIso.refl _) := iInf_le _ _
    _ = pathDistortion (uniformGridStepPath (U := U) δ hδ N v)
          (uniformGridStepPath (U := U) δ hδ N w) (OrderIso.refl _) := by
      simp [distortion, timeDistortion]
    _ ≤ ∑ k, boundedEDist (v k) (w k) := by
      refine iSup_le fun t => ?_
      change boundedEDist
        (v (saturatedGridIndex N ((uniformJumpClock δ hδ).count t.1)))
        (w (saturatedGridIndex N ((uniformJumpClock δ hδ).count t.1))) ≤ _
      exact Finset.single_le_sum
        (f := fun k : Fin (N + 1) => boundedEDist (v k) (w k))
        (fun _ _ => bot_le) (Finset.mem_univ _)

/-- Finite-data step-path formation is continuous in the genuine bounded-
horizon `J₁` topology. -/
theorem continuous_uniformGridStepPath {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    Continuous (uniformGridStepPath (U := U) (E := E) δ hδ N) := by
  rw [continuous_iff_continuousAt]
  intro v
  rw [EMetric.continuousAt_iff']
  intro ε hε
  let g : (Fin (N + 1) → E) → ℝ≥0∞ := fun w => ∑ k, boundedEDist (w k) (v k)
  have hgcont : Continuous g := by
    apply continuous_finsetSum Finset.univ
    intro k hk
    exact continuous_const.min ((continuous_apply k).edist continuous_const)
  have hg : Tendsto g (𝓝 v) (𝓝 0) := by
    have h : Tendsto g (𝓝 v) (𝓝 (g v)) := hgcont.continuousAt
    simpa [g] using h
  have hev : ∀ᶠ w in 𝓝 v, g w < ε :=
    (tendsto_order.mp hg).2 ε hε
  filter_upwards [hev] with w hw
  change j1EDist (uniformGridStepPath (U := U) δ hδ N w) (uniformGridStepPath (U := U) δ hδ N v) < ε
  exact (j1EDist_uniformGridStepPath_le (U := U) δ hδ N w v).trans_lt hw

/-- Time of a finite grid sample, truncated at the right horizon endpoint. -/
def gridSampleTime {U : ℝ≥0} (δ : ℝ) (hδ : 0 < δ) {N : ℕ}
    (k : Fin (N + 1)) : Horizon U :=
  ⟨min (U : ℝ) ((k : ℕ) * δ), by
    constructor
    · exact le_min U.2 (mul_nonneg (Nat.cast_nonneg _) hδ.le)
    · exact min_le_left _ _⟩

@[simp] lemma gridSampleTime_coe {U : ℝ≥0} (δ : ℝ) (hδ : 0 < δ) {N : ℕ}
    (k : Fin (N + 1)) :
    (gridSampleTime (U := U) δ hδ k : ℝ) = min (U : ℝ) ((k : ℕ) * δ) := rfl

/-- Sample an arbitrary bounded-horizon path and extend the finite samples to
a right-continuous step path on the same horizon. -/
def sampledGridStepPath {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : Horizon U → E) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) : CadlagInterval U E :=
  uniformGridStepPath (U := U) δ hδ N (fun k => x (gridSampleTime (U := U) δ hδ k))

@[simp] lemma sampledGridStepPath_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : Horizon U → E) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (t : Horizon U) :
    sampledGridStepPath x δ hδ N t =
      x (gridSampleTime (U := U) δ hδ
        (saturatedGridIndex N ((uniformJumpClock δ hδ).count t.1))) := rfl

/-- The literal scaled square-ice path sampled on a finite grid and extended
as a càdlàg step path. -/
noncomputable def scaledSquareIceGridStepPath
    (U T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) : CadlagInterval U (WithLp 2 (ℝ × ℝ)) :=
  sampledGridStepPath (scaledSquareIcePath U T a start z) δ hδ N

@[simp] lemma scaledSquareIceGridStepPath_apply
    (U T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (a : ℝ) (start : Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSquareIceGridStepPath U T δ hδ N a start z t =
      scaledSquareIcePath U T a start z (gridSampleTime (U := U) δ hδ
        (saturatedGridIndex N ((uniformJumpClock δ hδ).count t.1))) := rfl

/-- The actual finite-coordinate distortion bound between two sampled
square-ice step paths, using the same grid and the identity time change. -/
theorem j1EDist_scaledSquareIceGridStepPath_le
    (U T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (a : ℝ) (start : Lattice)
    (z z' : RateTwoClockSpace × (ℕ → Choice)) :
    j1EDist (scaledSquareIceGridStepPath U T δ hδ N a start z)
      (scaledSquareIceGridStepPath U T δ hδ N a start z') ≤
      ∑ k : Fin (N + 1), boundedEDist
        (scaledSquareIcePath U T a start z (gridSampleTime (U := U) δ hδ k))
        (scaledSquareIcePath U T a start z' (gridSampleTime (U := U) δ hδ k)) := by
  exact j1EDist_uniformGridStepPath_le (U := U) δ hδ N _ _

/-- Every finite-grid square-ice step path is strongly measurable for the
literal `J₁` Borel structure.  No identification with the product sigma
algebra is used. -/
theorem stronglyMeasurable_scaledSquareIceGridStepPath
    (U T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) (a : ℝ) (start : Lattice) :
    StronglyMeasurable (scaledSquareIceGridStepPath U T δ hδ N a start) := by
  let F : (RateTwoClockSpace × (ℕ → Choice)) →
      (Fin (N + 1) → WithLp 2 (ℝ × ℝ)) := fun z k =>
    scaledSquareIcePath U T a start z (gridSampleTime (U := U) δ hδ k)
  have hF : Measurable F := measurable_pi_lambda _ fun k =>
    measurable_scaledSquareIcePath_apply U T a start (gridSampleTime (U := U) δ hδ k)
  have heq : scaledSquareIceGridStepPath U T δ hδ N a start =
      uniformGridStepPath (U := U) δ hδ N ∘ F := rfl
  rw [heq]
  exact (continuous_uniformGridStepPath (U := U) δ hδ N).stronglyMeasurable.comp_measurable hF

/-- If a specified sequence of these genuine step paths converges pointwise
in `J₁` to the literal path, then strong measurability follows.  The
convergence premise is the remaining analytic obligation; it is not proved
from finite evaluation measurability here. -/
theorem stronglyMeasurable_scaledSquareIcePath_of_tendsto_gridStep
    (U T : ℝ≥0) (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (N : ℕ → ℕ)
    (a : ℝ) (start : Lattice)
    (hconv : ∀ z, Tendsto
      (fun n => scaledSquareIceGridStepPath U T (δ n) (hδ n) (N n) a start z)
      atTop (𝓝 (scaledSquareIcePath U T a start z))) :
    StronglyMeasurable (scaledSquareIcePath U T a start) := by
  apply stronglyMeasurable_of_tendsto (u := atTop)
    (fun n => stronglyMeasurable_scaledSquareIceGridStepPath U T (δ n) (hδ n) (N n) a start)
  rw [tendsto_pi_nhds]
  exact hconv

end
end SquareIce.FullPlaneWalk.QuenchedJ1
