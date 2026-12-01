import SquareIce.Analysis.O2QuantitativeMass

/-!
# O2: quantitative approximation of the stationary comparison fields

For a stream with finite covariance range, orthogonality of the two
closed gradient ranges gives an exact Pythagorean identity for the
two massive approximation errors. This uses the original augmented
action, and avoids a separate spectral density bound for the projected
fields. Pending elaboration and declaration audit.
-/

open scoped BigOperators ENNReal InnerProduct ComplexConjugate Topology
open MeasureTheory InnerProductSpace RCLike Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2HodgeProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2MassZeroCovariance
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2QuantitativeMass

noncomputable section

abbrev ForwardH (D : StationaryModel) := PiLp 2 (fun _ : Fin 2 => phaseH D)

/-- The closed curl range is orthogonal to the closed forward range. -/
theorem closedCurl_le_orthogonal_closedForward (D : StationaryModel) :
    (curlGradient D).range.topologicalClosure ≤
      (forwardGradient D).range.topologicalClosureᗮ := by
  apply Submodule.topologicalClosure_minimal
  · intro y hy
    obtain ⟨u, rfl⟩ := hy
    rw [Submodule.orthogonal_closure, ContinuousLinearMap.orthogonal_range]
    exact adjoint_forwardGradient_curlGradient D u
  · exact Submodule.isClosed_orthogonal _

/-- The mass term for a two-component current, with the exact scalar
resolvent acting on each of its components. -/
def massResidualField (D : StationaryModel) (μ : ℝ) (Y : ForwardH D) : ForwardH D :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 => phaseH D)).symm
    (fun k => (μ : ℂ) • walkResolvent D 2 μ (Y k))

@[simp] theorem massResidualField_apply (D : StationaryModel)
    (μ : ℝ) (Y : ForwardH D) (k : Fin 2) :
    massResidualField D μ Y k = (μ : ℂ) • walkResolvent D 2 μ (Y k) := rfl

/-- For the actual stream current, finite covariance range excludes the
invariant part. The closed curl projection is therefore its complementary
forward projection. -/
theorem curlProjection_streamCurrent_eq_complement (D : StationaryModel)
    (ψ : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪ψ, translateLp D 2 z ψ⟫_ℂ = 0)
    (a b : ℂ) :
    (curlGradient D).range.topologicalClosure.starProjection (streamCurrent D ψ a b) =
      streamCurrent D ψ a b -
        (forwardGradient D).range.topologicalClosure.starProjection (streamCurrent D ψ a b) := by
  let m : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hm (n : ℕ) : 0 < m n := by dsimp [m]; positivity
  have hm0 : Tendsto m atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let Y := streamCurrent D ψ a b
  have hC := tendsto_curlGradient_projection D m hm hm0 Y
  apply PiLp.ext
  intro k
  have hrow := ((PiLp.proj 2 (fun _ : Fin 2 => phaseH D) k :
    ForwardH D →L[ℂ] phaseH D).continuous.tendsto _).comp hC
  have hcomp := tendsto_curlGradient_streamCurrent_complement D m hm hm0 ψ R hzero a b k
  simpa only [Y, PiLp.sub_apply, PiLp.proj_apply] using tendsto_nhds_unique hrow hcomp

/-- Both approximation errors for one actual current are exactly the
orthogonal components of the same massive residual. -/
theorem projection_errors_sq_eq_massResidual_sq (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪ψ, translateLp D 2 z ψ⟫_ℂ = 0)
    (a b : ℂ) :
    let Y := streamCurrent D ψ a b
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 =
      ‖massResidualField D μ Y‖ ^ 2 := by
  dsimp only
  let Y := streamCurrent D ψ a b
  let K := (forwardGradient D).range.topologicalClosure
  let J := (curlGradient D).range.topologicalClosure
  let B := K.starProjection Y
  let F := forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))
  let C := curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))
  have hB : B ∈ K := K.starProjection_apply_mem Y
  have hF : F ∈ K := (forwardGradient D).range.le_topologicalClosure ⟨_, rfl⟩
  have hC : C ∈ J := (curlGradient D).range.le_topologicalClosure ⟨_, rfl⟩
  have hJ : Y - B ∈ J := by
    rw [← curlProjection_streamCurrent_eq_complement D ψ R hzero a b]
    exact J.starProjection_apply_mem Y
  have horth : ⟪B - F, Y - B - C⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal (K.sub_mem hB hF)
      (closedCurl_le_orthogonal_closedForward D (J.sub_mem hJ hC))
  have he : (B - F) + (Y - B - C) = massResidualField D μ Y := by
    apply PiLp.ext
    intro k
    have h := massive_hodge_identity D hμ Y k
    simp only [PiLp.add_apply] at h
    change (B k - F k) + (Y k - B k - C k) =
      (μ : ℂ) • walkResolvent D 2 μ (Y k)
    change F k + C k = Y k - (μ : ℂ) • walkResolvent D 2 μ (Y k) at h
    calc
      _ = Y k - (F k + C k) := by abel
      _ = _ := by rw [h]; abel
  change ‖B - F‖ ^ 2 + ‖Y - B - C‖ ^ 2 = _
  rw [← he, norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero]

/-- The massive residual commutes with the actual constant-vector
stream operator. -/
theorem massResidualField_streamCurrent (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) (a b : ℂ) :
    massResidualField D μ (streamCurrent D ψ a b) =
      streamCurrent D ((μ : ℂ) • walkResolvent D 2 μ ψ) a b := by
  have hcomm (z : Lattice) :
      walkResolvent D 2 μ (phaseTranslate D z ψ) =
        phaseTranslate D z (walkResolvent D 2 μ ψ) := by
    exact congrArg (fun L : phaseH D →L[ℂ] phaseH D => L ψ)
      (convolutionOperator_comp_translate_comm D 2 z (summable_complexWalkKernel hμ))
  apply PiLp.ext
  intro k
  fin_cases k
  · change (μ : ℂ) • walkResolvent D 2 μ (streamCurrent D ψ a b 0) =
      streamCurrent D ((μ : ℂ) • walkResolvent D 2 μ ψ) a b 0
    simp only [streamCurrent_zero, map_smul, map_neg, map_sub, hcomm,
      smul_sub, smul_neg]
    module
  · change (μ : ℂ) • walkResolvent D 2 μ (streamCurrent D ψ a b 1) =
      streamCurrent D ((μ : ℂ) • walkResolvent D 2 μ ψ) a b 1
    simp only [streamCurrent_one, map_smul, map_add, hcomm, smul_add]
    module

/-- The exact Euclidean L2 norm of a constant-vector stream is bounded
using only the isometry of augmented translations. -/
theorem norm_streamCurrent_sq_le (D : StationaryModel)
    (ψ : phaseH D) (a b : ℂ) :
    ‖streamCurrent D ψ a b‖ ^ 2 ≤
      4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) * ‖ψ‖ ^ 2 := by
  have hneg : ‖-ψ - phaseTranslate D (-step 1) ψ‖ ≤ 2 * ‖ψ‖ := by
    calc
      _ ≤ ‖-ψ‖ + ‖phaseTranslate D (-step 1) ψ‖ := norm_sub_le _ _
      _ = 2 * ‖ψ‖ := by
        change ‖-ψ‖ + ‖translateLp D 2 (-step 1) ψ‖ = _
        rw [norm_neg, norm_translateLp, two_mul]
  have hpos : ‖ψ + phaseTranslate D (-step 0) ψ‖ ≤ 2 * ‖ψ‖ := by
    calc
      _ ≤ ‖ψ‖ + ‖phaseTranslate D (-step 0) ψ‖ := norm_add_le _ _
      _ = 2 * ‖ψ‖ := by
        change ‖ψ‖ + ‖translateLp D 2 (-step 0) ψ‖ = _
        rw [norm_translateLp, two_mul]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, streamCurrent_zero,
    streamCurrent_one, norm_smul, norm_smul]
  have hn := pow_le_pow_left₀ (norm_nonneg _) hneg 2
  have hp := pow_le_pow_left₀ (norm_nonneg _) hpos 2
  have hb := mul_le_mul_of_nonneg_left hn (sq_nonneg ‖b‖)
  have ha := mul_le_mul_of_nonneg_left hp (sq_nonneg ‖a‖)
  nlinarith only [hb, ha]

/-- Quantitative celmass estimate for one literal constant-vector
stream current. The radius and second moment refer to the scalar
stream; no covariance range of a projected field is assumed. -/
theorem projection_errors_sq_le_linear_mass (D : StationaryModel)
    {μ : ℝ} (hμ : 0 < μ) (ψ : phaseH D) (R : ℕ)
    (hzero : ∀ z : Lattice, (R : ℝ) ≤ Components.lInfinityDist z 0 →
      re ⟪ψ, translateLp D 2 z ψ⟫_ℂ = 0)
    (a b : ℂ) :
    let Y := streamCurrent D ψ a b
    let B := (forwardGradient D).range.topologicalClosure.starProjection Y
    ‖B - forwardGradient D (walkResolvent D 2 μ ((forwardGradient D).adjoint Y))‖ ^ 2 +
      ‖Y - B - curlGradient D (walkResolvent D 2 μ ((curlGradient D).adjoint Y))‖ ^ 2 ≤
      32 * μ * (((2 * R + 1) ^ 2 : ℕ) : ℝ) *
        ‖ψ‖ ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  dsimp only
  rw [projection_errors_sq_eq_massResidual_sq D hμ ψ R hzero a b,
    massResidualField_streamCurrent D hμ ψ a b]
  have hb := norm_streamCurrent_sq_le D ((μ : ℂ) • walkResolvent D 2 μ ψ) a b
  have hs := norm_mass_walkResolvent_sq_le_linear_mass D hμ ψ R hzero
  have hC : 0 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by positivity
  have ht := hb.trans (mul_le_mul_of_nonneg_left hs hC)
  apply ht.trans_eq
  ring

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2ProjectionErrors
