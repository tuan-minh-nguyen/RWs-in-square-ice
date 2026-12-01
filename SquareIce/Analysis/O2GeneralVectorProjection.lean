import SquareIce.Analysis.O2CellProjectionLp

/-!
# O2: arbitrary constant-vector stationary projection estimate

Extend the two basis estimates by actual linearity of the orthogonal
projection and the almost-everywhere addition and scalar multiplication
identities for L2 representatives. The norm is the pointwise Euclidean norm.
Pending elaboration and audit. The real-subspace identification is separate.
-/

open scoped InnerProduct BigOperators ENNReal NNReal Topology InnerProductSpace ComplexConjugate
open MeasureTheory Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection

open SquareIce InfiniteVolume InfiniteVolume.PhaseAugmented
open InfiniteVolume.PhaseAugmented.StreamResolvent
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2ForwardProjection
open InfiniteVolume.PhaseAugmented.StreamResolvent.O2CellProjectionLp

noncomputable section

/-- The literal stationary current for an arbitrary constant two-vector. -/
def streamCurrent (D : StationaryModel) (ψ : phaseH D) (a b : ℂ) :
    PiLp 2 (fun _ : Fin 2 => phaseH D) :=
  a • streamCurrentOne D ψ + b • streamCurrentTwo D ψ

@[simp] theorem streamCurrent_zero (D : StationaryModel) (ψ : phaseH D) (a b : ℂ) :
    streamCurrent D ψ a b 0 = b • (-ψ - phaseTranslate D (-step 1) ψ) := by
  simp [streamCurrent, PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem streamCurrent_one (D : StationaryModel) (ψ : phaseH D) (a b : ℂ) :
    streamCurrent D ψ a b 1 = a • (ψ + phaseTranslate D (-step 0) ψ) := by
  simp [streamCurrent, PiLp.add_apply, PiLp.smul_apply]

/-- The arbitrary-vector divergence is the corresponding linear combination
of the two actual manuscript sources. -/
theorem adjoint_forwardGradient_streamCurrent (D : StationaryModel)
    (ψ : phaseH D) (a b : ℂ) :
    (forwardGradient D).adjoint (streamCurrent D ψ a b) =
      a • phaseForcingOne D 2 ψ + b • phaseForcingTwo D 2 ψ := by
  simp only [streamCurrent, map_add, map_smul,
    adjoint_forwardGradient_streamCurrentOne, adjoint_forwardGradient_streamCurrentTwo]

/-- Addition of L2 classes agrees with pointwise addition almost everywhere. -/
theorem forwardField_add_ae (D : StationaryModel)
    (Y Z : PiLp 2 (fun _ : Fin 2 => phaseH D)) :
    forwardField D (Y + Z) =ᵐ[law D] (forwardField D Y + forwardField D Z) := by
  have h (k : Fin 2) : ((Y k + Z k : phaseH D) : Ω → ℂ) =ᵐ[law D]
      ((Y k : Ω → ℂ) + (Z k : Ω → ℂ)) := Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply PiLp.ext
  intro k
  simpa only [forwardField_apply, Pi.add_apply, PiLp.add_apply] using hω k

/-- Scalar multiplication has the corresponding almost-everywhere identity. -/
theorem forwardField_smul_ae (D : StationaryModel)
    (Y : PiLp 2 (fun _ : Fin 2 => phaseH D)) (c : ℂ) :
    forwardField D (c • Y) =ᵐ[law D] (c • forwardField D Y) := by
  have h (k : Fin 2) : ((c • Y k : phaseH D) : Ω → ℂ) =ᵐ[law D]
      c • (Y k : Ω → ℂ) := Lp.coeFn_smul _ _
  filter_upwards [ae_all_iff.mpr h] with ω hω
  apply PiLp.ext
  intro k
  simpa only [forwardField_apply, Pi.smul_apply, PiLp.smul_apply] using hω k

/-- Minkowski and homogeneity in the original physical norm. -/
theorem memLp_forwardField_linearCombination (D : StationaryModel)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Y Z : PiLp 2 (fun _ : Fin 2 => phaseH D)) (a b : ℂ)
    (hY : MemLp (forwardField D Y) p (law D))
    (hZ : MemLp (forwardField D Z) p (law D)) :
    MemLp (forwardField D (a • Y + b • Z)) p (law D) ∧
      eLpNorm (forwardField D (a • Y + b • Z)) p (law D) ≤
        ‖a‖ₑ * eLpNorm (forwardField D Y) p (law D) +
          ‖b‖ₑ * eLpNorm (forwardField D Z) p (law D) := by
  have he : forwardField D (a • Y + b • Z) =ᵐ[law D]
      (a • forwardField D Y + b • forwardField D Z) := by
    filter_upwards [forwardField_add_ae D (a • Y) (b • Z),
      forwardField_smul_ae D Y a, forwardField_smul_ae D Z b] with ω hω hYa hZb
    simpa only [Pi.add_apply, Pi.smul_apply, hYa, hZb] using hω
  have ha := hY.const_smul a
  have hb := hZ.const_smul b
  refine ⟨(memLp_congr_ae he).2 (ha.add hb), ?_⟩
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ eLpNorm (a • forwardField D Y) p (law D) +
        eLpNorm (b • forwardField D Z) p (law D) :=
      eLpNorm_add_le ha.aestronglyMeasurable hb.aestronglyMeasurable (Fact.out : 1 ≤ p)
    _ = _ := by rw [eLpNorm_const_smul, eLpNorm_const_smul]

/-- The estimate celmult for arbitrary constant complex coefficients.
In particular it applies to real coefficients. The extended norm is finite
by the membership conclusion. -/
theorem memLp_projectedStream (D : StationaryModel) (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] (hp : 1 < p)
    (m : ℕ → ℝ) (hm : ∀ n, 0 < m n) (hm0 : Tendsto m atTop (𝓝 0))
    (f : Ω → ℂ) (hf2 : MemLp f 2 (law D)) (hfp : MemLp f p (law D))
    (a b : ℂ) :
    let Y := (forwardGradient D).range.topologicalClosure.starProjection
      (streamCurrent D (hf2.toLp f) a b)
    MemLp (forwardField D Y) p (law D) ∧
      eLpNorm (forwardField D Y) p (law D) ≤
        (‖a‖ₑ + ‖b‖ₑ) * (2 * forwardRowBudget D p f) := by
  dsimp only
  let P := (forwardGradient D).range.topologicalClosure.starProjection
  let Y := P (streamCurrentOne D (hf2.toLp f))
  let Z := P (streamCurrentTwo D (hf2.toLp f))
  have hY := memLp_projectedStreamOne D p hp m hm hm0 f hf2 hfp
  have hZ := memLp_projectedStreamTwo D p hp m hm hm0 f hf2 hfp
  change MemLp (forwardField D (P (streamCurrent D (hf2.toLp f) a b))) p (law D) ∧ _
  have he : P (streamCurrent D (hf2.toLp f) a b) = a • Y + b • Z := by
    simp only [P, Y, Z, streamCurrent, map_add, map_smul]
  rw [he]
  obtain ⟨hmem, hbound⟩ := memLp_forwardField_linearCombination D p Y Z a b hY.1 hZ.1
  refine ⟨hmem, hbound.trans ?_⟩
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left hY.2 zero_le)
    (mul_le_mul_of_nonneg_left hZ.2 zero_le)

end

end SquareIce.InfiniteVolume.PhaseAugmented.StreamResolvent.O2GeneralVectorProjection
