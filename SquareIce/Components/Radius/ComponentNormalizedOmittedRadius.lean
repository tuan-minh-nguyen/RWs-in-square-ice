import SquareIce.Components.Heights.ComponentNormalizedGlobalGradient
import SquareIce.Components.Moments.ActualCylinderRadiusMoments

/-!
# Omitted-radius convergence for one-copy normalized component cylinders

The inverse-cardinality normalized summands are dominated by the literal
zero-on-infinite component potentials. On a finite marked cylinder, the actual
dyadic bands stabilize to the complete normalized cylinder. A single radius-
tail hypothesis at exponent `β` gives omitted-radius `Lp` convergence for
every natural `1 ≤ p < β`.

This is a finite-cylinder statement on the supplied stationary law. It uses
no independence, global finite-range, or ungradiented-height summability
assumption. The polynomial radius tail remains an explicit input.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace ComponentBandBridge
namespace ComponentNormalized

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

private noncomputable def normalizedDominant
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) : ℝ :=
  ∑ i ∈ s, |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)|

private lemma abs_normalizedSummand_le_abs_potential
    (i : OddFaceIndex) (x : Lattice) (ω : Environment) :
    |normalizedSummand i x ω| ≤
      |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
  by_cases hC : (complementComponent (normalizedHeight ω) i.1).Finite
  · calc
      |normalizedSummand i x ω| ≤ |AEActualBandData.saturatedSummand i x ω| :=
        AEActualBandData.abs_normalizedSummand_le_abs_saturatedSummand (ω := ω) i hC x
      _ = |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
        unfold AEActualBandData.saturatedSummand
        rw [abs_mul]
        have hs : |(oddSpin (normalizedHeight ω) i.1 : ℝ)| = 1 := by
          rcases oddSpin_eq_or (normalizedHeight ω) i.1 with hs | hs <;> simp [hs]
        rw [hs, one_mul]
  · simp [normalizedSummand, AEActualBandData.saturatedSummand,
      componentPotentialOrZero_of_infinite hC]

private lemma measurable_normalizedDominant
    (s : Finset OddFaceIndex) (x : Lattice) : Measurable (normalizedDominant s x) := by
  unfold normalizedDominant
  apply Finset.measurable_sum
  intro i _hi
  exact (Int.cast_continuous.measurable.comp
    (measurable_componentPotentialOrZero i.1 x)).abs

private lemma measurable_normalizedCompleteCylinder
    (s : Finset OddFaceIndex) (x : Lattice) :
    Measurable (fun ω => normalizedCompleteCylinder s x ω) := by
  unfold normalizedCompleteCylinder
  apply Finset.measurable_sum
  intro i _hi
  exact measurable_normalizedSummand i x

private lemma measurable_normalizedDyadicPartialCylinder
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) :
    Measurable (fun ω => normalizedDyadicPartialCylinder D hfinite N s x ω) := by
  unfold normalizedDyadicPartialCylinder
  apply Finset.measurable_sum
  intro n _hn
  apply Finset.measurable_sum
  intro i _hi
  exact Measurable.ite
    ((AEActualBandData.dyadicBand D hfinite n).measurableSet_isActiveAt i x)
    (measurable_normalizedSummand i x) measurable_const

private lemma abs_normalizedCompleteCylinder_le_dominant
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    |normalizedCompleteCylinder s x ω| ≤ normalizedDominant s x ω := by
  unfold normalizedCompleteCylinder normalizedDominant
  calc
    |∑ i ∈ s, normalizedSummand i x ω| ≤ ∑ i ∈ s, |normalizedSummand i x ω| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _hi
      exact abs_normalizedSummand_le_abs_potential i x ω

private lemma abs_normalizedDyadicPartialCylinder_le_dominant
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    |normalizedDyadicPartialCylinder D hfinite N s x ω| ≤ normalizedDominant s x ω := by
  have hterm (i : OddFaceIndex) :
      |∑ n ∈ Finset.range (N + 1),
        if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
          normalizedSummand i x ω else 0| ≤
        |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
    by_cases hex : ∃ n ∈ Finset.range (N + 1),
        (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω
    · obtain ⟨n, hnmem, hn⟩ := hex
      have heq : (∑ n ∈ Finset.range (N + 1),
          if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
            normalizedSummand i x ω else 0) = normalizedSummand i x ω := by
        rw [Finset.sum_eq_single n]
        · rw [if_pos hn]
        · intro b _hb hbn
          rw [if_neg]
          intro hb
          exact hbn (AEActualBandData.isActiveAt_dyadicBand_unique
            D hfinite i x ω hb hn)
        · intro hn'
          exact (hn' hnmem).elim
      rw [heq]
      exact abs_normalizedSummand_le_abs_potential i x ω
    · push Not at hex
      have heq : (∑ n ∈ Finset.range (N + 1),
          if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
            normalizedSummand i x ω else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [if_neg (hex n hn)]
      rw [heq, abs_zero]
      exact abs_nonneg _
  unfold normalizedDyadicPartialCylinder normalizedDominant
  rw [Finset.sum_comm]
  calc
    |∑ i ∈ s, ∑ n ∈ Finset.range (N + 1),
        if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
          normalizedSummand i x ω else 0| ≤
        ∑ i ∈ s, |∑ n ∈ Finset.range (N + 1),
          if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then
            normalizedSummand i x ω else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |(componentPotentialOrZero (normalizedHeight ω) i.1 x : ℝ)| := by
      apply Finset.sum_le_sum
      intro i _hi
      exact hterm i

private lemma memLp_normalizedDominant_of_large_tail
    {D : StationaryModel} (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (x : Lattice) :
    MemLp (normalizedDominant s x) (p : ℝ≥0∞) D.π := by
  unfold normalizedDominant
  apply memLp_finsetSum s
  intro i _hi
  exact memLp_abs_componentPotentialOrZero_of_large_tail
    i.1 x i.2 C β hC p hp0 hp (htail i)

private lemma tendsto_normalizedDyadicPartialCylinder
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (s : Finset OddFaceIndex) (x : Lattice) (ω : Environment) :
    Tendsto (fun N => normalizedDyadicPartialCylinder D hfinite N s x ω) atTop
      (𝓝 (normalizedCompleteCylinder s x ω)) := by
  apply tendsto_atTop_of_eventually_const
    (i₀ := AEActualBandData.cylinderExhaustionLevel D hfinite s x ω)
  intro N hN
  exact normalizedDyadicPartialCylinder_eq_complete D hfinite N s x ω
    ((AEActualBandData.cylinderExhausted_exhaustionLevel D hfinite s x ω).mono hN)

/-- The complete one-copy finite cylinder inherits every natural `Lp` moment
strictly below the exponent of the literal per-seed component-radius tail. -/
theorem memLp_normalizedCompleteCylinder_of_large_tail
    {D : StationaryModel} (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (x : Lattice) :
    MemLp (fun ω => normalizedCompleteCylinder s x ω) (p : ℝ≥0∞) D.π := by
  apply (memLp_normalizedDominant_of_large_tail C β hC p hp0 hp htail s x).mono'
    (measurable_normalizedCompleteCylinder s x).aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    simpa only [Real.norm_eq_abs] using abs_normalizedCompleteCylinder_le_dominant s x ω)

/-- Every normalized dyadic partial cylinder has the same finite-cylinder `Lp`
bound, with no factor equal to the number of retained dyadic bands. -/
theorem memLp_normalizedDyadicPartialCylinder_of_large_tail
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp0 : 0 < p) (hp : (p : ℝ) < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (N : ℕ) (s : Finset OddFaceIndex) (x : Lattice) :
    MemLp (fun ω => normalizedDyadicPartialCylinder D hfinite N s x ω)
      (p : ℝ≥0∞) D.π := by
  apply (memLp_normalizedDominant_of_large_tail C β hC p hp0 hp htail s x).mono'
    (measurable_normalizedDyadicPartialCylinder hfinite N s x).aestronglyMeasurable
  exact ae_of_all _ (fun ω => by
    simpa only [Real.norm_eq_abs] using
      abs_normalizedDyadicPartialCylinder_le_dominant hfinite N s x ω)

private theorem tendsto_eLpNorm_normalizedOmittedRadius_with_finiteness
    {D : StationaryModel}
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (C β : ℝ) (hC : 0 ≤ C) (p : ℕ)
    (hp1 : 1 ≤ p) (hp : (p : ℝ) < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (x : Lattice) :
    Tendsto (fun N => eLpNorm (fun ω =>
      normalizedCompleteCylinder s x ω -
        normalizedDyadicPartialCylinder D hfinite N s x ω) (p : ℝ≥0∞) D.π)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by omega
  have hpE : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp1
  have hpTop : (p : ℝ≥0∞) ≠ ∞ := by simp
  have hdom := memLp_normalizedDominant_of_large_tail C β hC p hp0 hp htail s x
  have hui : UnifIntegrable
      (fun N ω => normalizedDyadicPartialCylinder D hfinite N s x ω)
      (p : ℝ≥0∞) D.π :=
    AEActualBandData.unifIntegrable_of_memLp_dominates hpE hpTop hdom
      (fun N => ae_of_all _ (fun ω => by
        simpa only [Real.norm_eq_abs] using
          abs_normalizedDyadicPartialCylinder_le_dominant hfinite N s x ω))
  have hfull := memLp_normalizedCompleteCylinder_of_large_tail
    C β hC p hp0 hp htail s x
  have hlim : Tendsto (fun N => eLpNorm
      ((fun ω => normalizedDyadicPartialCylinder D hfinite N s x ω) -
        (fun ω => normalizedCompleteCylinder s x ω)) (p : ℝ≥0∞) D.π)
      atTop (𝓝 0) := by
    apply tendsto_Lp_finite_of_tendsto_ae hpE hpTop
      (fun N => (measurable_normalizedDyadicPartialCylinder
        hfinite N s x).aestronglyMeasurable) hfull hui
    exact ae_of_all _ (fun ω => tendsto_normalizedDyadicPartialCylinder hfinite s x ω)
  have heq : (fun N => eLpNorm (fun ω =>
      normalizedCompleteCylinder s x ω -
        normalizedDyadicPartialCylinder D hfinite N s x ω) (p : ℝ≥0∞) D.π) =
      (fun N => eLpNorm
        ((fun ω => normalizedDyadicPartialCylinder D hfinite N s x ω) -
          (fun ω => normalizedCompleteCylinder s x ω)) (p : ℝ≥0∞) D.π) := by
    funext N
    rw [show (fun ω => normalizedCompleteCylinder s x ω -
        normalizedDyadicPartialCylinder D hfinite N s x ω) =
        -((fun ω => normalizedDyadicPartialCylinder D hfinite N s x ω) -
          (fun ω => normalizedCompleteCylinder s x ω)) by
      funext ω
      simp only [Pi.neg_apply, Pi.sub_apply]
      ring]
    exact eLpNorm_neg _ _ _
  rw [heq]
  exact hlim

/-- **Finite-cylinder omitted-radius convergence from the radius tail alone.**
The same polynomial tail proves the a.e. finiteness needed to define the actual
bands. For every natural `1 ≤ p < β`, their normalized partial sums converge
in `Lp` to the complete one-copy cylinder. -/
theorem tendsto_eLpNorm_normalizedOmittedRadius_of_large_tail
    {D : StationaryModel} (C β : ℝ) (hC : 0 ≤ C) (hβ : 0 < β) (p : ℕ)
    (hp1 : 1 ≤ p) (hp : (p : ℝ) < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (x : Lattice) :
    let hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω :=
      fun seed => ae_finiteComponent_of_dkklm_radius_tail
        D seed.1 C β hβ (htail seed)
    Tendsto (fun N => eLpNorm (fun ω =>
      normalizedCompleteCylinder s x ω -
        normalizedDyadicPartialCylinder D hfinite N s x ω) (p : ℝ≥0∞) D.π)
      atTop (𝓝 0) := by
  exact tendsto_eLpNorm_normalizedOmittedRadius_with_finiteness
    (fun seed => ae_finiteComponent_of_dkklm_radius_tail
      D seed.1 C β hβ (htail seed)) C β hC p hp1 hp htail s x

/-- The retained normalized finite-cylinder second moments converge to the
complete second moment when the radius-tail exponent exceeds two. This is the
`L²` statistic of the actual changing bands, not a projective independent-sign
variance or a changing-cell minimizer estimate. -/
theorem tendsto_integral_normalizedDyadicPartialCylinder_sq_of_large_tail
    {D : StationaryModel} (C β : ℝ) (hC : 0 ≤ C) (hβ : 2 < β)
    (htail : ∀ i : OddFaceIndex, ∀ L ≥ 64,
      D.π (componentRadiusTail i.1 L) ≤ ENNReal.ofReal (C * L ^ (-β)))
    (s : Finset OddFaceIndex) (x : Lattice) :
    let hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω :=
      fun seed => ae_finiteComponent_of_dkklm_radius_tail
        D seed.1 C β (by linarith) (htail seed)
    Tendsto (fun N => ∫ ω,
      (normalizedDyadicPartialCylinder D hfinite N s x ω) ^ 2 ∂D.π) atTop
      (𝓝 (∫ ω, (normalizedCompleteCylinder s x ω) ^ 2 ∂D.π)) := by
  let hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω :=
    fun seed => ae_finiteComponent_of_dkklm_radius_tail
      D seed.1 C β (by linarith) (htail seed)
  have hdom : MemLp (normalizedDominant s x) 2 D.π :=
    memLp_normalizedDominant_of_large_tail C β hC 2 (by omega)
      (by exact_mod_cast hβ) htail s x
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ω => normalizedDominant s x ω ^ 2)
  · exact Filter.Eventually.of_forall (fun N =>
      ((measurable_normalizedDyadicPartialCylinder hfinite N s x).pow_const 2).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun N => ae_of_all _ (fun ω => by
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_normalizedDyadicPartialCylinder_le_dominant hfinite N s x ω) 2))
  · exact hdom.integrable_sq
  · exact ae_of_all _ (fun ω => (tendsto_normalizedDyadicPartialCylinder hfinite s x ω).pow 2)

end
end ComponentNormalized
end ComponentBandBridge
end SquareIce
