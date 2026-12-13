import SquareIce.Components.Bands.CoherentSomeChangingBand

/-!
# Quantitative nondegeneracy in every sufficiently large dyadic window

An active physical component contributes at least one to the duplicate-free
rooted shell energy. Since a rooted component activates at exactly one
native dyadic level, the radius tail gives a quantitative lower bound for
the sum of native second moments over every initial dyadic window. Finite
pigeonhole then selects one level in that window; unlike the earlier bare
`∃ n` theorem, the selected level and its lower bound are explicit functions
of the prescribed window.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Classical Set Topology Metric
open SquareIce.Components SquareIce.InfiniteVolume
open SquareIce.ComponentBandBridge.ComponentConditionalOrthogonality
open SquareIce.ComponentBandBridge.PhysicalComponentConditionalMoments
open SquareIce.ComponentBandBridge.ActualNormalizedSourceEnergy
open SquareIce.ComponentBandBridge.CompatibleO1.UnsignedCovariance
open SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand

open CoherentE3 CoherentConsumer ComponentNormalized E3Integrity
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentSomeChangingBand

noncomputable section

/-- One active class contributes at least one to the real rooted shell
energy: its potential is a nonzero integer and all other summands are
nonnegative. -/
theorem one_le_rootedShellEnergy_of_active {h : Lattice → ℤ} {s : Finset Lattice}
    (a : s) {x : Lattice} {R L : ℝ}
    (ha : RootedActive h a.1 x R L) :
    1 ≤ rootedShellEnergy h s x R L := by
  classical
  let c : RootedComponentClass h s := Quotient.mk (rootedSeedSetoid h s) a
  have hc : RootedClassActive h s c x R L :=
    (rootedClassActive_mk a x R L).mpr ha
  let z : ℤ := componentPotentialOrZero h (rootedClassRepresentative c) x
  have hz : z ≠ 0 := hc.1
  have hzR : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  have hsq : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    calc
      (1 : ℝ) ≤ |(z : ℝ)| := hzR
      _ ≤ |(z : ℝ)| ^ 2 := by nlinarith [abs_nonneg (z : ℝ)]
      _ = (z : ℝ) ^ 2 := sq_abs _
  have hone : (1 : ℝ) ≤ if RootedClassActive h s c x R L then
      (componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ) ^ 2
    else 0 := by
    rw [if_pos hc]
    exact hsq
  unfold rootedShellEnergy
  apply hone.trans
  exact Finset.single_le_sum
    (f := fun d : RootedComponentClass h s =>
      if RootedClassActive h s d x R L then
        (componentPotentialOrZero h (rootedClassRepresentative d) x : ℝ) ^ 2
      else 0)
    (fun d _hd => by split_ifs <;> positivity)
    (Finset.mem_univ c)

/-- On a good common cylinder, an active rooted mark forces the physical
same-scale second moment to be at least one, not merely strictly positive. -/
theorem one_le_physicalSameScaleMoment_of_good_of_isActiveAt
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) {ω : Environment}
    (hgood : GoodSeeds (commonDyadicCylinder D hfinite n n i.1 i.1) ω)
    (hactive : (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i i.1 ω) :
    1 ≤ physicalSameScaleMoment D hfinite n i.1 i.1 ω := by
  classical
  let s := commonDyadicCylinder D hfinite n n i.1 i.1
  let r := rootedSeedCandidates i.1 ((2 : ℝ) ^ n)
  have hi : i ∈ s := by
    apply Finset.mem_union_left _
    exact (AEActualBandData.dyadicBand D hfinite n).mem_seedBoxCandidates_of_active
      hactive
  have hs : s.image (fun j : OddFaceIndex => j.1) = r := by
    dsimp only [s, r]
    rw [show commonDyadicCylinder D hfinite n n i.1 i.1 =
        (AEActualBandData.dyadicBand D hfinite n).seedBoxCandidates i.1 by
      simp [commonDyadicCylinder]]
    exact image_dyadicCandidates_eq_rooted D hfinite n i.1
  have hr : r = rootedSeedCandidates i.1 (2 * dyadicScale n) := by
    dsimp only [r]
    rw [two_mul_dyadicScale]
  have hir : i.1 ∈ r := by
    rw [← hs]
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  let a : r := ⟨i.1, hir⟩
  have ha : RootedActive (normalizedHeight ω) a.1 i.1
      (dyadicScale n) (2 * dyadicScale n) := by
    apply (rootedActive_iff_radiusActiveAt i i.1 (dyadicScale n)).mpr
    exact hactive
  rw [physicalSameScaleMoment_of_good D hfinite n i.1 i.1 hgood,
    componentMoment_eq_rootedShellEnergy hs hr hgood]
  exact one_le_rootedShellEnergy_of_active a ha

/-- The native second moment is the integral of its actual conditional
physical-component moment. -/
private theorem integral_normalizedValue_sq_eq_physical
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (n : ℕ) (i : OddFaceIndex) :
    (∫ ω, (AEActualBandData.normalizedValue
        (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π) =
      ∫ ω, physicalSameScaleMoment D hfinite n i.1 i.1 ω ∂D.π := by
  calc
    _ = ∫ ω, originalUnsignedCrossKernel D hfinite n n i.1 i.1 ω ∂D.π :=
      integral_originalSecondMoment_eq_unsignedCrossKernel S hfinite n i.1
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => originalUnsignedCrossKernel_eq_physicalSameScaleMoment
        D hfinite n i.1 ω)

/-- The probability that the rooted component is trapped in the cutoff window
is a lower bound for the sum of the physical moments in that window. -/
theorem measureReal_radiusWindow_compl_le_sum_integral_physical
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (i : OddFaceIndex) (N : ℕ) :
    D.π.real {ω | ENNReal.ofReal ((2 : ℝ) ^ N) <
        componentRadiusTop (normalizedHeight ω) i.1}ᶜ ≤
      ∑ n ∈ Finset.range (N + 1),
        ∫ ω, physicalSameScaleMoment D hfinite n i.1 i.1 ω ∂D.π := by
  classical
  let B : Set Environment := {ω | ENNReal.ofReal ((2 : ℝ) ^ N) <
    componentRadiusTop (normalizedHeight ω) i.1}
  have hB : MeasurableSet B := measurableSet_componentRadiusTop_gt i.1 ((2 : ℝ) ^ N)
  have hgood : ∀ᵐ ω ∂D.π, ∀ n,
      GoodSeeds (commonDyadicCylinder D hfinite n n i.1 i.1) ω := by
    rw [ae_all_iff]
    intro n
    exact ae_goodSeeds D hfinite (commonDyadicCylinder D hfinite n n i.1 i.1)
  have hpoint : Bᶜ.indicator (fun _ => (1 : ℝ)) ≤ᵐ[D.π]
      fun ω => ∑ n ∈ Finset.range (N + 1),
        physicalSameScaleMoment D hfinite n i.1 i.1 ω := by
    filter_upwards [hgood, hfinite i] with ω hg hC
    by_cases hsafe : ω ∈ Bᶜ
    · rw [Set.indicator_of_mem hsafe]
      have htop : componentRadiusTop (normalizedHeight ω) i.1 ≤
          ENNReal.ofReal ((2 : ℝ) ^ N) := by
        exact le_of_not_gt hsafe
      rw [componentRadiusTop_of_finite hC] at htop
      have hr : dualRadius (normalizedHeight ω) i.1 hC ≤ (2 : ℝ) ^ N :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htop
      have hp : componentPotential (normalizedHeight ω) i.1 hC i.1 ≠ 0 := by
        rcases componentPotential_seed_eq_one_or_neg_one
          (normalizedHeight ω) i.2 hC with hi | hi <;> rw [hi] <;> norm_num
      obtain ⟨n, hl, hu⟩ := exists_mem_dyadicScale
        (one_le_dualRadius (normalizedHeight ω) i.1 hC)
      have hnN : n ≤ N := by
        by_contra hn
        have hNn : N + 1 ≤ n := by omega
        have hmono : (2 : ℝ) ^ N ≤ dyadicScale n := by
          have hm := strictMono_dyadicScale.monotone hNn
          simpa only [dyadicScale_succ] using hm
        linarith
      have hactive : (AEActualBandData.dyadicBand D hfinite n).IsActiveAt
          i i.1 ω := ⟨hC, hp, hl, hu⟩
      have hPn : 1 ≤ physicalSameScaleMoment D hfinite n i.1 i.1 ω :=
        one_le_physicalSameScaleMoment_of_good_of_isActiveAt
          D hfinite n i (hg n) hactive
      apply hPn.trans
      exact Finset.single_le_sum
        (fun m _hm => physicalSameScaleMoment_self_nonneg D hfinite m i.1 ω)
        (Finset.mem_range.mpr (by omega))
    · rw [Set.indicator_of_notMem hsafe]
      exact Finset.sum_nonneg
        (fun n _hn => physicalSameScaleMoment_self_nonneg D hfinite n i.1 ω)
  have hsumint : Integrable (fun ω => ∑ n ∈ Finset.range (N + 1),
      physicalSameScaleMoment D hfinite n i.1 i.1 ω) D.π :=
    integrable_finsetSum _ (fun n _hn => integrable_physicalSameScaleMoment
      D hfinite n i.1 i.1)
  calc
    D.π.real Bᶜ = ∫ ω, Bᶜ.indicator (fun _ => (1 : ℝ)) ω ∂D.π :=
      (integral_indicator_one hB.compl).symm
    _ ≤ ∫ ω, ∑ n ∈ Finset.range (N + 1),
        physicalSameScaleMoment D hfinite n i.1 i.1 ω ∂D.π :=
      integral_mono_ae ((integrable_const 1).indicator hB.compl) hsumint hpoint
    _ = ∑ n ∈ Finset.range (N + 1),
        ∫ ω, physicalSameScaleMoment D hfinite n i.1 i.1 ω ∂D.π :=
      integral_finsetSum _ (fun n _hn => integrable_physicalSameScaleMoment
        D hfinite n i.1 i.1)

/-- Explicit lower bound for the complete native second-moment budget in the
window `0 … N`, using the established radius tail. -/
theorem one_sub_radiusTail_le_sum_integral_normalizedValue_sq
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (i : OddFaceIndex) (N : ℕ) (hN : 6 ≤ N) :
    1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) ≤
      ∑ n ∈ Finset.range (N + 1),
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π := by
  let B : Set Environment := {ω | ENNReal.ofReal ((2 : ℝ) ^ N) <
    componentRadiusTop (normalizedHeight ω) i.1}
  have hB : MeasurableSet B := measurableSet_componentRadiusTop_gt i.1 ((2 : ℝ) ^ N)
  have hL : (64 : ℝ) ≤ (2 : ℝ) ^ N := by
    calc
      (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hN
  have htail := componentRadiusTop_tail_of_crossingArmTails D E hradius i.1
    ((2 : ℝ) ^ N) hL
  have htailReal : D.π.real B ≤
      (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) := by
    rw [Measure.real_def]
    have hreal := (ENNReal.toReal_le_toReal (measure_ne_top D.π B)
      ENNReal.ofReal_ne_top).mpr htail
    have hc : 0 ≤ (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) := by
      positivity
    rwa [ENNReal.toReal_ofReal hc] at hreal
  have hsafe : 1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) ≤
      D.π.real Bᶜ := by
    rw [measureReal_compl hB, probReal_univ]
    linarith
  apply hsafe.trans
  rw [show B = {ω | ENNReal.ofReal ((2 : ℝ) ^ N) <
    componentRadiusTop (normalizedHeight ω) i.1} from rfl]
  simpa only [integral_normalizedValue_sq_eq_physical S hfinite] using
    measureReal_radiusWindow_compl_le_sum_integral_physical D hfinite i N

/-- **Quantitative nondegeneracy in a prescribed dyadic window.** There is a
level `n ≤ N` whose native normalized second moment is at least the displayed
window average. The statement is useful whenever the numerator is positive;
`N ≥ 6` is only the domain of the established radius-tail estimate. -/
theorem exists_normalizedValue_sq_window_lower
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (i : OddFaceIndex) (N : ℕ) (hN : 6 ≤ N) :
    ∃ n ≤ N,
      (1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)) /
          (N + 1 : ℝ) ≤
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π := by
  let q : ℝ := 1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)
  let a : ℕ → ℝ := fun n => ∫ ω, (AEActualBandData.normalizedValue
    (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π
  have hsum : q ≤ ∑ n ∈ Finset.range (N + 1), a n :=
    one_sub_radiusTail_le_sum_integral_normalizedValue_sq
      S hfinite E hradius i N hN
  have hconst : (∑ _n ∈ Finset.range (N + 1), q / (N + 1 : ℝ)) = q := by
    have hne : (N + 1 : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num only [Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel₀ q hne
  have havg : (∑ _n ∈ Finset.range (N + 1), q / (N + 1 : ℝ)) ≤
      ∑ n ∈ Finset.range (N + 1), a n := by
    rw [hconst]
    exact hsum
  obtain ⟨n, hn, hbound⟩ := Finset.exists_le_of_sum_le
    ⟨0, Finset.mem_range.mpr (by omega)⟩ havg
  exact ⟨n, Nat.le_of_lt_succ (Finset.mem_range.mp hn), hbound⟩

/-- The explicit window lower bound is strictly positive as soon as the
radius-tail term is below one. -/
theorem exists_normalizedValue_sq_window_pos_of_tail_lt_one
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (i : OddFaceIndex) (N : ℕ) (hN : 6 ≤ N)
    (htail : (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) < 1) :
    ∃ n ≤ N, 0 < (1 - (2 * (32 : ℝ) ^ E.beta) *
        ((2 : ℝ) ^ N) ^ (-E.beta)) / (N + 1 : ℝ) ∧
      (1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)) /
          (N + 1 : ℝ) ≤
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π := by
  obtain ⟨n, hn, hbound⟩ := exists_normalizedValue_sq_window_lower
    S hfinite E hradius i N hN
  have hδ : 0 < (1 - (2 * (32 : ℝ) ^ E.beta) *
      ((2 : ℝ) ^ N) ^ (-E.beta)) / (N + 1 : ℝ) :=
    div_pos (by linarith) (by positivity)
  exact ⟨n, hn, hδ, hbound⟩

/-- Eventually every prescribed dyadic window contains a level with the
explicit strictly positive lower bound.  The radius-tail arithmetic threshold
is discharged from `E.beta_pos`; it is not an additional model hypothesis. -/
theorem eventually_exists_normalizedValue_sq_window_pos
    {D : StationaryModel} (S : CoherentE3Input D)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hradius : ActualRadiusCircuitInterface D E)
    (i : OddFaceIndex) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≤ N,
      0 < (1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)) /
          (N + 1 : ℝ) ∧
      (1 - (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta)) /
          (N + 1 : ℝ) ≤
        ∫ ω, (AEActualBandData.normalizedValue
          (AEActualBandData.dyadicBand D hfinite n) i.1 ω) ^ 2 ∂D.π := by
  have hpow : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hzero : Tendsto
      (fun N : ℕ => (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop E.beta_pos).comp hpow).const_mul
      (2 * (32 : ℝ) ^ E.beta)
  have hsmall : ∀ᶠ N : ℕ in atTop,
      (2 * (32 : ℝ) ^ E.beta) * ((2 : ℝ) ^ N) ^ (-E.beta) < 1 :=
    hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_ge_atTop 6, hsmall] with N hN htail
  exact exists_normalizedValue_sq_window_pos_of_tail_lt_one
    S hfinite E hradius i N hN htail

end

end SquareIce.ComponentBandBridge.CompatibleO1.CoherentWindowChangingBand
