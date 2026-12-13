import SquareIce.Analysis.HeightSpectrum.CumulativeNonperiodicSpectral
import SquareIce.Components.Heights.ComponentNormalizedGlobalGradient

/-!
# Generation of the original height by cumulative one-copy cutoffs

The cumulative normalized field is evaluated here on an oriented even-to-odd
face edge. Only the finite component at the odd endpoint contributes to the
all-component gradient. We identify the cumulative cutoff on that component,
prove its exact dyadic-cascade representation, and show that it stabilizes to
the literal normalized-height increment once the cutoff contains the component
radius. A single almost-everywhere finite-component event suffices for all
oriented edges simultaneously.

These are deterministic geometric identities and pointwise generation results.
They do not assert value-level summability, spectral additivity, conditional
sign orthogonality, `qhcomp`, or any statistical property beyond the explicitly
supplied almost-everywhere component finiteness.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce.Analysis.CumulativeNormalizedGeneration

open SquareIce SquareIce.InfiniteVolume
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.ComponentBandBridge.SaturatedActualPhase
open SquareIce.Analysis.CumulativeNonperiodicSpectral

noncomputable section

/-- The all-component one-copy gradient retained by the literal radius cutoff.
Activity is tested at `v`, as in `globalNormalizedBandGradient`; on an oriented
even-to-odd edge this is the unique component capable of contributing. -/
noncomputable def cumulativeNormalizedGradient (N : ℕ) (u v : Lattice)
    (ω : Environment) : ℝ :=
  ∑' i : OddFaceIndex, if CutoffActiveAt N i v ω then
    normalizedSummand i v ω - normalizedSummand i u ω else 0

private lemma normalizedSummand_sub_eq_zero_of_not_mem
    {ω : Environment} {i : OddFaceIndex} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hv : v ∉ complementComponent (normalizedHeight ω) i.1) :
    normalizedSummand i v ω - normalizedSummand i u ω = 0 := by
  by_cases hC : (complementComponent (normalizedHeight ω) i.1).Finite
  · have hg := componentPotential_gradient (normalizedHeight ω) i.1 hC huv
    rw [componentForm_even_not_mem 1 _ hu hv] at hg
    have hgR : (componentPotential (normalizedHeight ω) i.1 hC v : ℝ) =
        componentPotential (normalizedHeight ω) i.1 hC u := by
      exact_mod_cast sub_eq_zero.mp hg
    simp only [normalizedSummand, AEActualBandData.saturatedSummand,
      componentPotentialOrZero_of_finite hC]
    rw [hgR]
    ring
  · simp [normalizedSummand, AEActualBandData.saturatedSummand,
      componentPotentialOrZero_of_infinite hC]

private lemma mem_component_of_normalizedSummand_sub_ne_zero
    {ω : Environment} {i : OddFaceIndex} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hne : normalizedSummand i v ω - normalizedSummand i u ω ≠ 0) :
    v ∈ complementComponent (normalizedHeight ω) i.1 := by
  by_contra hv
  exact hne (normalizedSummand_sub_eq_zero_of_not_mem huv hu hv)

private lemma mem_componentSeeds_of_normalizedSummand_sub_ne_zero
    {ω : Environment} {i : OddFaceIndex} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite)
    (hne : normalizedSummand i v ω - normalizedSummand i u ω ≠ 0) :
    i ∈ componentSeeds (oddFace_of_even_adjacent huv hu) hC := by
  have hv := mem_component_of_normalizedSummand_sub_ne_zero huv hu hne
  have heq := complementComponent_eq_of_mem hv
  apply (mem_componentSeeds (oddFace_of_even_adjacent huv hu) hC i).mpr
  rw [heq]
  exact seed_mem_complementComponent (normalizedHeight ω) i.1

/-- Representative independence of the actual dual radius, with its finiteness
proof transported along the same component. -/
private lemma dualRadius_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    dualRadius h v hCv = dualRadius h seed hCs := by
  have heq := complementComponent_eq_of_mem hv
  let F : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have hpair : (⟨complementComponent h v, hCv⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h seed, hCs⟩ :=
    PSigma.ext heq (proof_irrel_heq _ _)
  change F ⟨complementComponent h v, hCv⟩ = F ⟨complementComponent h seed, hCs⟩
  exact congrArg F hpair

/-- The cumulative cutoff is a property of the physical component, not of its
odd-face representative. -/
private lemma cutoffActiveAt_congr_of_mem {N : ℕ} {i : OddFaceIndex}
    {seed x : Lattice} (hseed : OddFace seed) {ω : Environment}
    (hmem : i.1 ∈ complementComponent (normalizedHeight ω) seed) :
    CutoffActiveAt N i x ω ↔ CutoffActiveAt N ⟨seed, hseed⟩ x ω := by
  have heq := complementComponent_eq_of_mem hmem
  constructor
  · rintro ⟨hCi, hpi, hri⟩
    have hCs : (complementComponent (normalizedHeight ω) seed).Finite := by
      rw [← heq]
      exact hCi
    have hpot := componentPotential_eq_of_mem hmem hCi hCs
    have hrad := dualRadius_eq_of_mem hmem hCi hCs
    refine ⟨hCs, ?_, ?_⟩
    · change componentPotential (normalizedHeight ω) seed hCs x ≠ 0
      rw [← hpot]
      exact hpi
    · change dualRadius (normalizedHeight ω) seed hCs ≤ (2 : ℝ) ^ N
      rw [← hrad]
      exact hri
  · rintro ⟨hCs, hps, hrs⟩
    have hCi : (complementComponent (normalizedHeight ω) i.1).Finite := by
      rw [heq]
      exact hCs
    have hpot := componentPotential_eq_of_mem hmem hCi hCs
    have hrad := dualRadius_eq_of_mem hmem hCi hCs
    refine ⟨hCi, ?_, ?_⟩
    · rw [hpot]
      exact hps
    · change dualRadius (normalizedHeight ω) i.1 hCi ≤ (2 : ℝ) ^ N
      rw [hrad]
      exact hrs

/-- On an oriented edge with finite odd-endpoint component, the cumulative
gradient has finite support and is therefore absolutely summable. -/
theorem summable_cumulativeNormalizedGradient {N : ℕ} {ω : Environment}
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Summable (fun i : OddFaceIndex => if CutoffActiveAt N i v ω then
      normalizedSummand i v ω - normalizedSummand i u ω else 0) := by
  classical
  apply summable_of_hasFiniteSupport
  apply (componentSeeds (oddFace_of_even_adjacent huv hu) hC).finite_toSet.subset
  intro i hi
  simp only [Function.mem_support] at hi
  by_contra hmem
  apply hi
  by_cases ha : CutoffActiveAt N i v ω
  · rw [if_pos ha]
    by_contra hne
    exact hmem (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hne)
  · simp [ha]

private lemma cumulativeNormalizedGradient_eq_sum_componentSeeds
    {N : ℕ} {ω : Environment} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    cumulativeNormalizedGradient N u v ω =
      ∑ i ∈ componentSeeds (oddFace_of_even_adjacent huv hu) hC,
        if CutoffActiveAt N i v ω then
          normalizedSummand i v ω - normalizedSummand i u ω else 0 := by
  classical
  unfold cumulativeNormalizedGradient
  apply tsum_eq_sum
  intro i hi
  by_cases ha : CutoffActiveAt N i v ω
  · rw [if_pos ha]
    by_contra hne
    exact hi (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hne)
  · simp [ha]

/-- Exact component dichotomy for the cumulative cutoff. No conditional sign
independence is used: this is a finite-support geometric computation. -/
theorem cumulativeNormalizedGradient_eq_dichotomy {N : ℕ} {ω : Environment}
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    cumulativeNormalizedGradient N u v ω =
      if CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        globalNormalizedGradient u v ω else 0 := by
  classical
  let s := componentSeeds (oddFace_of_even_adjacent huv hu) hC
  have hsa : ∀ i ∈ s, CutoffActiveAt N i v ω ↔
      CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω := by
    intro i hi
    exact cutoffActiveAt_congr_of_mem (oddFace_of_even_adjacent huv hu)
      ((mem_componentSeeds (oddFace_of_even_adjacent huv hu) hC i).mp hi)
  rw [cumulativeNormalizedGradient_eq_sum_componentSeeds huv hu hC]
  by_cases ha : CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω
  · rw [if_pos ha, globalNormalizedGradient_eq_componentSeeds huv hu hC]
    simp only [normalizedCompleteCylinder]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos ((hsa i hi).mpr ha)]
  · rw [if_neg ha]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro hia
    exact ha ((hsa i hi).mp hia)

/-- The cumulative field is precisely the radius-masked original height
increment on every finite-component oriented edge. -/
theorem cumulativeNormalizedGradient_eq_masked_height {N : ℕ} {ω : Environment}
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    cumulativeNormalizedGradient N u v ω =
      if CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  rw [cumulativeNormalizedGradient_eq_dichotomy huv hu hC]
  by_cases ha : CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω
  · simp only [if_pos ha]
    exact (height_sub_eq_globalNormalizedGradient huv hu hC).symm
  · simp [ha]

/-- Every odd face of a finite component has nonzero component potential. -/
theorem cutoffActiveAt_at_component_of_radius_le {N : ℕ} {ω : Environment}
    {v : Lattice} (hv : OddFace v)
    (hC : (complementComponent (normalizedHeight ω) v).Finite)
    (hr : dualRadius (normalizedHeight ω) v hC ≤ (2 : ℝ) ^ N) :
    CutoffActiveAt N ⟨v, hv⟩ v ω := by
  have ho := odd_componentPotential_of_mem (normalizedHeight ω) hv hC
    (seed_mem_complementComponent _ _)
  refine ⟨hC, ?_, hr⟩
  intro hzero
  rw [hzero] at ho
  norm_num at ho

/-- Once the dyadic cutoff reaches the actual component radius, the component
at its odd seed is active. -/
theorem eventually_cutoffActiveAt_at_component {ω : Environment}
    {v : Lattice} (hv : OddFace v)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    ∀ᶠ N : ℕ in atTop, CutoffActiveAt N ⟨v, hv⟩ v ω := by
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hpow.eventually
    (eventually_ge_atTop (dualRadius (normalizedHeight ω) v hC))] with N hN
  exact cutoffActiveAt_at_component_of_radius_le hv hC hN

/-- The cumulative one-copy gradient stabilizes exactly to the all-component
gradient; this is not merely convergence in probability. -/
theorem tendsto_cumulativeNormalizedGradient {ω : Environment}
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Tendsto (fun N => cumulativeNormalizedGradient N u v ω) atTop
      (𝓝 (globalNormalizedGradient u v ω)) := by
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_cutoffActiveAt_at_component
    (oddFace_of_even_adjacent huv hu) hC] with N hN
  rw [cumulativeNormalizedGradient_eq_dichotomy huv hu hC, if_pos hN]

/-- The original normalized-height increment is generated by the nested
one-copy cumulative cutoffs. -/
theorem tendsto_cumulativeNormalizedGradient_height {ω : Environment}
    {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Tendsto (fun N => cumulativeNormalizedGradient N u v ω) atTop
      (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ))) := by
  rw [height_sub_eq_globalNormalizedGradient huv hu hC]
  exact tendsto_cumulativeNormalizedGradient huv hu hC

/-- A scalar form of the exact per-seed dyadic decomposition. -/
theorem sum_range_dyadic_ite (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) (i : OddFaceIndex) (x : Lattice) (ω : Environment) (a : ℝ) :
    (∑ n ∈ Finset.range (N + 1),
      if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then a else 0) =
      if CutoffActiveAt N i x ω then a else 0 := by
  classical
  rw [cutoffActiveAt_iff_exists_dyadicBand D hfinite]
  by_cases hex : ∃ n ∈ Finset.range (N + 1),
      (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω
  · obtain ⟨n, hnmem, hn⟩ := hex
    rw [if_pos ⟨n, hnmem, hn⟩]
    calc
      _ = if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt i x ω then a else 0 := by
        apply Finset.sum_eq_single n
        · intro b _hb hbn
          rw [if_neg]
          intro hb
          exact hbn (AEActualBandData.isActiveAt_dyadicBand_unique
            D hfinite i x ω hb hn)
        · intro hn'
          exact (hn' hnmem).elim
      _ = a := if_pos hn
  · rw [if_neg hex]
    apply Finset.sum_eq_zero
    intro n hn
    rw [if_neg]
    intro hactive
    exact hex ⟨n, hn, hactive⟩

/-- The cumulative all-component edge gradient is exactly the finite cascade of
the actual one-copy dyadic-band gradients. -/
theorem cumulativeNormalizedGradient_eq_sum_dyadic (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ) {ω : Environment} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    cumulativeNormalizedGradient N u v ω =
      ∑ n ∈ Finset.range (N + 1),
        globalNormalizedBandGradient (AEActualBandData.dyadicBand D hfinite n) u v ω := by
  classical
  rw [cumulativeNormalizedGradient_eq_dichotomy huv hu hC]
  calc
    (if CutoffActiveAt N ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        globalNormalizedGradient u v ω else 0) =
      ∑ n ∈ Finset.range (N + 1),
        if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt
          ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
            globalNormalizedGradient u v ω else 0 :=
      (sum_range_dyadic_ite D hfinite N ⟨v, oddFace_of_even_adjacent huv hu⟩
        v ω (globalNormalizedGradient u v ω)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [globalNormalizedBandGradient_eq_dichotomy
        (AEActualBandData.dyadicBand D hfinite n)
        (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
        huv hu hC]

/-- On one common probability-one event, every oriented even-to-odd edge has
its original normalized-height increment generated by the cumulative cutoffs. -/
theorem ae_tendsto_cumulativeNormalizedGradient_height (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ {u v : Lattice} (_huv : Adjacent u v) (_hu : EvenFace u),
      Tendsto (fun N => cumulativeNormalizedGradient N u v ω) atTop
        (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ))) := by
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  intro u v huv hu
  exact tendsto_cumulativeNormalizedGradient_height huv hu
    (hω ⟨v, oddFace_of_even_adjacent huv hu⟩)

/-- Orientation-free cumulative edge field.  An odd-to-even edge is evaluated
by reversing the oriented even-to-odd cumulative gradient and negating it. -/
noncomputable def cumulativeFaceGradient (N : ℕ) (u v : Lattice)
    (ω : Environment) : ℝ :=
  if EvenFace u then cumulativeNormalizedGradient N u v ω
    else -cumulativeNormalizedGradient N v u ω

/-- Generation on an edge of either orientation, assuming finiteness of every
odd-face component in the displayed environment. -/
theorem tendsto_cumulativeFaceGradient_of_adjacent {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (huv : Adjacent u v) :
    Tendsto (fun N => cumulativeFaceGradient N u v ω) atTop
      (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ))) := by
  rcases evenFace_or_oddFace u with hu | hu
  · simp only [cumulativeFaceGradient, if_pos hu]
    exact tendsto_cumulativeNormalizedGradient_height huv hu
      (hfinite ⟨v, oddFace_of_even_adjacent huv hu⟩)
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have ht := (tendsto_cumulativeNormalizedGradient_height (adjacent_symm huv) hv
      (hfinite ⟨u, hu⟩)).neg
    have heq : -(((normalizedHeight ω u - normalizedHeight ω v : ℤ) : ℝ)) =
        (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ)) := by
      push_cast
      ring
    simpa only [cumulativeFaceGradient, if_neg (not_evenFace_of_oddFace hu), heq] using ht

/-- Cumulative one-copy generation along a finite nearest-neighbour path. -/
noncomputable def cumulativeNormalizedPathSum (N : ℕ) (ω : Environment) :
    {u v : Lattice} → ComponentFacePath u v → ℝ
  | _, _, .refl _ => 0
  | _, _, .tail (v := v) (w := w) p _h =>
      cumulativeNormalizedPathSum N ω p + cumulativeFaceGradient N v w ω

@[simp] theorem cumulativeNormalizedPathSum_refl (N : ℕ) (ω : Environment)
    (u : Lattice) :
    cumulativeNormalizedPathSum N ω (ComponentFacePath.refl u) = 0 := by
  simp [cumulativeNormalizedPathSum]

/-- The finite-path cumulative field converges to the existing all-component
one-copy path sum. -/
theorem tendsto_cumulativeNormalizedPathSum {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (p : ComponentFacePath u v) :
    Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
      (𝓝 (globalNormalizedPathSum ω p)) := by
  induction p with
  | refl => simp
  | tail p hbc ih =>
      simp only [cumulativeNormalizedPathSum, globalNormalizedPathSum]
      have he := tendsto_cumulativeFaceGradient_of_adjacent hfinite hbc
      rw [height_sub_eq_globalNormalizedGradient_of_adjacent hfinite hbc] at he
      exact ih.add he

/-- Original-height reconstruction along every finite nearest-neighbour path,
generated by the nested cumulative fields rather than asserted as a limit
object separate from them. -/
theorem tendsto_cumulativeNormalizedPathSum_height {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (p : ComponentFacePath u v) :
    Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
      (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ))) := by
  rw [height_sub_eq_globalNormalizedPathSum hfinite p]
  exact tendsto_cumulativeNormalizedPathSum hfinite p

/-- One common probability-one event supports cumulative generation along every
finite path on the full-plane lattice. -/
theorem ae_tendsto_cumulativeNormalizedPathSum_height (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ {u v : Lattice} (p : ComponentFacePath u v),
      Tendsto (fun N => cumulativeNormalizedPathSum N ω p) atTop
        (𝓝 (((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ))) := by
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  intro u v p
  exact tendsto_cumulativeNormalizedPathSum_height hω p

end
end SquareIce.Analysis.CumulativeNormalizedGeneration
