import SquareIce.Components.Bands.ComponentNormalizedSaturatedBand

/-!
# Global one-copy component gradients

The inverse-cardinality normalization removes the multiplicity of seed
saturation. On an oriented even-to-odd face edge only the complementary
component containing the odd endpoint can have nonzero gradient. Its odd-face
markers form a finite set, so summing over *all* marked components is a genuine
finite-support absolutely convergent sum, not a global-finite-support
assumption on the height field.

We prove the resulting all-component masked-gradient identity, its oriented
form, exact reconstruction along every finite nearest-neighbour face path, and
covariance under even translation. On a model with almost-sure finite marked
components, the reconstruction holds on one full-measure event for every edge
and every path.

This is a deterministic global gradient/height reconstruction package. It
neither asserts absolute summability of the ungradiented value family at one
face nor supplies changing-cell moments, corrector statistics, tightness, or a
QIP.
-/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace ComponentBandBridge
namespace ComponentNormalized

open Components ComponentTranslation InfiniteVolume
open InfiniteVolume.PhaseAugmented

noncomputable section

/-- The all-component one-copy gradient between two faces. For an oriented
even-to-odd edge its nonzero terms have finite support; at unrelated points we
still use the same formal sum without asserting value-level summability. -/
noncomputable def globalNormalizedGradient (u v : Lattice)
    (ω : Environment) : ℝ :=
  ∑' i : OddFaceIndex, (normalizedSummand i v ω - normalizedSummand i u ω)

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

/-- Every nonzero summand in an oriented edge difference is marked by a
face of the component containing the odd endpoint. -/
lemma mem_componentSeeds_of_normalizedSummand_sub_ne_zero
    {ω : Environment} {i : OddFaceIndex} {u v : Lattice}
    (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite)
    (hne : normalizedSummand i v ω - normalizedSummand i u ω ≠ 0) :
    i ∈ SaturatedActualPhase.componentSeeds
      (oddFace_of_even_adjacent huv hu) hC := by
  have hv := mem_component_of_normalizedSummand_sub_ne_zero huv hu hne
  have heq := SaturatedActualPhase.complementComponent_eq_of_mem hv
  apply (SaturatedActualPhase.mem_componentSeeds
    (oddFace_of_even_adjacent huv hu) hC i).mpr
  rw [heq]
  exact seed_mem_complementComponent (normalizedHeight ω) i.1

/-- The global edge sum is precisely the complete sum on the odd endpoint's
finite marked component. -/
theorem globalNormalizedGradient_eq_componentSeeds
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    globalNormalizedGradient u v ω =
      normalizedCompleteCylinder
        (SaturatedActualPhase.componentSeeds (oddFace_of_even_adjacent huv hu) hC) v ω -
      normalizedCompleteCylinder
        (SaturatedActualPhase.componentSeeds (oddFace_of_even_adjacent huv hu) hC) u ω := by
  classical
  unfold globalNormalizedGradient
  rw [tsum_eq_sum (s := SaturatedActualPhase.componentSeeds
    (oddFace_of_even_adjacent huv hu) hC) (fun i hi => ?_)]
  · simp only [normalizedCompleteCylinder, Finset.sum_sub_distrib]
  · by_contra hne
    exact hi (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hne)

/-- Every global even-to-odd edge gradient family has finite support, hence is
absolutely summable. No finite-support assertion is made for the values at a
single face. -/
theorem summable_normalizedSummand_sub
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Summable (fun i : OddFaceIndex =>
      normalizedSummand i v ω - normalizedSummand i u ω) := by
  classical
  apply summable_of_hasFiniteSupport
  apply (SaturatedActualPhase.componentSeeds
    (oddFace_of_even_adjacent huv hu) hC).finite_toSet.subset
  intro i hi
  exact mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hi

/-- Absolute convergence of the full marked-component gradient family. -/
theorem summable_norm_normalizedSummand_sub
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Summable (fun i : OddFaceIndex =>
      ‖normalizedSummand i v ω - normalizedSummand i u ω‖) :=
  (summable_normalizedSummand_sub huv hu hC).norm

/-- The exact all-component masked-gradient identity. -/
theorem height_sub_eq_globalNormalizedGradient
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      globalNormalizedGradient u v ω := by
  rw [globalNormalizedGradient_eq_componentSeeds huv hu hC,
    ← height_sub_eq_normalizedCompleteCylinder_sub
      (oddFace_of_even_adjacent huv hu) hC huv hu
      (seed_mem_complementComponent (normalizedHeight ω) v)]

/-- A saturated band is evaluated on an edge by including precisely the
markers active at its odd endpoint. -/
noncomputable def globalNormalizedBandGradient {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (u v : Lattice) (ω : Environment) : ℝ :=
  ∑' i : OddFaceIndex, if B.IsActiveAt i v ω then
    normalizedSummand i v ω - normalizedSummand i u ω else 0

/-- Two seeds in the same finite component have the same radius. -/
lemma dualRadius_eq_of_mem {h : Lattice → ℤ} {seed v : Lattice}
    (hv : v ∈ complementComponent h seed)
    (hCv : (complementComponent h v).Finite)
    (hCs : (complementComponent h seed).Finite) :
    dualRadius h v hCv = dualRadius h seed hCs := by
  have heq := SaturatedActualPhase.complementComponent_eq_of_mem hv
  let F : (Σ' C : Set Lattice, C.Finite) → ℝ := fun P =>
    1 + Metric.diam (integerToPlane '' {z | ¬ZeroConnected
      (componentForm 1 (evenSpin h) P.1) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) P.2).anchor})
  have hpair : (⟨complementComponent h v, hCv⟩ : Σ' C : Set Lattice, C.Finite) =
      ⟨complementComponent h seed, hCs⟩ :=
    PSigma.ext heq (proof_irrel_heq _ _)
  change F ⟨complementComponent h v, hCv⟩ =
    F ⟨complementComponent h seed, hCs⟩
  exact congrArg F hpair

private lemma isActiveAt_congr_of_mem {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    {i : OddFaceIndex} {seed x : Lattice} (hseed : OddFace seed) {ω : Environment}
    (hmem : i.1 ∈ complementComponent (normalizedHeight ω) seed) :
    B.IsActiveAt i x ω ↔ B.IsActiveAt ⟨seed, hseed⟩ x ω := by
  change ∀ j, B.seed j = j.1 at hs
  have heq := SaturatedActualPhase.complementComponent_eq_of_mem hmem
  constructor
  · rintro ⟨hCi, hpi, hli, hui⟩
    simp only [hs i] at hCi hpi hli hui
    have hCs : (complementComponent (normalizedHeight ω) seed).Finite := by
      rw [← heq]
      exact hCi
    have hpot := SaturatedActualPhase.componentPotential_eq_of_mem hmem hCi hCs
    have hrad := dualRadius_eq_of_mem hmem hCi hCs
    change FiniteComponentAt seed ω at hCs
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hs] using hCs
    · simpa only [hs] using (show componentPotential (normalizedHeight ω) seed hCs x ≠ 0 by
        rw [← hpot]
        exact hpi)
    · simpa only [hs, hrad] using hli
    · simpa only [hs, hrad] using hui
  · rintro ⟨hCs, hps, hls, hus⟩
    simp only [hs ⟨seed, hseed⟩] at hCs hps hls hus
    have hCi : (complementComponent (normalizedHeight ω) i.1).Finite := by
      rw [heq]
      exact hCs
    have hpot := SaturatedActualPhase.componentPotential_eq_of_mem hmem hCi hCs
    have hrad := dualRadius_eq_of_mem hmem hCi hCs
    change FiniteComponentAt i.1 ω at hCi
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [hs] using hCi
    · simpa only [hs] using (show componentPotential (normalizedHeight ω) i.1 hCi x ≠ 0 by
        rw [hpot]
        exact hps)
    · have hi := hls
      rw [← hrad] at hi
      simpa only [hs] using hi
    · have hi := hus
      rw [← hrad] at hi
      simpa only [hs] using hi

private lemma globalNormalizedBandGradient_eq_sum_componentSeeds
    {D : StationaryModel} (B : AEActualBandData D OddFaceIndex)
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    globalNormalizedBandGradient B u v ω =
      ∑ i ∈ SaturatedActualPhase.componentSeeds (oddFace_of_even_adjacent huv hu) hC,
        if B.IsActiveAt i v ω then
          normalizedSummand i v ω - normalizedSummand i u ω else 0 := by
  classical
  unfold globalNormalizedBandGradient
  apply tsum_eq_sum
  intro i hi
  by_cases ha : B.IsActiveAt i v ω
  · rw [if_pos ha]
    by_contra hne
    exact hi (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hne)
  · simp [ha]

/-- A saturated band has a finite-support all-component edge gradient. -/
theorem summable_globalNormalizedBandGradient {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex)
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    Summable (fun i : OddFaceIndex => if B.IsActiveAt i v ω then
      normalizedSummand i v ω - normalizedSummand i u ω else 0) := by
  classical
  apply summable_of_hasFiniteSupport
  apply (SaturatedActualPhase.componentSeeds
    (oddFace_of_even_adjacent huv hu) hC).finite_toSet.subset
  intro i hi
  simp only [Function.mem_support] at hi
  by_contra hmem
  apply hi
  by_cases ha : B.IsActiveAt i v ω
  · rw [if_pos ha]
    by_contra hne
    exact hmem (mem_componentSeeds_of_normalizedSummand_sub_ne_zero huv hu hC hne)
  · simp [ha]

/-- Exact dichotomy for one saturated band: its whole edge sum is either the
complete global gradient or zero, depending on the unique odd-endpoint
component's activity. Representative independence is proved, not assumed. -/
theorem globalNormalizedBandGradient_eq_dichotomy {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    globalNormalizedBandGradient B u v ω =
      if B.IsActiveAt ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        globalNormalizedGradient u v ω else 0 := by
  classical
  let s := SaturatedActualPhase.componentSeeds (oddFace_of_even_adjacent huv hu) hC
  have hsa : ∀ i ∈ s, B.IsActiveAt i v ω ↔
      B.IsActiveAt ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω := by
    intro i hi
    exact isActiveAt_congr_of_mem B hs (oddFace_of_even_adjacent huv hu)
      ((SaturatedActualPhase.mem_componentSeeds
        (oddFace_of_even_adjacent huv hu) hC i).mp hi)
  rw [globalNormalizedBandGradient_eq_sum_componentSeeds B huv hu hC]
  by_cases ha : B.IsActiveAt ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω
  · rw [if_pos ha]
    rw [globalNormalizedGradient_eq_componentSeeds huv hu hC]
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

/-- The all-component masked-gradient identity for the actual changing band:
activity at the odd endpoint selects exactly the original physical increment.
There is no selected finite-cylinder truncation in the global sum. -/
theorem globalNormalizedBandGradient_eq_masked_height {D : StationaryModel}
    (B : AEActualBandData D OddFaceIndex) (hs : B.IsSeedSaturated)
    {ω : Environment} {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u)
    (hC : (complementComponent (normalizedHeight ω) v).Finite) :
    globalNormalizedBandGradient B u v ω =
      if B.IsActiveAt ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
        ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  rw [globalNormalizedBandGradient_eq_dichotomy B hs huv hu hC]
  by_cases ha : B.IsActiveAt ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω
  · simp only [if_pos ha]
    exact (height_sub_eq_globalNormalizedGradient huv hu hC).symm
  · simp [ha]

/-- Simultaneous all-component masking on the actual changing dyadic family.
The input is only the existing per-odd-seed almost-sure finiteness field. -/
theorem ae_globalNormalizedDyadicBandGradient_eq_masked_height (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ (n : ℕ) {u v : Lattice} (huv : Adjacent u v) (hu : EvenFace u),
      globalNormalizedBandGradient (AEActualBandData.dyadicBand D hfinite n) u v ω =
        if (AEActualBandData.dyadicBand D hfinite n).IsActiveAt
          ⟨v, oddFace_of_even_adjacent huv hu⟩ v ω then
          ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) else 0 := by
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  intro n u v huv hu
  exact globalNormalizedBandGradient_eq_masked_height
    (AEActualBandData.dyadicBand D hfinite n)
    (AEActualBandData.saturated_isSeedSaturated D (dyadicScale n) hfinite)
    huv hu (hω ⟨v, oddFace_of_even_adjacent huv hu⟩)

/-- Reversing an oriented edge negates its global component gradient. -/
theorem globalNormalizedGradient_swap (u v : Lattice) (ω : Environment) :
    globalNormalizedGradient v u ω = -globalNormalizedGradient u v ω := by
  unfold globalNormalizedGradient
  rw [← tsum_neg]
  apply tsum_congr
  intro i
  ring

/-- Orientation-free gradient reconstruction on an environment where every
odd-face component is finite. -/
theorem height_sub_eq_globalNormalizedGradient_of_adjacent
    {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (huv : Adjacent u v) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      globalNormalizedGradient u v ω := by
  rcases evenFace_or_oddFace u with hu | hu
  · exact height_sub_eq_globalNormalizedGradient huv hu (hfinite ⟨v,
      oddFace_of_even_adjacent huv hu⟩)
  · have hv : EvenFace v := evenFace_of_odd_adjacent (adjacent_symm huv) hu
    have h := height_sub_eq_globalNormalizedGradient (adjacent_symm huv) hv
      (hfinite ⟨u, hu⟩)
    rw [globalNormalizedGradient_swap]
    push_cast at h ⊢
    linarith

/-- A computable finite nearest-neighbour face path. Unlike the propositional
`Relation.ReflTransGen`, this indexed type supports the actual real-valued
path sum. -/
inductive ComponentFacePath : Lattice → Lattice → Type
  | refl (u : Lattice) : ComponentFacePath u u
  | tail {u v w : Lattice} (p : ComponentFacePath u v) (h : Adjacent v w) :
      ComponentFacePath u w

/-- A finite path's sum of all-component gradients. -/
noncomputable def globalNormalizedPathSum (ω : Environment) :
    {u v : Lattice} → ComponentFacePath u v → ℝ
  | _, _, .refl _ => 0
  | _, _, .tail (v := v) (w := w) p _h =>
      globalNormalizedPathSum ω p + globalNormalizedGradient v w ω

@[simp] theorem globalNormalizedPathSum_refl (ω : Environment) (u : Lattice) :
    globalNormalizedPathSum ω (ComponentFacePath.refl u) = 0 := by
  simp [globalNormalizedPathSum]

/-- Exact global height reconstruction along every finite nearest-neighbour
face path, retaining every component on each edge. -/
theorem height_sub_eq_globalNormalizedPathSum
    {ω : Environment}
    (hfinite : ∀ i : OddFaceIndex, FiniteComponentAt i.1 ω)
    {u v : Lattice} (p : ComponentFacePath u v) :
    ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
      globalNormalizedPathSum ω p := by
  induction p with
  | refl => simp
  | tail p hbc ih =>
      simp only [globalNormalizedPathSum]
      rw [← ih, ← height_sub_eq_globalNormalizedGradient_of_adjacent hfinite hbc]
      push_cast
      ring

/-- On one full-measure event, every finite face path has exact all-component
height reconstruction. -/
theorem ae_height_sub_eq_globalNormalizedPathSum (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex,
      ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω) :
    ∀ᵐ ω ∂D.π, ∀ {u v : Lattice} (p : ComponentFacePath u v),
      ((normalizedHeight ω v - normalizedHeight ω u : ℤ) : ℝ) =
        globalNormalizedPathSum ω p := by
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  intro u v p
  exact height_sub_eq_globalNormalizedPathSum hω p

/-- The all-component gradient is covariant under every even translation; the
sum is reindexed by the actual permutation of all odd-face markers. -/
theorem globalNormalizedGradient_translate_even (ω : Environment)
    {z : Lattice} (hz : EvenFace z) (u v : Lattice) :
    globalNormalizedGradient u v (translate z ω) =
      globalNormalizedGradient (u + z) (v + z) ω := by
  let e := AEActualBandData.oddFaceTranslate z hz
  unfold globalNormalizedGradient
  rw [← e.tsum_eq]
  apply tsum_congr
  intro i
  have he : (⟨(e i).1 + z, (oddFace_add_iff hz).2 (e i).2⟩ : OddFaceIndex) = i := by
    apply Subtype.ext
    change i.1 - z + z = i.1
    exact sub_add_cancel i.1 z
  apply congrArg₂ (· - ·)
  · have hv := AEActualBandData.normalizedSummand_translate ω (e i) hz v
    rw [he] at hv
    exact hv
  · have hu := AEActualBandData.normalizedSummand_translate ω (e i) hz u
    rw [he] at hu
    exact hu

end
end ComponentNormalized
end ComponentBandBridge
end SquareIce
