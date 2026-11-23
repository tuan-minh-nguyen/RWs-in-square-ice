import SquareIce.TorusLimit.FiberRadius

/-!
# Open full-plane component radius tails and arm-compact band storage

The finite-component part of a component-radius tail was already known to be
open. This file proves the stronger statement for the top-valued radius:
at an infinite component, a finite agreement path to a sufficiently remote
odd face is again a finite-height certificate of the tail. Consequently
weak convergence propagates uniform upper tail bounds without first assuming
that the limiting components are almost surely finite.

The vanishing-scale form supplies only an explicit arm-compactness input.
It does not prove a DKKLM arm estimate or a polynomial rate, and it does not
assert existence of a full-plane Gibbs limit.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume Filter Set TopologicalSpace Topology

noncomputable section

/-- A finite agreement path uses only finitely many height coordinates. -/
lemma exists_finset_preserve_eqvGen_oddOpenStep
    {h : Lattice → ℤ} {x y : Lattice}
    (hxy : Relation.EqvGen (OddOpenStep h) x y) :
    ∃ s : Finset Lattice, ∀ k : Lattice → ℤ,
      (∀ z ∈ s, h z = k z) → Relation.EqvGen (OddOpenStep k) x y := by
  induction hxy with
  | refl x =>
      exact ⟨∅, fun _ _ => Relation.EqvGen.refl _⟩
  | rel x y hxy =>
      obtain ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩ := hxy
      refine ⟨{u, z}, fun k hk => Relation.EqvGen.rel _ _ ?_⟩
      refine ⟨hd, hodd, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
      unfold evenSpin at hs ⊢
      rw [← hk u (by simp), ← hk z (by simp)]
      exact hs
  | symm x y _hxy ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨s, fun k hk => (hs k hk).symm⟩
  | trans x y z _hxy _hyz ihxy ihyz =>
      obtain ⟨s, hs⟩ := ihxy
      obtain ⟨t, ht⟩ := ihyz
      refine ⟨s ∪ t, fun k hk => Relation.EqvGen.trans _ _ _
        (hs k fun a ha => hk a (Finset.mem_union_left t ha))
        (ht k fun a ha => hk a (Finset.mem_union_right s ha))⟩

/-- Membership of a selected face in an actual agreement component is an
open finite-height-cylinder event, with no finiteness assumption. -/
lemma heightLocallyPersistent_mem_complementComponent (seed z : Lattice) :
    HeightLocallyPersistent
      (fun ω => z ∈ complementComponent (normalizedHeight ω) seed) := by
  intro ω hω
  obtain ⟨s, hs⟩ := exists_finset_preserve_eqvGen_oddOpenStep hω
  refine ⟨s, fun η hη => hs (normalizedHeight η) ?_⟩
  intro x hx
  exact (hη x hx).symm

/-- Outside a centred coordinate box, the plane `ℓ∞` distance exceeds its
radius. -/
lemma lt_lInfinityDist_of_not_mem_centeredFaceBox
    {seed z : Lattice} {N : ℕ} (hz : z ∉ centeredFaceBox seed N) :
    (N : ℝ) < lInfinityDist z seed := by
  have hi : (N : ℤ) < |z.1 - seed.1| ∨ (N : ℤ) < |z.2 - seed.2| := by
    rw [mem_centeredFaceBox] at hz
    have hb : ¬ (|z.1 - seed.1| ≤ (N : ℤ) ∧ |z.2 - seed.2| ≤ (N : ℤ)) := by
      intro hb
      apply hz
      simp only [abs_le] at hb
      exact hb
    by_cases h1 : |z.1 - seed.1| ≤ (N : ℤ)
    · exact Or.inr (lt_of_not_ge fun h2 => hb ⟨h1, h2⟩)
    · exact Or.inl (lt_of_not_ge h1)
  unfold lInfinityDist
  rcases hi with hi | hi
  · have hiR : (N : ℝ) < ((|z.1 - seed.1| : ℤ) : ℝ) := by exact_mod_cast hi
    simp only [Int.cast_abs] at hiR ⊢
    exact hiR.trans_le (le_max_left _ _)
  · have hiR : (N : ℝ) < ((|z.2 - seed.2| : ℤ) : ℝ) := by exact_mod_cast hi
    simp only [Int.cast_abs] at hiR ⊢
    exact hiR.trans_le (le_max_right _ _)

/-- The complete top-valued component-radius tail is open at both finite and
infinite components. The odd-seed hypothesis puts every component face in
the dual fill, which converts a remote face into a radius lower bound. -/
theorem heightLocallyPersistent_componentRadiusTop_gt
    (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    HeightLocallyPersistent (fun ω => ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed) := by
  intro ω hω
  by_cases hC : FiniteComponentAt seed ω
  · have hr : 0 < dualRadius (normalizedHeight ω) seed hC :=
      lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
    have hL : L < dualRadius (normalizedHeight ω) seed hC := by
      rw [componentRadiusTop_of_finite hC, ENNReal.ofReal_lt_ofReal_iff hr] at hω
      exact hω
    obtain ⟨s, hs⟩ := heightLocallyPersistent_finiteRadiusGtAt seed L ω ⟨hC, hL⟩
    refine ⟨s, fun η hη => ?_⟩
    obtain ⟨hF, hFη⟩ := hs η hη
    have hrη : 0 < dualRadius (normalizedHeight η) seed hF :=
      lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
    rw [componentRadiusTop_of_finite hF, ENNReal.ofReal_lt_ofReal_iff hrη]
    exact hFη
  · obtain ⟨N, hN⟩ := exists_nat_gt (L + 1)
    obtain ⟨z, hzC, hzbox⟩ :=
      Set.Infinite.exists_notMem_finset hC (centeredFaceBox seed N)
    have hzdist : L + 1 < lInfinityDist z seed :=
      hN.trans (lt_lInfinityDist_of_not_mem_centeredFaceBox hzbox)
    obtain ⟨s, hs⟩ := heightLocallyPersistent_mem_complementComponent seed z ω hzC
    refine ⟨s, fun η hη => ?_⟩
    have hzη : z ∈ complementComponent (normalizedHeight η) seed := hs η hη
    by_cases hF : FiniteComponentAt seed η
    · have hsfill : seed ∈ dualFill (normalizedHeight η) seed hF :=
        complementComponent_subset_dualFill hseed hF
          (seed_mem_complementComponent _ _)
      have hzfill : z ∈ dualFill (normalizedHeight η) seed hF :=
        complementComponent_subset_dualFill hseed hF hzη
      have hd := dist_le_dualRadius_sub_one hF hsfill hzfill
      rw [dist_integerToPlane] at hd
      have hr : 0 < dualRadius (normalizedHeight η) seed hF :=
        lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
      change ENNReal.ofReal L < componentRadiusTop (normalizedHeight η) seed
      rw [componentRadiusTop_of_finite hF, ENNReal.ofReal_lt_ofReal_iff hr]
      linarith
    · change ENNReal.ofReal L < componentRadiusTop (normalizedHeight η) seed
      rw [componentRadiusTop_of_infinite hF]
      exact ENNReal.ofReal_lt_top

/-- Open-set form of the complete top-valued radius tail. -/
theorem isOpen_componentRadiusTop_gt
    (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    IsOpen {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} :=
  isOpen_of_heightLocallyPersistent
    (heightLocallyPersistent_componentRadiusTop_gt seed hseed L)

/-- Portmanteau propagation for the complete radius tail. Unlike the old
finite-radius transfer, no almost-sure finiteness of the limit is assumed. -/
theorem measure_componentRadiusTop_gt_le_liminf
    {ι : Type*} {l : Filter ι}
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    (μ : Measure Environment) {ω | ENNReal.ofReal L <
        componentRadiusTop (normalizedHeight ω) seed} ≤
      l.liminf (fun i => (μs i : Measure Environment)
        {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed}) :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_componentRadiusTop_gt seed hseed L)

/-- Uniform complete-radius tail bounds pass directly to every weak cluster.
The events include infinite components; no finiteness premise is needed. -/
theorem measure_componentRadiusTop_gt_le_of_tendsto_of_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (L : ℝ) (q : ℝ≥0∞)
    (hbound : ∀ i, (μs i : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q) :
    (μ : Measure Environment) {ω | ENNReal.ofReal L <
      componentRadiusTop (normalizedHeight ω) seed} ≤ q := by
  apply (measure_componentRadiusTop_gt_le_liminf hlim seed hseed L).trans
  exact Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hbound)

/-- **Vanishing-scale arm compactness implies full-plane component
finiteness.** The quantitative input is deliberately rate-free. It remains
an external DKKLM/arm-tail obligation; this theorem supplies the weak-limit
and deterministic geometry steps only. -/
theorem ae_finiteComponent_of_tendsto_of_vanishing_tail_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (hseed : OddFace seed)
    (q : ℝ → ℝ≥0∞) (hq : Tendsto q atTop (𝓝 0))
    (hbound : ∀ᶠ L : ℝ in atTop, ∀ i, (μs i : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q L) :
    ∀ᵐ ω ∂(μ : Measure Environment), FiniteComponentAt seed ω := by
  rw [ae_iff]
  have htail : ∀ᶠ L : ℝ in atTop,
      (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤ q L := by
    filter_upwards [hbound] with L hL
    calc
      (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤
          (μ : Measure Environment) {ω | ENNReal.ofReal L <
            componentRadiusTop (normalizedHeight ω) seed} := by
        apply measure_mono
        intro ω hω
        change ¬ FiniteComponentAt seed ω at hω
        change ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed
        rw [componentRadiusTop_of_infinite hω]
        exact ENNReal.ofReal_lt_top
      _ ≤ q L := measure_componentRadiusTop_gt_le_of_tendsto_of_bound
        hlim seed hseed L (q L) hL
  have hzero : (μ : Measure Environment) {ω | ¬ FiniteComponentAt seed ω} ≤ 0 :=
    ge_of_tendsto hq htail
  exact le_antisymm hzero bot_le

namespace AEActualBandData

/-- Store marked actual components from vanishing-scale compactness of a weak
cluster. For each mark, `q i` and the eventual uniform bound are the precise
remaining arm-tail input; no polynomial DKKLM hypothesis is hidden here. -/
noncomputable def ofArmCompactLimit (D : StationaryModel)
    {ι : Type*} {κ : Type*} {l : Filter κ} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : κ → ProbabilityMeasure Environment}
    (hμ : (μ : Measure Environment) = D.π) (hlim : Tendsto μs l (𝓝 μ))
    (seed : ι → Lattice) (oddSeed : ∀ i, OddFace (seed i))
    (seed_injective : Function.Injective seed) (scale : ℝ)
    (q : ι → ℝ → ℝ≥0∞) (hq : ∀ i, Tendsto (q i) atTop (𝓝 0))
    (hbound : ∀ i, ∀ᶠ L : ℝ in atTop, ∀ a, (μs a : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) (seed i)} ≤ q i L) :
    AEActualBandData D ι where
  seed := seed
  oddSeed := oddSeed
  seed_injective := seed_injective
  scale := scale
  finiteComponent_ae i := by
    rw [← hμ]
    exact ae_finiteComponent_of_tendsto_of_vanishing_tail_bound
      hlim (seed i) (oddSeed i) (q i) (hq i) (hbound i)

end AEActualBandData
end
end SquareIce.ComponentBandBridge
