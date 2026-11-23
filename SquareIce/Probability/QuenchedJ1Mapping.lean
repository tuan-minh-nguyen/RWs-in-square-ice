import SquareIce.Probability.QuenchedJ1Evaluation

/-!
# Post-composition of bounded-horizon `J₁` paths

A uniformly continuous map on the state space preserves the genuine bounded-
horizon `J₁` topology under pointwise post-composition.  The proof uses the
same time change for the source and target paths.  It does not use a product or
pointwise topology, and it does not identify evaluation measurability with
continuity.

As a consequence, weak convergence of path-valued random variables is
preserved by such post-composition.  This is only a continuous-mapping step:
it neither constructs a convergent square-ice path law nor supplies tightness.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Pointwise post-composition of a càdlàg interval path by a continuous map.
The same left limits are mapped by `f`; no compactness of the path image is
needed. -/
def CadlagInterval.map {T : ℝ≥0} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : E → F) (hf : Continuous f)
    (x : CadlagInterval T E) : CadlagInterval T F where
  val := fun t => f (x t)
  property := by
    constructor
    · intro t
      exact hf.continuousAt.comp_continuousWithinAt (x.property.1 t)
    · intro t
      obtain ⟨l, hl⟩ := x.property.2 t
      exact ⟨f l, hf.continuousAt.tendsto.comp hl⟩

@[simp] lemma CadlagInterval.map_apply {T : ℝ≥0} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : E → F) (hf : Continuous f)
    (x : CadlagInterval T E) (t : Horizon T) :
    CadlagInterval.map f hf x t = f (x t) := rfl

/-- **Uniform-continuous mapping for the bounded `J₁` uniformity.**  Uniform
continuity of `f` controls every point of the path distortion simultaneously,
while the original time distortion is left unchanged. -/
theorem uniformContinuous_map {T : ℝ≥0} {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : E → F) (hf : UniformContinuous f) :
    UniformContinuous (CadlagInterval.map f hf.continuous :
      CadlagInterval T E → CadlagInterval T F) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  obtain ⟨δ, hδ, huniform⟩ := EMetric.uniformContinuous_iff.mp hf η hη
  let r := min δ (min η 1)
  have hr : 0 < r := lt_min hδ (lt_min hη zero_lt_one)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrη : r ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr, ?_⟩
  intro x y hxy
  change j1EDist x y < r at hxy
  obtain ⟨e, he⟩ : ∃ e : TimeChange T, distortion x y e < r :=
    iInf_lt_iff.mp hxy
  have htime : timeDistortion e < ε := by
    calc
      timeDistortion e ≤ distortion x y e := le_max_left _ _
      _ < r := he
      _ ≤ η := hrη
      _ < ε := hηε
  have hpath : pathDistortion
      (CadlagInterval.map f hf.continuous x)
      (CadlagInterval.map f hf.continuous y) e ≤ η := by
    refine iSup_le fun t => ?_
    have hpoint : boundedEDist (x t) (y (e t)) < r := by
      calc
        boundedEDist (x t) (y (e t)) ≤ pathDistortion x y e :=
          le_iSup (fun s => boundedEDist (x s) (y (e s))) t
        _ ≤ distortion x y e := le_max_right _ _
        _ < r := he
    have hed : edist (x t) (y (e t)) < δ :=
      (edist_lt_of_boundedEDist_lt hr1 hpoint).trans_le hrδ
    exact (min_le_right _ _).trans (huniform hed).le
  change j1EDist (CadlagInterval.map f hf.continuous x)
    (CadlagInterval.map f hf.continuous y) < ε
  calc
    j1EDist (CadlagInterval.map f hf.continuous x)
        (CadlagInterval.map f hf.continuous y) ≤
        distortion (CadlagInterval.map f hf.continuous x)
          (CadlagInterval.map f hf.continuous y) e := iInf_le _ _
    _ < ε := max_lt htime (hpath.trans_lt hηε)

/-- **Uniform-continuous mapping for `J₁` convergence**, along an arbitrary
filter. -/
theorem tendsto_map_of_tendsto {ι : Type*} {T : ℝ≥0}
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (f : E → F) (hf : UniformContinuous f) (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => CadlagInterval.map f hf.continuous (u i)) l
      (𝓝 (CadlagInterval.map f hf.continuous x)) :=
  (uniformContinuous_map f hf).continuous.continuousAt.tendsto.comp hu

/-- Post-composition by a uniformly continuous state map is continuous for the
actual bounded-horizon `J₁` topology. -/
theorem continuous_map {T : ℝ≥0} {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : E → F) (hf : UniformContinuous f) :
    Continuous (CadlagInterval.map f hf.continuous :
      CadlagInterval T E → CadlagInterval T F) :=
  (uniformContinuous_map f hf).continuous

/-- Borel measurability of the post-composition map on path space. -/
theorem measurable_map {T : ℝ≥0} {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    (f : E → F) (hf : UniformContinuous f) :
    Measurable (CadlagInterval.map f hf.continuous :
      CadlagInterval T E → CadlagInterval T F) :=
  (continuous_map f hf).measurable

/-- **Path-space continuous mapping in distribution.**  No measurability
hypothesis on the composed paths is needed separately: it is inherited from
the source convergence statement and continuity of `CadlagInterval.map`. -/
theorem tendstoInDistribution_map {ι E F Ω' : Type*} {Ω : ι → Type*}
    {T : ℝ≥0} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {m : ∀ i, MeasurableSpace (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {m' : MeasurableSpace Ω'}
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → CadlagInterval T E}
    {Z : Ω' → CadlagInterval T E} {l : Filter ι}
    (f : E → F) (hf : UniformContinuous f)
    (h : TendstoInDistribution X l Z μ μ') :
    TendstoInDistribution
      (fun i => CadlagInterval.map f hf.continuous ∘ X i) l
      (CadlagInterval.map f hf.continuous ∘ Z) μ μ' :=
  TendstoInDistribution.continuous_comp (continuous_map f hf) h

end
end SquareIce.FullPlaneWalk.QuenchedJ1
