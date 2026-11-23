import SquareIce.TorusLimit.FiberRadius
import SquareIce.TorusLimit.WiredAlternatingArm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # A component-volume input for the literal rooted radius tail

A simple path in an `N`-point actual complementary component has at most `N`
vertices.  Consequently every point of that component is at `ℓ¹` distance at
most `2*N` from its root.  The already constructed exterior box contains the
entire dual fill, including all holes, so this gives a linear upper bound for
the literal `dualRadius` in terms of component cardinality.

Markov's inequality turns the contrapositive into a quantitative bound on the
open finite-component radius event.  On a weak limit, this is unconditional
for that finite-component event.  For the top-valued radius, which is `⊤` on an
infinite component, we separately assume almost-sure component finiteness.
No DKKLM arm exponent, Gibbs law, or full `thm:main`/`qip` conclusion is claimed.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter
open SquareIce Environment Environment.Torus

namespace SquareIce.ComponentVolumeBridge

open Components InfiniteVolume TorusLimit ComponentBandBridge

noncomputable section

/-- The graph whose vertices are faces and whose edges are exactly the actual
open diagonal steps. -/
def openComplementGraph (h : Lattice → ℤ) : SimpleGraph Lattice where
  Adj := OddOpenStep h
  symm := ⟨fun {_ _} => oddOpenStep_symm⟩
  loopless := ⟨by
    intro v hvv
    have hd := hvv.1
    rw [diagonalAdjacent_iff_coords] at hd
    rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> omega⟩

/-- Number of diagonal lattice steps needed to ignore orientation. -/
def faceL1 (x y : Lattice) : ℕ :=
  (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

lemma faceL1_of_openStep {h : Lattice → ℤ} {x y : Lattice}
    (hxy : OddOpenStep h x y) : faceL1 x y = 2 := by
  have hd := hxy.1
  rw [diagonalAdjacent_iff_coords] at hd
  rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    simp [faceL1, h₁, h₂]

lemma faceL1_triangle (x y z : Lattice) :
    faceL1 x z ≤ faceL1 x y + faceL1 y z := by
  have hx : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
  have hy : x.2 - z.2 = (x.2 - y.2) + (y.2 - z.2) := by ring
  have h₁ := Int.natAbs_add_le (x.1 - y.1) (y.1 - z.1)
  have h₂ := Int.natAbs_add_le (x.2 - y.2) (y.2 - z.2)
  simp only [faceL1, hx, hy]
  omega

lemma faceL1_le_two_mul_walk_length {h : Lattice → ℤ} {u v : Lattice}
    (p : (openComplementGraph h).Walk u v) : faceL1 u v ≤ 2 * p.length := by
  induction p with
  | nil => simp [faceL1]
  | @cons a b c hab p ih =>
      calc
        faceL1 a c ≤ faceL1 a b + faceL1 b c := faceL1_triangle _ _ _
        _ ≤ 2 + 2 * p.length := add_le_add (le_of_eq (faceL1_of_openStep hab)) ih
        _ = 2 * (SimpleGraph.Walk.cons hab p).length := by simp; omega

lemma reachable_of_mem_complementComponent {h : Lattice → ℤ} {seed z : Lattice}
    (hz : z ∈ complementComponent h seed) :
    (openComplementGraph h).Reachable seed z := by
  change Relation.EqvGen (OddOpenStep h) seed z at hz
  induction hz with
  | refl x => exact SimpleGraph.Reachable.refl _
  | rel x y hxy => exact SimpleGraph.Adj.reachable hxy
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz

/-- Every vertex on a walk started in the selected component stays in it. -/
lemma mem_complementComponent_of_mem_walk_support {h : Lattice → ℤ}
    {seed u z : Lattice} (p : (openComplementGraph h).Walk u z) :
    u ∈ complementComponent h seed →
      ∀ x ∈ p.support, x ∈ complementComponent h seed := by
  induction p with
  | nil =>
      intro hu x hx
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst x
      exact hu
  | @cons a b c hab p ih =>
      intro hu x hx
      have hb : b ∈ complementComponent h seed :=
        (mem_complementComponent_iff_of_openStep seed a b hab).mp hu
      rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hu
      · exact ih hb x hx

/-- A simple representative of a component point uses at most all the points
of that component. -/
lemma exists_path_length_add_one_le_ncard {h : Lattice → ℤ}
    {seed z : Lattice} (hC : (complementComponent h seed).Finite)
    (hz : z ∈ complementComponent h seed) :
    ∃ p : (openComplementGraph h).Path seed z,
      p.1.length + 1 ≤ (complementComponent h seed).ncard := by
  classical
  obtain ⟨w⟩ := reachable_of_mem_complementComponent hz
  let p := w.toPath
  have hsub : ∀ x ∈ p.1.support, x ∈ complementComponent h seed := by
    intro x hx
    apply mem_complementComponent_of_mem_walk_support w
      (seed_mem_complementComponent h seed)
    exact w.support_toPath_subset_support hx
  have hfin : p.1.support.toFinset ⊆ hC.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact (hC.mem_toFinset).mpr (hsub x hx)
  refine ⟨p, ?_⟩
  calc
    p.1.length + 1 = p.1.support.length := p.1.length_support.symm
    _ = p.1.support.toFinset.card :=
      (List.toFinset_card_of_nodup p.isPath.support_nodup).symm
    _ ≤ hC.toFinset.card := Finset.card_le_card hfin
    _ = (complementComponent h seed).ncard :=
      (Set.ncard_eq_toFinset_card _ hC).symm

/-- Cardinality controls the `ℓ¹` eccentricity from the root. -/
lemma faceL1_le_two_mul_of_ncard_le {h : Lattice → ℤ} {seed z : Lattice}
    (hC : (complementComponent h seed).Finite)
    (hz : z ∈ complementComponent h seed) {N : ℕ}
    (hN : (complementComponent h seed).ncard ≤ N) : faceL1 seed z ≤ 2 * N := by
  obtain ⟨p, hp⟩ := exists_path_length_add_one_le_ncard hC hz
  exact (faceL1_le_two_mul_walk_length p.1).trans (by omega)

/-- The `ℓ¹` norm of the seed, used by the origin-centred exterior box. -/
def seedCoordinateBound (seed : Lattice) : ℕ := seed.1.natAbs + seed.2.natAbs

lemma finiteCoordinateBound_le_of_ncard_le {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) {N : ℕ}
    (hN : (complementComponent h seed).ncard ≤ N) :
    finiteCoordinateBound hC ≤ seedCoordinateBound seed + 2 * N := by
  classical
  unfold finiteCoordinateBound
  apply Finset.sup_le
  intro z hz
  have hzC := (hC.mem_toFinset).mp hz
  have hd := faceL1_le_two_mul_of_ncard_le hC hzC hN
  have ht := faceL1_triangle (0, 0) seed z
  have ht' : z.1.natAbs + z.2.natAbs ≤
      seedCoordinateBound seed + faceL1 seed z := by
    simpa [faceL1, seedCoordinateBound] using ht
  omega

/-- The radius level at which cardinality must exceed `N`. -/
def componentVolumeRadiusLevel (seed : Lattice) (N : ℕ) : ℝ :=
  1 + 2 * (seedCoordinateBound seed : ℝ) + 4 * (N : ℝ)

/-- **Volume-scale bound for the actual dual radius.**  Holes are included:
the proof uses the entire `dualFill`, not just the original odd-face set. -/
theorem dualRadius_le_componentVolumeRadiusLevel_of_ncard_le
    {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) {N : ℕ}
    (hN : (complementComponent h seed).ncard ≤ N) :
    dualRadius h seed hC ≤ componentVolumeRadiusLevel seed N := by
  classical
  let R : ℕ := seedCoordinateBound seed + 2 * N
  have hR : finiteCoordinateBound hC ≤ R := finiteCoordinateBound_le_of_ncard_le hC hN
  have hbox : ∀ z ∈ dualFill h seed hC, z ∈ boxFaces R := by
    intro z hz
    have hz₀ := dualFill_subset_excluded h seed hC hz
    change z ∈ boxFaces (finiteCoordinateBound hC) at hz₀
    simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hz₀ ⊢
    omega
  have hdiam : Metric.diam (planeFill h seed hC) ≤ 2 * (R : ℝ) := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [dist_integerToPlane]
    unfold lInfinityDist
    have hxbox := hbox x hx
    have hybox := hbox y hy
    simp only [boxFaces, Finset.mem_product, Finset.mem_Icc] at hxbox hybox
    have hx₁ : |x.1| ≤ (R : ℤ) := abs_le.mpr hxbox.1
    have hx₂ : |x.2| ≤ (R : ℤ) := abs_le.mpr hxbox.2
    have hy₁ : |y.1| ≤ (R : ℤ) := abs_le.mpr hybox.1
    have hy₂ : |y.2| ≤ (R : ℤ) := abs_le.mpr hybox.2
    apply max_le
    · have hxy : |x.1 - y.1| ≤ ((2 * R : ℕ) : ℤ) := by
        rw [abs_le] at hx₁ hy₁ ⊢
        omega
      exact_mod_cast hxy
    · have hxy : |x.2 - y.2| ≤ ((2 * R : ℕ) : ℤ) := by
        rw [abs_le] at hx₂ hy₂ ⊢
        omega
      exact_mod_cast hxy
  unfold dualRadius componentVolumeRadiusLevel
  dsimp [R] at hdiam
  push_cast at hdiam
  linarith

/-- Finite cardinality, with zero assigned to an infinite component. -/
noncomputable def componentVolume (h : Lattice → ℤ) (seed : Lattice) : ℕ := by
  classical
  exact if hC : (complementComponent h seed).Finite then
    (complementComponent h seed).ncard
  else 0

@[simp] lemma componentVolume_of_finite {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) :
    componentVolume h seed = (complementComponent h seed).ncard := by
  simp [componentVolume, hC]

lemma ncard_lt_of_dualRadius_gt_componentVolumeRadiusLevel
    {h : Lattice → ℤ} {seed : Lattice}
    (hC : (complementComponent h seed).Finite) {N : ℕ}
    (hr : componentVolumeRadiusLevel seed N < dualRadius h seed hC) :
    N < (complementComponent h seed).ncard := by
  by_contra hn
  exact (not_lt_of_ge
    (dualRadius_le_componentVolumeRadiusLevel_of_ncard_le hC (Nat.le_of_not_gt hn))) hr

/-- **Natural-index radius tail from mean component volume.**  The event is the
finite-component part of the literal dual-radius tail. -/
theorem measure_finiteDualRadius_le_lintegral_componentVolume_div
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : Ω → Lattice → ℤ) (seed : Lattice) (N : ℕ)
    (hmeas : AEMeasurable
      (fun ω => (componentVolume (H ω) seed : ℝ≥0∞)) μ) :
    μ {ω | ∃ hC : (complementComponent (H ω) seed).Finite,
        componentVolumeRadiusLevel seed N < dualRadius (H ω) seed hC} ≤
      (∫⁻ ω, (componentVolume (H ω) seed : ℝ≥0∞) ∂μ) /
        (((N + 1 : ℕ) : ℝ≥0∞)) := by
  have hsub : {ω | ∃ hC : (complementComponent (H ω) seed).Finite,
      componentVolumeRadiusLevel seed N < dualRadius (H ω) seed hC} ⊆
      {ω | (((N + 1 : ℕ) : ℝ≥0∞)) ≤ (componentVolume (H ω) seed : ℝ≥0∞)} := by
    rintro ω ⟨hC, hr⟩
    have hn := ncard_lt_of_dualRadius_gt_componentVolumeRadiusLevel hC hr
    change (((N + 1 : ℕ) : ℝ≥0∞)) ≤ (componentVolume (H ω) seed : ℝ≥0∞)
    rw [componentVolume_of_finite hC]
    exact_mod_cast (show N + 1 ≤ (complementComponent (H ω) seed).ncard by omega)
  exact (measure_mono hsub).trans
    (meas_ge_le_lintegral_div hmeas (by simp) (by simp))

/-- The finite wired measures packaged for their existing weak limit. -/
noncomputable def wiredProbabilityMeasure (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    ProbabilityMeasure Environment :=
  ⟨positiveBoundaryFiniteVolumeMeasure n B, inferInstance⟩

@[simp] lemma coe_wiredProbabilityMeasure (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    (wiredProbabilityMeasure n B : Measure Environment) =
      positiveBoundaryFiniteVolumeMeasure n B := rfl

/-- Finite positively wired zero-winding torus form of the volume Markov
bound.  The source measure is discrete, hence its volume observable is
measurable without an additional cylinder-measurability premise. -/
theorem positiveBoundaryFiniteVolumeMeasure_finiteRadius_le_componentVolume_div
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (N : ℕ) :
    positiveBoundaryFiniteVolumeMeasure n B
        {ω | FiniteRadiusGtAt seed (componentVolumeRadiusLevel seed N) ω} ≤
      (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
        ∂positiveBoundaryZeroWindingMeasure n B) / (((N + 1 : ℕ) : ℝ≥0∞)) := by
  rw [positiveBoundaryFiniteVolumeMeasure,
    Measure.map_apply (measurable_positiveBoundaryLift n B)
      (measurableSet_finiteRadiusGtAt seed (componentVolumeRadiusLevel seed N))]
  have hset :
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1) ⁻¹'
        {ω | FiniteRadiusGtAt seed (componentVolumeRadiusLevel seed N) ω} =
      {ω | ∃ hC : (complementComponent
          (positiveBoundaryAbsoluteHeight ω).1.1.1 seed).Finite,
        componentVolumeRadiusLevel seed N <
          dualRadius (positiveBoundaryAbsoluteHeight ω).1.1.1 seed hC} := by
    ext ω
    exact finiteRadiusGt_periodicLift_iff_absolute ω seed
      (componentVolumeRadiusLevel seed N)
  rw [hset]
  exact measure_finiteDualRadius_le_lintegral_componentVolume_div
    (positiveBoundaryZeroWindingMeasure n B)
    (fun ω => (positiveBoundaryAbsoluteHeight ω).1.1.1) seed N
    Measurable.of_discrete.aemeasurable

/-- **Weak-limit finite-component radius rate.**  A common finite upper bound
on expected component cardinality gives a denominator `N+1`, at an explicit
linear radius level.  Infinite components are not part of the event. -/
theorem measure_finiteRadiusGtAt_le_of_tendsto_wired_of_componentVolume_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (B : ∀ i, Set (Vertex (n i)))
    [∀ i, Nonempty (PositiveBoundaryZeroWindingEnvironment (n i) (B i))]
    (μ : ProbabilityMeasure Environment)
    (hlim : Tendsto (fun i => wiredProbabilityMeasure (n i) (B i)) l (𝓝 μ))
    (seed : Lattice) (N : ℕ) (M : ℝ≥0∞)
    (hbound : ∀ i,
      (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
        ∂positiveBoundaryZeroWindingMeasure (n i) (B i)) ≤ M) :
    (μ : Measure Environment)
      {ω | FiniteRadiusGtAt seed (componentVolumeRadiusLevel seed N) ω} ≤
        M / (((N + 1 : ℕ) : ℝ≥0∞)) := by
  apply measure_finiteRadiusGtAt_le_of_tendsto_of_bound hlim seed
    (componentVolumeRadiusLevel seed N) (M / (((N + 1 : ℕ) : ℝ≥0∞)))
  intro i
  exact (positiveBoundaryFiniteVolumeMeasure_finiteRadius_le_componentVolume_div
    (n i) (B i) seed N).trans (ENNReal.div_le_div_right (hbound i) _)

/-- With a separately supplied a.e.-finiteness proof, the same bound applies to
the literal top-valued full-plane component radius. -/
theorem measure_componentRadiusTop_gt_le_of_tendsto_wired_of_componentVolume_bound
    {ι : Type*} {l : Filter ι} [NeBot l]
    (n : ι → ℕ) [∀ i, NeZero (n i)]
    (B : ∀ i, Set (Vertex (n i)))
    [∀ i, Nonempty (PositiveBoundaryZeroWindingEnvironment (n i) (B i))]
    (μ : ProbabilityMeasure Environment)
    (hlim : Tendsto (fun i => wiredProbabilityMeasure (n i) (B i)) l (𝓝 μ))
    (seed : Lattice) (N : ℕ) (M : ℝ≥0∞)
    (hbound : ∀ i,
      (∫⁻ ω, (componentVolume (positiveBoundaryAbsoluteHeight ω).1.1.1 seed : ℝ≥0∞)
        ∂positiveBoundaryZeroWindingMeasure (n i) (B i)) ≤ M)
    (hfin : ∀ᵐ ω ∂(μ : Measure Environment), FiniteComponentAt seed ω) :
    (μ : Measure Environment)
      {ω | ENNReal.ofReal (componentVolumeRadiusLevel seed N) <
        componentRadiusTop (normalizedHeight ω) seed} ≤ M / (((N + 1 : ℕ) : ℝ≥0∞)) := by
  rw [measure_componentRadiusTop_gt_eq_finiteRadiusGt_of_ae_finite
    (μ : Measure Environment) seed (componentVolumeRadiusLevel seed N) hfin]
  exact measure_finiteRadiusGtAt_le_of_tendsto_wired_of_componentVolume_bound
    n B μ hlim seed N M hbound

/-- The radius levels used above really escape to infinity. -/
lemma tendsto_componentVolumeRadiusLevel (seed : Lattice) :
    Tendsto (componentVolumeRadiusLevel seed) atTop atTop := by
  unfold componentVolumeRadiusLevel
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
  have hc : Tendsto (fun _ : ℕ => 1 + 2 * (seedCoordinateBound seed : ℝ)) atTop
      (𝓝 (1 + 2 * (seedCoordinateBound seed : ℝ))) := tendsto_const_nhds
  exact hc.add_atTop h

/-- For finite expected-volume numerator, the radius-tail bound vanishes like
`1 / (N+1)`. -/
lemma tendsto_componentVolume_tail_bound (M : ℝ≥0) :
    Tendsto (fun N : ℕ => (M : ℝ≥0∞) / (((N + 1 : ℕ) : ℝ≥0∞))) atTop (𝓝 0) := by
  have hnn : Tendsto (fun N : ℕ => M / (N + 1 : ℝ≥0)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat M).comp (tendsto_add_atTop_nat 1)
  have he := ENNReal.tendsto_coe.mpr hnn
  apply he.congr'
  filter_upwards [] with N
  rw [ENNReal.coe_div (by positivity : ((N : ℝ≥0) + 1) ≠ 0)]
  simp

end
end SquareIce.ComponentVolumeBridge
