import SquareIce.Components.AlmostEverywhereActualBand
import SquareIce.TorusLimit.TorusPositiveBoundaryLaw

/-!
# Actual component radii on absolute fibers and wired tori

The agreement/open-step geometry depends on `evenSpin` only at even faces.
On such faces the spin is invariant under `torusHeightAbs`, so every literal
component, dual fill, dual radius and top-valued radius is constant on an
absolute-height sign fiber.  This yields exact `2^k`-weighted laws for the
actual positively wired zero-winding torus measure, in both real and
extended-real forms.

`FiniteRadiusGtAt` is open in the cylinder topology.  Portmanteau therefore
propagates uniform finite-volume bounds on this event to weak cluster laws.
For a cluster whose components are a.e. finite, the same bound applies to
`componentRadiusTop`.  No polynomial DKKLM decay, alternating-circuit
probability bound, or a.e.-finiteness theorem is asserted here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

lemma evenSpin_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    {u : Lattice} (hu : EvenFace u) :
    evenSpin (torusHeightAbs h).1.1 u = evenSpin h.1.1 u := by
  obtain ⟨k, hk⟩ := even_height h.1.2.1 h.1.2.2 hu
  rw [evenSpin, evenSpin]
  change signPow (|h.1.1 u| / 2) = signPow (h.1.1 u / 2)
  rw [hk]
  have heq : |k + k| / 2 = |k| := by
    rw [show k + k = 2 * k by ring, abs_mul]
    norm_num
  rw [heq]
  have hkdiv : (k + k) / 2 = k := by omega
  rw [hkdiv]
  unfold signPow
  rw [Int.natAbs_abs]

lemma oddOpenStep_torusHeightAbs_iff {n : ℕ} (h : TorusHeight n)
    (v w : Lattice) :
    OddOpenStep (torusHeightAbs h).1.1 v w ↔ OddOpenStep h.1.1 v w := by
  constructor
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    rwa [evenSpin_torusHeightAbs h hu, evenSpin_torusHeightAbs h hz] at hs
  · rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hs⟩
    refine ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, ?_⟩
    rwa [evenSpin_torusHeightAbs h hu, evenSpin_torusHeightAbs h hz]

lemma complementComponent_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : Lattice) :
    complementComponent (torusHeightAbs h).1.1 seed =
      complementComponent h.1.1 seed := by
  symm
  apply complementComponent_eq_of_step_iff
  intro v w _hv
  exact oddOpenStep_torusHeightAbs_iff h v w

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

lemma componentForm_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : Lattice) :
    componentForm 1 (evenSpin (torusHeightAbs h).1.1)
        (complementComponent (torusHeightAbs h).1.1 seed) =
      componentForm 1 (evenSpin h.1.1) (complementComponent h.1.1 seed) := by
  funext u v
  by_cases hu : EvenFace u
  · simp only [componentForm, hu, if_true, evenSpin_torusHeightAbs h hu]
    rw [complementComponent_torusHeightAbs]
  · by_cases hv : EvenFace v
    · simp only [componentForm, hu, hv, if_false, if_true,
        evenSpin_torusHeightAbs h hv]
      rw [complementComponent_torusHeightAbs]
    · simp [componentForm, hu, hv]

lemma dualFill_torusHeightAbs {n : ℕ} (h : TorusHeight n) (seed : Lattice)
    (hC : (complementComponent h.1.1 seed).Finite)
    (hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite) :
    dualFill (torusHeightAbs h).1.1 seed hCA = dualFill h.1.1 seed hC := by
  have hcomp : complementComponent h.1.1 seed =
      complementComponent (torusHeightAbs h).1.1 seed :=
    (complementComponent_torusHeightAbs h seed).symm
  have hanchor := exterior_anchor_eq_of_component_eq hCA hC hcomp
  change {z | ¬ ZeroConnected
      (componentForm 1 (evenSpin (torusHeightAbs h).1.1)
        (complementComponent (torusHeightAbs h).1.1 seed)) z
      (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (torusHeightAbs h).1.1) hCA).anchor} = _
  change _ = {z | ¬ ZeroConnected
      (componentForm 1 (evenSpin h.1.1) (complementComponent h.1.1 seed)) z
      (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h.1.1) hC).anchor}
  ext z
  change (¬ ZeroConnected
      (componentForm 1 (evenSpin (torusHeightAbs h).1.1)
        (complementComponent (torusHeightAbs h).1.1 seed)) z
      (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (torusHeightAbs h).1.1) hCA).anchor) ↔ _
  rw [zeroConnected_iff_of_adjacent
      (fun {u v} _huv => congrFun (congrFun (componentForm_torusHeightAbs h seed) u) v)
      z (exteriorGeometryOfFinite (s := 1)
        (sigma := evenSpin (torusHeightAbs h).1.1) hCA).anchor,
    hanchor]
  rfl

lemma dualRadius_torusHeightAbs {n : ℕ} (h : TorusHeight n) (seed : Lattice)
    (hC : (complementComponent h.1.1 seed).Finite)
    (hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite) :
    dualRadius (torusHeightAbs h).1.1 seed hCA = dualRadius h.1.1 seed hC := by
  unfold dualRadius planeFill
  rw [dualFill_torusHeightAbs h seed hC hCA]

/-- The literal top-valued component radius is constant on every
absolute-height sign fiber.  The infinite-component value is preserved too. -/
theorem componentRadiusTop_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : Lattice) :
    componentRadiusTop (torusHeightAbs h).1.1 seed =
      componentRadiusTop h.1.1 seed := by
  by_cases hC : (complementComponent h.1.1 seed).Finite
  · have hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite := by
      rw [complementComponent_torusHeightAbs]
      exact hC
    rw [componentRadiusTop_of_finite hCA, componentRadiusTop_of_finite hC,
      dualRadius_torusHeightAbs h seed hC hCA]
  · have hCA : ¬ (complementComponent (torusHeightAbs h).1.1 seed).Finite := by
      rw [complementComponent_torusHeightAbs]
      exact hC
    rw [componentRadiusTop_of_infinite hCA, componentRadiusTop_of_infinite hC]

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance fiberRadiusAbsoluteComponentPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The literal radius-tail event viewed on a nonnegative absolute profile. -/
def AbsoluteComponentRadiusGt {n : ℕ} (seed : Lattice) (L : ℝ) :
    NonnegativeTorusHeight n → Prop := fun ξ =>
  ENNReal.ofReal L < componentRadiusTop ξ.1.1.1 seed

/-- The actual positively wired zero-winding torus law, lifted to the
full-plane environment space. -/
noncomputable def positiveBoundaryFiniteVolumeMeasure (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    Measure Environment :=
  Measure.map (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
    periodicLift ω.1.1) (positiveBoundaryZeroWindingMeasure n B)

lemma measurable_positiveBoundaryLift (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) :
    Measurable (fun ω : PositiveBoundaryZeroWindingEnvironment n B =>
      periodicLift ω.1.1) :=
  (measurable_periodicLift n).comp Measurable.of_discrete

instance positiveBoundaryFiniteVolumeMeasure_isProbability (n : ℕ) [NeZero n]
    (B : Set (Vertex n)) [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)] :
    IsProbabilityMeasure (positiveBoundaryFiniteVolumeMeasure n B) :=
  Measure.isProbabilityMeasure_map (measurable_positiveBoundaryLift n B).aemeasurable

lemma componentRadiusTop_periodicLift_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed : Lattice) :
    componentRadiusTop (normalizedHeight (periodicLift ω.1.1)) seed =
      componentRadiusTop (positiveBoundaryAbsoluteHeight ω).1.1.1 seed := by
  exact (componentRadiusTop_torusHeightAbs (zeroWindingHeight ω.1) seed).symm

/-- **Exact finite wired-torus radius law.**  The tail of the literal
`componentRadiusTop`, with infinite components assigned `⊤`, is the normalized
`2^k`-weighted absolute-profile event.  This is an identity for the actual
square-ice measure and arbitrary positive finite wiring, not a DKKLM tail
assumption or a support-count surrogate. -/
theorem positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
      (∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  rw [Measure.real_def, positiveBoundaryFiniteVolumeMeasure,
    Measure.map_apply (measurable_positiveBoundaryLift n B)
      (measurableSet_componentRadiusTop_gt seed L)]
  have hset :
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1) ⁻¹'
          {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
        {ω | AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)} := by
    ext ω
    change ENNReal.ofReal L < componentRadiusTop
      (normalizedHeight (periodicLift ω.1.1)) seed ↔ _
    rw [componentRadiusTop_periodicLift_eq_absolute]
    rfl
  rw [hset, ← Measure.real_def,
    ← integral_indicator_one (MeasurableSet.of_discrete),
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteComponentRadiusGt seed L)]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hω : AbsoluteComponentRadiusGt seed L (positiveBoundaryAbsoluteHeight ω) <;>
    simp [Set.indicator, hω]

end
end SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge

open InfiniteVolume TorusLimit
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

noncomputable section

/-- A finite height cylinder is open in the actual cylinder topology. -/
lemma isOpen_heightCylinder (s : Finset Lattice) (a : (↥s → ℤ)) :
    IsOpen (heightCylinder s a) := by
  rw [show heightCylinder s a = ⋂ x : ↥s,
      {ω : Environment | normalizedHeight ω x.1 = a x} by
    ext ω
    simp only [heightCylinder, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]]
  apply isOpen_iInter_of_finite
  intro x
  change IsOpen ((fun ω : Environment => normalizedHeight ω x.1) ⁻¹' {a x})
  exact (isOpen_discrete _).preimage (continuous_normalizedHeight_int x.1)

/-- Positive finite-height persistence defines an open cylinder event. -/
theorem isOpen_of_heightLocallyPersistent {P : Environment → Prop}
    (hP : HeightLocallyPersistent P) : IsOpen {ω | P ω} := by
  let A : Set Environment := {ω | P ω}
  have hrepr : A = ⋃ s : Finset Lattice, ⋃ a : (↥s → ℤ),
      ⋃ (_ : heightCylinder s a ⊆ A), heightCylinder s a := by
    ext ω
    constructor
    · intro hω
      obtain ⟨s, hs⟩ := hP ω hω
      let a : (↥s → ℤ) := fun x => normalizedHeight ω x
      have hωa : ω ∈ heightCylinder s a := by intro x hx; rfl
      have hsub : heightCylinder s a ⊆ A := by
        intro η hη
        exact hs η hη
      exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨a,
        Set.mem_iUnion.mpr ⟨hsub, hωa⟩⟩⟩
    · intro hω
      obtain ⟨s, hω⟩ := Set.mem_iUnion.mp hω
      obtain ⟨a, hω⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hsub, hω⟩ := Set.mem_iUnion.mp hω
      exact hsub hω
  change IsOpen A
  rw [hrepr]
  exact isOpen_iUnion (fun s => isOpen_iUnion (fun a =>
    isOpen_iUnion (fun _ => isOpen_heightCylinder s a)))

/-- The finite-component part of the radius-tail event is open, not merely
measurable.  No openness assertion is made for the infinite-component event. -/
theorem isOpen_finiteRadiusGtAt (seed : Lattice) (L : ℝ) :
    IsOpen {ω | FiniteRadiusGtAt seed L ω} :=
  isOpen_of_heightLocallyPersistent (heightLocallyPersistent_finiteRadiusGtAt seed L)

/-- Portmanteau propagation for the genuine finite-component radius event.
The top-valued tail additionally requires control of infinite components. -/
theorem measure_finiteRadiusGtAt_le_liminf {ι : Type*} {l : Filter ι}
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (L : ℝ) :
    (μ : Measure Environment) {ω | FiniteRadiusGtAt seed L ω} ≤
      l.liminf (fun i => (μs i : Measure Environment)
        {ω | FiniteRadiusGtAt seed L ω}) :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
    (isOpen_finiteRadiusGtAt seed L)

end
end SquareIce.ComponentBandBridge

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance fiberRadiusAbsoluteFinitePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The open, finite-component part of the radius tail on an absolute profile. -/
def AbsoluteFiniteRadiusGt {n : ℕ} (seed : Lattice) (L : ℝ) :
    NonnegativeTorusHeight n → Prop := fun ξ =>
  ∃ hC : (complementComponent ξ.1.1.1 seed).Finite,
    L < dualRadius ξ.1.1.1 seed hC

lemma finiteRadiusGt_periodicLift_iff_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed : Lattice) (L : ℝ) :
    FiniteRadiusGtAt seed L (periodicLift ω.1.1) ↔
      AbsoluteFiniteRadiusGt seed L (positiveBoundaryAbsoluteHeight ω) := by
  let h := zeroWindingHeight ω.1
  change (∃ hC : (complementComponent h.1.1 seed).Finite,
      L < dualRadius h.1.1 seed hC) ↔
    ∃ hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite,
      L < dualRadius (torusHeightAbs h).1.1 seed hCA
  constructor
  · rintro ⟨hC, hL⟩
    have hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite := by
      rw [complementComponent_torusHeightAbs]
      exact hC
    refine ⟨hCA, ?_⟩
    rwa [dualRadius_torusHeightAbs h seed hC hCA]
  · rintro ⟨hCA, hL⟩
    have hC : (complementComponent h.1.1 seed).Finite := by
      rw [← complementComponent_torusHeightAbs]
      exact hCA
    refine ⟨hC, ?_⟩
    rwa [dualRadius_torusHeightAbs h seed hC hCA] at hL

/-- Exact finite wired-torus law for the open finite-component radius event. -/
theorem positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusGt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | FiniteRadiusGtAt seed L ω} =
      (∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight (AbsoluteFiniteRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  classical
  rw [Measure.real_def, positiveBoundaryFiniteVolumeMeasure,
    Measure.map_apply (measurable_positiveBoundaryLift n B)
      (measurableSet_finiteRadiusGtAt seed L)]
  have hset :
      (fun ω : PositiveBoundaryZeroWindingEnvironment n B => periodicLift ω.1.1) ⁻¹'
          {ω | FiniteRadiusGtAt seed L ω} =
        {ω | AbsoluteFiniteRadiusGt seed L (positiveBoundaryAbsoluteHeight ω)} := by
    ext ω
    exact finiteRadiusGt_periodicLift_iff_absolute ω seed L
  rw [hset, ← Measure.real_def,
    ← integral_indicator_one (MeasurableSet.of_discrete),
    ← integral_positiveBoundaryZeroWinding_event n B
      (AbsoluteFiniteRadiusGt seed L)]
  apply integral_congr_ae
  filter_upwards [] with ω
  by_cases hω : AbsoluteFiniteRadiusGt seed L (positiveBoundaryAbsoluteHeight ω) <;>
    simp [Set.indicator, hω]

/-- Expanded `2^k` numerator for the literal top-valued radius tail. -/
theorem positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt_eq_sum
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
      (∑ ξ : PositiveBoundaryProfile n B,
          if AbsoluteComponentRadiusGt seed L ξ.1 then
            (2 : ℝ) ^ Fintype.card (FreeComponent ξ.1 B) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B,
          (2 : ℝ) ^ Fintype.card (FreeComponent ξ.1 B) := by
  rw [positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt]
  rfl

/-- Expanded `2^k` numerator for the finite-component radius event. -/
theorem positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusGt_eq_sum
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ) :
    (positiveBoundaryFiniteVolumeMeasure n B).real
        {ω | FiniteRadiusGtAt seed L ω} =
      (∑ ξ : PositiveBoundaryProfile n B,
          if AbsoluteFiniteRadiusGt seed L ξ.1 then
            (2 : ℝ) ^ Fintype.card (FreeComponent ξ.1 B) else 0) /
        ∑ ξ : PositiveBoundaryProfile n B,
          (2 : ℝ) ^ Fintype.card (FreeComponent ξ.1 B) := by
  rw [positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusGt]
  rfl

end
end SquareIce.TorusLimit

namespace SquareIce.ComponentBandBridge

open InfiniteVolume
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology

noncomputable section

/-- Uniform bounds on the finite-component event pass through weak convergence. -/
theorem measure_finiteRadiusGtAt_le_of_tendsto_of_bound {ι : Type*}
    {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (L : ℝ) (q : ℝ≥0∞)
    (hbound : ∀ i, (μs i : Measure Environment)
      {ω | FiniteRadiusGtAt seed L ω} ≤ q) :
    (μ : Measure Environment) {ω | FiniteRadiusGtAt seed L ω} ≤ q := by
  apply (measure_finiteRadiusGtAt_le_liminf hlim seed L).trans
  exact Filter.liminf_le_of_frequently_le (Filter.Frequently.of_forall hbound)

/-- Under the explicitly supplied a.e.-finiteness assumption, the top-valued
radius tail is exactly the open finite-component radius event. -/
theorem measure_componentRadiusTop_gt_eq_finiteRadiusGt_of_ae_finite
    (μ : Measure Environment) (seed : Lattice) (L : ℝ)
    (hfin : ∀ᵐ ω ∂μ, FiniteComponentAt seed ω) :
    μ {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
      μ {ω | FiniteRadiusGtAt seed L ω} := by
  apply measure_congr
  filter_upwards [hfin] with ω hC
  have hr : 0 < dualRadius (normalizedHeight ω) seed hC :=
    lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
  apply propext
  change (ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed) ↔
    ∃ hC' : FiniteComponentAt seed ω,
      L < dualRadius (normalizedHeight ω) seed hC'
  rw [componentRadiusTop_of_finite hC, ENNReal.ofReal_lt_ofReal_iff hr]
  constructor
  · exact fun hL => ⟨hC, hL⟩
  · rintro ⟨hC', hL⟩
    exact hL

/-- Exact remaining reduction for a weak cluster law: a uniform bound on all
finite-volume finite-component events, together with a.e. finiteness of the
cluster, bounds the literal top-valued tail used by `ofDKKLMRadiusTail`. -/
theorem measure_componentRadiusTop_gt_le_of_tendsto_of_bound_of_ae_finite
    {ι : Type*} {l : Filter ι} [NeBot l]
    {μ : ProbabilityMeasure Environment} {μs : ι → ProbabilityMeasure Environment}
    (hlim : Tendsto μs l (𝓝 μ)) (seed : Lattice) (L : ℝ) (q : ℝ≥0∞)
    (hbound : ∀ i, (μs i : Measure Environment)
      {ω | FiniteRadiusGtAt seed L ω} ≤ q)
    (hfin : ∀ᵐ ω ∂(μ : Measure Environment), FiniteComponentAt seed ω) :
    (μ : Measure Environment)
      {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤ q := by
  rw [measure_componentRadiusTop_gt_eq_finiteRadiusGt_of_ae_finite
    (μ : Measure Environment) seed L hfin]
  exact measure_finiteRadiusGtAt_le_of_tendsto_of_bound hlim seed L q hbound

end
end SquareIce.ComponentBandBridge

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance fiberRadiusTopPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Extended-real form of the actual finite wired-torus radius law, ready
for the measure-valued DKKLM input. -/
theorem positiveBoundaryFiniteVolumeMeasure_componentRadiusTop_gt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (seed : Lattice) (L : ℝ) :
    positiveBoundaryFiniteVolumeMeasure n B
        {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} =
      ENNReal.ofReal ((∑ ξ : PositiveBoundaryProfile n B,
          positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L) ξ) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ) := by
  have hreal := positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt
    n B seed L
  rw [Measure.real_def] at hreal
  rw [← hreal]
  exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.componentRadiusTop_torusHeightAbs
#print axioms SquareIce.TorusLimit.positiveBoundaryFiniteVolumeMeasure_componentRadiusTop_gt
#print axioms SquareIce.TorusLimit.positiveBoundaryFiniteVolumeMeasure_real_componentRadiusTop_gt_eq_sum
#print axioms SquareIce.TorusLimit.positiveBoundaryFiniteVolumeMeasure_real_finiteRadiusGt_eq_sum
#print axioms SquareIce.ComponentBandBridge.isOpen_finiteRadiusGtAt
#print axioms SquareIce.ComponentBandBridge.measure_finiteRadiusGtAt_le_liminf
#print axioms SquareIce.ComponentBandBridge.measure_componentRadiusTop_gt_le_of_tendsto_of_bound_of_ae_finite
