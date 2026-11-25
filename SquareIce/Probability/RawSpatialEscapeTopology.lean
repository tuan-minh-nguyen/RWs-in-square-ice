import SquareIce.Probability.RawWalkFirstExitRealTime
import SquareIce.Probability.QuenchedJ1BoundedLaw

/-!
# Raw spatial escape and bounded continuous-path range topology

The raw skeleton has a countable range and an optional first-exit index.  This
file records the resulting full-horizon events without assuming that they have
probability one.  It also constructs the exact supremum radius of a continuous
path on the native bounded `J₁` horizon.  That second construction lives on
`ContinuousHorizonPath`, not on arbitrary càdlàg paths: compactness of the time
interval makes the continuous-map metric a genuine range supremum.

Closed-threshold first hitting and strict exceeding are kept distinct.  The
extended-range upper-bound statement and the strict raw nonescape statement are
proved separately rather than identified by an order shortcut.
-/

open Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace SquareIce.FullPlaneWalk.RawSpatialEscapeTopology

open InfiniteVolume
open SquareIce.FullPlaneWalk
open SquareIce.FullPlaneWalk.QuenchedJ1
open SquareIce.FullPlaneWalk.RealTimeCountDeconditioning

noncomputable section

/-- The native horizon always contains its left endpoint, including at zero
horizon.  This supplies the nonemptiness needed by the continuous-map metric. -/
def horizonZero (U : ℝ≥0) : Horizon U := ⟨0, by simp⟩

instance nonemptyHorizon (U : ℝ≥0) : Nonempty (Horizon U) := ⟨horizonZero U⟩

/-- Exact maximum distance from `x₀` attained over a continuous path on the
compact native horizon, expressed as the continuous-map distance to the
constant path. -/
def continuousPathRadius {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) : ℝ :=
  dist x (ContinuousMap.const _ x₀)

/-- The radius is the supremum of all pointwise distances. -/
theorem continuousPathRadius_eq_iSup {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) :
    continuousPathRadius x₀ x = ⨆ t, dist (x t) x₀ := by
  exact ContinuousMap.dist_eq_iSup

/-- Every pointwise distance is bounded by the exact path radius. -/
theorem dist_le_continuousPathRadius {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) (t : Horizon U) :
    dist (x t) x₀ ≤ continuousPathRadius x₀ x := by
  exact ContinuousMap.dist_apply_le_dist (f := x) (g := ContinuousMap.const _ x₀) t

/-- A closed ball contains the whole path exactly when it contains the radius. -/
theorem continuousPathRadius_le_iff {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) (a : ℝ) :
    continuousPathRadius x₀ x ≤ a ↔ ∀ t, dist (x t) x₀ ≤ a := by
  exact ContinuousMap.dist_le_iff_of_nonempty

/-- The strict radius bound is also exact; compactness rules out a sequence of
approaching but unattained values on a bounded continuous path. -/
theorem continuousPathRadius_lt_iff {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) (a : ℝ) :
    continuousPathRadius x₀ x < a ↔ ∀ t, dist (x t) x₀ < a := by
  exact ContinuousMap.dist_lt_iff_of_nonempty

/-- Strictly exceeding a real threshold happens at a genuine path time. -/
theorem lt_continuousPathRadius_iff {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) (a : ℝ) :
    a < continuousPathRadius x₀ x ↔ ∃ t, a < dist (x t) x₀ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge ((continuousPathRadius_le_iff x₀ x a).2 hn)) h
  · rintro ⟨t, ht⟩
    exact ht.trans_le (dist_le_continuousPathRadius x₀ x t)

/-- Reaching a closed threshold is characterized by a genuine path time. -/
theorem le_continuousPathRadius_iff {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) (a : ℝ) :
    a ≤ continuousPathRadius x₀ x ↔ ∃ t, a ≤ dist (x t) x₀ := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    exact (not_lt_of_ge h) ((continuousPathRadius_lt_iff x₀ x a).2 hn)
  · rintro ⟨t, ht⟩
    exact ht.trans (dist_le_continuousPathRadius x₀ x t)

/-- Uniform path convergence gives convergence of the exact radius. -/
theorem continuous_continuousPathRadius {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) : Continuous (continuousPathRadius x₀ :
      ContinuousHorizonPath U E → ℝ) := by
  exact continuous_id.dist continuous_const

/-- The exact range map is Borel measurable on continuous bounded-horizon paths. -/
theorem measurable_continuousPathRadius {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) : Measurable (continuousPathRadius x₀ :
      ContinuousHorizonPath U E → ℝ) :=
  (continuous_continuousPathRadius x₀).measurable

/-- Closed-threshold nonescape on the complete bounded horizon. -/
def continuousNonescapeEvent {U : ℝ≥0} (x₀ : E) [PseudoMetricSpace E] (a : ℝ) :
    Set (ContinuousHorizonPath U E) :=
  {x | continuousPathRadius x₀ x ≤ a}

/-- Strict escape beyond a threshold on the complete bounded horizon. -/
def continuousStrictEscapeEvent {U : ℝ≥0} (x₀ : E) [PseudoMetricSpace E] (a : ℝ) :
    Set (ContinuousHorizonPath U E) :=
  {x | a < continuousPathRadius x₀ x}

/-- The nonescape event is closed for uniform continuous-path convergence. -/
theorem isClosed_continuousNonescapeEvent {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (a : ℝ) : IsClosed (continuousNonescapeEvent x₀ a : Set (ContinuousHorizonPath U E)) := by
  exact isClosed_le (continuous_continuousPathRadius x₀) continuous_const

/-- Strict escape is open, with no boundary adjustment hidden in its statement. -/
theorem isOpen_continuousStrictEscapeEvent {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (a : ℝ) : IsOpen (continuousStrictEscapeEvent x₀ a : Set (ContinuousHorizonPath U E)) := by
  exact isOpen_lt continuous_const (continuous_continuousPathRadius x₀)

/-- Strict escape is precisely the complement of closed-threshold nonescape. -/
theorem continuousStrictEscapeEvent_eq_compl {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (a : ℝ) :
    continuousStrictEscapeEvent x₀ a =
      (continuousNonescapeEvent x₀ a : Set (ContinuousHorizonPath U E))ᶜ := by
  ext x
  simp [continuousStrictEscapeEvent, continuousNonescapeEvent, not_le]

/-- Both boundary conventions are Borel on the continuous-path space. -/
theorem measurableSet_continuousNonescapeEvent {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (a : ℝ) : MeasurableSet (continuousNonescapeEvent x₀ a :
      Set (ContinuousHorizonPath U E)) :=
  (isClosed_continuousNonescapeEvent x₀ a).measurableSet

/-- Strict escape is Borel, independently of whether the sphere is charged. -/
theorem measurableSet_continuousStrictEscapeEvent {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (a : ℝ) : MeasurableSet (continuousStrictEscapeEvent x₀ a :
      Set (ContinuousHorizonPath U E)) :=
  (isOpen_continuousStrictEscapeEvent x₀ a).measurableSet

/-- Increasing the radius enlarges closed nonescape. -/
theorem continuousNonescapeEvent_mono {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) {a b : ℝ} (hab : a ≤ b) :
    continuousNonescapeEvent x₀ a ⊆
      (continuousNonescapeEvent x₀ b : Set (ContinuousHorizonPath U E)) := by
  intro x hx
  exact hx.trans hab

/-- Increasing the radius shrinks strict escape. -/
theorem continuousStrictEscapeEvent_anti {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) {a b : ℝ} (hab : a ≤ b) :
    continuousStrictEscapeEvent x₀ b ⊆
      (continuousStrictEscapeEvent x₀ a : Set (ContinuousHorizonPath U E)) := by
  intro x hx
  exact hab.trans_lt hx

/-- Restriction to a shorter native horizon cannot increase the exact radius. -/
theorem continuousPathRadius_restrictHorizon_le {U T : ℝ≥0} {E : Type*}
    [PseudoMetricSpace E] (hUT : U ≤ T) (x₀ : E) (x : ContinuousHorizonPath T E) :
    continuousPathRadius x₀ (x.restrictHorizon hUT) ≤ continuousPathRadius x₀ x := by
  rw [continuousPathRadius_le_iff]
  intro t
  exact dist_le_continuousPathRadius x₀ x (horizonEmbed hUT t)

/-- Escape witnessed on a shorter horizon is escape on the full horizon. -/
theorem continuousStrictEscapeEvent_of_restrictHorizon {U T : ℝ≥0} {E : Type*}
    [PseudoMetricSpace E] (hUT : U ≤ T) (x₀ : E) (a : ℝ)
    {x : ContinuousHorizonPath T E}
    (hx : x.restrictHorizon hUT ∈ continuousStrictEscapeEvent x₀ a) :
    x ∈ continuousStrictEscapeEvent x₀ a := by
  exact hx.trans_le (continuousPathRadius_restrictHorizon_le hUT x₀ x)

/-- Full-horizon nonescape restricts to every shorter native horizon. -/
theorem continuousNonescapeEvent_restrictHorizon {U T : ℝ≥0} {E : Type*}
    [PseudoMetricSpace E] (hUT : U ≤ T) (x₀ : E) (a : ℝ)
    {x : ContinuousHorizonPath T E}
    (hx : x ∈ continuousNonescapeEvent x₀ a) :
    x.restrictHorizon hUT ∈ continuousNonescapeEvent x₀ a := by
  exact (continuousPathRadius_restrictHorizon_le hUT x₀ x).trans hx

/-- The image of a continuous path on its compact horizon is compact. -/
theorem isCompact_range_continuousPath {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x : ContinuousHorizonPath U E) : IsCompact (Set.range fun t => x t) := by
  exact isCompact_range x.continuous

/-- Every continuous bounded-horizon path has an integer open-ball range bound. -/
theorem exists_nat_continuousPath_range_bound {U : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x₀ : E) (x : ContinuousHorizonPath U E) :
    ∃ N : ℕ, ∀ t, dist (x t) x₀ < N := by
  obtain ⟨N, hN⟩ := exists_nat_gt (continuousPathRadius x₀ x)
  exact ⟨N, (continuousPathRadius_lt_iff x₀ x N).1 hN⟩

/-- The full-horizon raw closed-threshold escape event.  Its negation is the
`⊤` first-exit fibre, with no finite-hitting assumption. -/
def rawEscapeEvent (a : ℝ) (start : Lattice) : Set (ℕ → Choice) :=
  {C | rawFirstExit a start C ≠ ⊤}

/-- Strict raw escape beyond a real radius, keeping the threshold boundary out
of the event. -/
def rawStrictEscapeEvent (a : ℝ) (start : Lattice) : Set (ℕ → Choice) :=
  {C | ∃ k, a < ‖SquareIce.euclideanEmbed (displacement start C k)‖}

/-- The countable raw range in extended nonnegative reals.  `⊤` is allowed and
is not silently converted into a finite radius. -/
def rawDisplacementRadius (start : Lattice) (C : ℕ → Choice) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal ‖SquareIce.euclideanEmbed (displacement start C k)‖

private lemma measurable_rawDisplacementNorm (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice =>
      ‖SquareIce.euclideanEmbed (displacement start C k)‖) := by
  have hd : Measurable (fun C : ℕ → Choice => displacement start C k) :=
    (measurable_of_countable (fun x : Lattice => x - start)).comp
      (measurable_walkState start k)
  exact measurable_norm.comp ((measurable_of_countable SquareIce.euclideanEmbed).comp hd)

/-- Full-horizon closed escape is the exhaustion by all finite skeleton exits. -/
theorem rawEscapeEvent_eq_iUnion (a : ℝ) (start : Lattice) :
    rawEscapeEvent a start = ⋃ n, rawExitWithin a start n := by
  ext C
  constructor
  · intro hC
    cases hk : rawFirstExit a start C with
    | top => exact (hC hk).elim
    | coe k =>
        exact Set.mem_iUnion.2 ⟨k, (mem_rawExitWithin_iff a start k C).2
          ⟨k, hk, le_rfl⟩⟩
  · intro hC
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hC
    obtain ⟨k, hk, _⟩ := (mem_rawExitWithin_iff a start n C).1 hn
    change rawFirstExit a start C ≠ ⊤
    rw [hk]
    exact WithTop.coe_ne_top

/-- Full-horizon raw closed escape is measurable. -/
theorem measurableSet_rawEscapeEvent (a : ℝ) (start : Lattice) :
    MeasurableSet (rawEscapeEvent a start) := by
  rw [rawEscapeEvent_eq_iUnion]
  exact .iUnion fun n => measurableSet_rawExitWithin a start n

/-- The raw range is measurable using only the countable skeleton coordinates. -/
theorem measurable_rawDisplacementRadius (start : Lattice) :
    Measurable (rawDisplacementRadius start) := by
  exact .iSup fun k => (measurable_rawDisplacementNorm start k).ennreal_ofReal

/-- For a nonnegative threshold, strict raw range escape has the exact extended
range characterization. -/
theorem ofReal_lt_rawDisplacementRadius_iff {a : ℝ} (ha : 0 ≤ a)
    (start : Lattice) (C : ℕ → Choice) :
    ENNReal.ofReal a < rawDisplacementRadius start C ↔ C ∈ rawStrictEscapeEvent a start := by
  rw [rawDisplacementRadius, lt_iSup_iff]
  simp_rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]
  rfl

/-- The radius upper bound corresponds to all closed pointwise bounds.  It must
not be confused with the raw `⊤` fibre, whose pointwise bounds are strict. -/
theorem rawDisplacementRadius_le_ofReal_iff {a : ℝ} (ha : 0 ≤ a)
    (start : Lattice) (C : ℕ → Choice) :
    rawDisplacementRadius start C ≤ ENNReal.ofReal a ↔
      ∀ k, ‖SquareIce.euclideanEmbed (displacement start C k)‖ ≤ a := by
  rw [rawDisplacementRadius, iSup_le_iff]
  simp_rw [ENNReal.ofReal_le_ofReal_iff ha]

/-- Strict raw escape is a countable union and hence measurable. -/
theorem measurableSet_rawStrictEscapeEvent (a : ℝ) (start : Lattice) :
    MeasurableSet (rawStrictEscapeEvent a start) := by
  have hset : rawStrictEscapeEvent a start = ⋃ k, {C : ℕ → Choice |
      a < ‖SquareIce.euclideanEmbed (displacement start C k)‖} := by
    ext C
    simp only [rawStrictEscapeEvent, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hset]
  exact .iUnion fun k => measurableSet_lt measurable_const (measurable_rawDisplacementNorm start k)

/-- Strict escape implies closed-threshold first hitting. -/
theorem rawStrictEscapeEvent_subset_rawEscapeEvent (a : ℝ) (start : Lattice) :
    rawStrictEscapeEvent a start ⊆ rawEscapeEvent a start := by
  intro C hC
  rw [rawEscapeEvent_eq_iUnion]
  obtain ⟨k, hk⟩ := hC
  exact Set.mem_iUnion.2 ⟨k, ⟨k, le_rfl, hk.le⟩⟩

/-- Increasing the radius shrinks full-horizon closed escape. -/
theorem rawEscapeEvent_anti (start : Lattice) {a b : ℝ} (hab : a ≤ b) :
    rawEscapeEvent b start ⊆ rawEscapeEvent a start := by
  rw [rawEscapeEvent_eq_iUnion, rawEscapeEvent_eq_iUnion]
  intro C hC
  obtain ⟨n, k, hkn, hk⟩ := Set.mem_iUnion.1 hC
  exact Set.mem_iUnion.2 ⟨n, k, hkn, hab.trans hk⟩

/-- Increasing the radius also shrinks strict raw escape. -/
theorem rawStrictEscapeEvent_anti (start : Lattice) {a b : ℝ} (hab : a ≤ b) :
    rawStrictEscapeEvent b start ⊆ rawStrictEscapeEvent a start := by
  rintro C ⟨k, hk⟩
  exact ⟨k, hab.trans_lt hk⟩

/-- A finite real-time first exit is exactly a finite skeleton first exit.  No
claim is made that its finite value is below a prescribed observation time. -/
theorem rawFirstExitRealTime_lt_top_iff (a : ℝ) (start : Lattice)
    (z : QuenchedSpace) :
    rawFirstExitRealTime a start z < ⊤ ↔ rawFirstExit a start z.2 < ⊤ := by
  cases hk : rawFirstExit a start z.2 with
  | top => simp [hk]
  | coe k =>
      cases k with
      | zero => simp [hk]
      | succ n =>
          constructor
          · intro _
            exact WithTop.coe_lt_top _
          · intro _
            rw [rawFirstExitRealTime_of_succ a start z n hk]
            exact WithTop.coe_lt_top _

/-- Full-horizon escape on the actual clock/choice sample space. -/
def realizedRawEscapeEvent (a : ℝ) (start : Lattice) : Set QuenchedSpace :=
  {z | rawFirstExitRealTime a start z < ⊤}

/-- The full real-time event is the pullback of the raw full-horizon event. -/
theorem realizedRawEscapeEvent_eq_preimage (a : ℝ) (start : Lattice) :
    realizedRawEscapeEvent a start = Prod.snd ⁻¹' rawEscapeEvent a start := by
  ext z
  change
    rawFirstExitRealTime a start z < ⊤ ↔ rawFirstExit a start z.2 ≠ ⊤
  exact (rawFirstExitRealTime_lt_top_iff a start z).trans WithTop.lt_top_iff_ne_top

/-- The full real-time event is measurable for every radius, even though the
optional-time fibres in the baseline use a positive radius. -/
theorem measurableSet_realizedRawEscapeEvent (a : ℝ) (start : Lattice) :
    MeasurableSet (realizedRawEscapeEvent a start) := by
  rw [realizedRawEscapeEvent_eq_preimage]
  exact (measurableSet_rawEscapeEvent a start).preimage measurable_snd

/-- Observing a finite exit by some already specified time additionally requires
that time's realized count to reach the skeleton exit.  This is the remaining
clock/hitting input; it does not follow from the full-horizon event alone. -/
theorem realizedRawExitEvent_of_finite_exit {a : ℝ} (start : Lattice)
    {z : QuenchedSpace} {k : ℕ} (hk : rawFirstExit a start z.2 = (k : WithTop ℕ))
    {t : ℝ≥0} (hkt : k ≤ ClockBridge.realizedCount z.1 t) :
    z ∈ realizedRawExitEvent a start t := by
  exact ⟨k, hk, hkt⟩

/-- Finite-horizon raw-exit measures exhaust the full-horizon escape measure.
This is measure continuity, not a positive lower bound or finite-hitting proof. -/
theorem tendsto_measure_rawExitWithin_atTop (a : ℝ) (start : Lattice)
    (μ : Measure (ℕ → Choice)) :
    Filter.Tendsto (fun n => μ (rawExitWithin a start n)) Filter.atTop
      (𝓝 (μ (rawEscapeEvent a start))) := by
  have hm : Monotone (rawExitWithin a start) := fun _ _ h =>
    rawExitWithin_mono a start h
  simpa only [rawEscapeEvent_eq_iUnion, Function.comp_def] using
    (tendsto_measure_iUnion_atTop (μ := μ) hm)

/-- Escape probability is exactly the raw escape probability of the skeleton
marginal.  This identity leaves evaluation of that marginal completely open. -/
theorem measure_realizedRawEscapeEvent_eq_map (a : ℝ) (start : Lattice)
    (μ : Measure QuenchedSpace) :
    μ (realizedRawEscapeEvent a start) = (μ.map Prod.snd) (rawEscapeEvent a start) := by
  rw [Measure.map_apply measurable_snd (measurableSet_rawEscapeEvent a start),
    realizedRawEscapeEvent_eq_preimage]

/-- Almost-sure finite real-time hitting is exactly the corresponding explicit
skeleton-marginal finite-hitting hypothesis; it is not assumed here. -/
theorem ae_realizedRawEscapeEvent_iff_map (a : ℝ) (start : Lattice)
    (μ : Measure QuenchedSpace) :
    (∀ᵐ z ∂μ, z ∈ realizedRawEscapeEvent a start) ↔
      ∀ᵐ C ∂(μ.map Prod.snd), C ∈ rawEscapeEvent a start := by
  rw [realizedRawEscapeEvent_eq_preimage]
  exact (ae_map_iff measurable_snd.aemeasurable
    (measurableSet_rawEscapeEvent a start)).symm

end
end SquareIce.FullPlaneWalk.RawSpatialEscapeTopology
