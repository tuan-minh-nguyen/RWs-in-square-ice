import SquareIce.TorusLimit.HeightVariance
import SquareIce.TorusLimit.ZeroWinding

/-!
# Weak cluster points of zero-winding torus square-ice laws

The uniform measures here are conditional on the actual zero-winding sector,
not on a newly postulated sign or stationarity structure.  Their pushforwards
are translation- and reversal-invariant.  Compactness therefore yields a
stationary zero-winding torus cluster law.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

instance neZeroPositiveEven (k : ℕ) : NeZero (2 * (k + 1)) := ⟨by omega⟩

noncomputable instance zeroWindingPositiveEvenNonempty (k : ℕ) :
    Nonempty (ZeroWindingEnvironment (2 * (k + 1))) :=
  zeroWindingEnvironment_nonempty k

noncomputable instance zeroWindingFintype (n : ℕ) [NeZero n] :
    Fintype (ZeroWindingEnvironment n) := by
  classical
  exact Subtype.fintype _

instance zeroWindingMeasurableSpace (n : ℕ) [NeZero n] :
    MeasurableSpace (ZeroWindingEnvironment n) := ⊤

instance zeroWindingMeasurableSingletonClass (n : ℕ) [NeZero n] :
    MeasurableSingletonClass (ZeroWindingEnvironment n) := ⟨fun _ => trivial⟩

/-- The normalized uniform law on zero-winding torus configurations. -/
noncomputable def zeroWindingMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Measure (ZeroWindingEnvironment n) :=
  (PMF.uniformOfFintype _).toMeasure

instance zeroWindingMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    IsProbabilityMeasure (zeroWindingMeasure n) := by
  unfold zeroWindingMeasure
  infer_instance

/-- Translation as an equivalence of the zero-winding sector. -/
def zeroWindingTranslateEquiv (n : ℕ) [NeZero n] (z : Vertex n) :
    ZeroWindingEnvironment n ≃ ZeroWindingEnvironment n :=
  (translateEquiv n z).subtypeEquiv (fun ω => by
    constructor
    · exact zeroWinding_translate z ω
    · intro h
      have hb := zeroWinding_translate (-z) ((translateEquiv n z) ω) h
      simpa only [translateEquiv, AddAction.toPerm_apply, neg_vadd_vadd] using hb)

/-- Global reversal as an equivalence of the zero-winding sector. -/
def zeroWindingReverseEquiv (n : ℕ) [NeZero n] :
    ZeroWindingEnvironment n ≃ ZeroWindingEnvironment n where
  toFun ω := ⟨reverse ω.1, zeroWinding_reverse ω.1 ω.2⟩
  invFun ω := ⟨reverse ω.1, zeroWinding_reverse ω.1 ω.2⟩
  left_inv ω := by apply Subtype.ext; exact reverse_reverse ω.1
  right_inv ω := by apply Subtype.ext; exact reverse_reverse ω.1

/-- Uniform finite counting measure is invariant under every self-equivalence. -/
lemma uniformPmfMeasure_map_equiv {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (e : α ≃ α) :
    Measure.map e (PMF.uniformOfFintype α).toMeasure =
      (PMF.uniformOfFintype α).toMeasure := by
  classical
  ext s hs
  letI := Fintype.ofFinite s
  letI := Fintype.ofFinite (e ⁻¹' s)
  rw [Measure.map_apply Measurable.of_discrete hs]
  rw [PMF.toMeasure_uniformOfFintype_apply _ hs,
    PMF.toMeasure_uniformOfFintype_apply _ (hs.preimage Measurable.of_discrete)]
  have he : (e ⁻¹' s : Set α) ≃ s := e.subtypeEquiv (fun _ => Iff.rfl)
  rw [Fintype.card_congr he]

lemma zeroWindingMeasure_translate (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Vertex n) :
    Measure.map (zeroWindingTranslateEquiv n z) (zeroWindingMeasure n) =
      zeroWindingMeasure n :=
  uniformPmfMeasure_map_equiv (zeroWindingTranslateEquiv n z)

lemma zeroWindingMeasure_reverse (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map (zeroWindingReverseEquiv n) (zeroWindingMeasure n) =
      zeroWindingMeasure n :=
  uniformPmfMeasure_map_equiv (zeroWindingReverseEquiv n)

/-- The zero-winding torus law pushed forward to full-plane cylinder space. -/
noncomputable def zeroWindingFiniteVolumeMeasure (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Measure Environment :=
  Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
    (zeroWindingMeasure n)

lemma measurable_zeroWindingLift (n : ℕ) [NeZero n] :
    Measurable (fun ω : ZeroWindingEnvironment n => periodicLift ω.1) :=
  (measurable_periodicLift n).comp Measurable.of_discrete

instance zeroWindingFiniteVolumeMeasure_isProbability (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    IsProbabilityMeasure (zeroWindingFiniteVolumeMeasure n) :=
  Measure.isProbabilityMeasure_map (measurable_zeroWindingLift n).aemeasurable

lemma zeroWindingFiniteVolumeMeasure_translate (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (z : Lattice) :
    Measure.map (translate z) (zeroWindingFiniteVolumeMeasure n) =
      zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  rw [Measure.map_map (InfiniteVolume.measurable_translate z)
    (measurable_zeroWindingLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_translate]
  calc
    Measure.map (fun x => periodicLift (vertexMod n z +ᵥ x.1))
        (zeroWindingMeasure n) =
      Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
        (Measure.map (zeroWindingTranslateEquiv n (vertexMod n z))
          (zeroWindingMeasure n)) := by
      rw [Measure.map_map (measurable_zeroWindingLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [zeroWindingMeasure_translate]

lemma zeroWindingFiniteVolumeMeasure_reverse (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] :
    Measure.map SquareIce.reverse (zeroWindingFiniteVolumeMeasure n) =
      zeroWindingFiniteVolumeMeasure n := by
  unfold zeroWindingFiniteVolumeMeasure
  rw [Measure.map_map InfiniteVolume.measurable_reverse
    (measurable_zeroWindingLift n)]
  simp only [Function.comp_def]
  simp_rw [← periodicLift_reverse]
  calc
    Measure.map (fun x => periodicLift (reverse x.1)) (zeroWindingMeasure n) =
      Measure.map (fun ω : ZeroWindingEnvironment n => periodicLift ω.1)
        (Measure.map (zeroWindingReverseEquiv n) (zeroWindingMeasure n)) := by
      rw [Measure.map_map (measurable_zeroWindingLift n) Measurable.of_discrete]
      rfl
    _ = _ := by rw [zeroWindingMeasure_reverse]

/-- The uniform zero-winding law on the positive even torus of side
`2*(k+1)`. -/
noncomputable def zeroWindingProbability (k : ℕ) : ProbabilityMeasure Environment :=
  ⟨zeroWindingFiniteVolumeMeasure (2 * (k + 1)), inferInstance⟩

@[simp] lemma zeroWindingProbability_map_translate (k : ℕ) (z : Lattice) :
    (zeroWindingProbability k).map (continuous_translate z).measurable.aemeasurable =
      zeroWindingProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact zeroWindingFiniteVolumeMeasure_translate (2 * (k + 1)) z

@[simp] lemma zeroWindingProbability_map_reverse (k : ℕ) :
    (zeroWindingProbability k).map continuous_reverse.measurable.aemeasurable =
      zeroWindingProbability k := by
  apply ProbabilityMeasure.toMeasure_injective
  exact zeroWindingFiniteVolumeMeasure_reverse (2 * (k + 1))

/-- Positive even zero-winding torus laws have a weakly convergent
subsequence. -/
theorem exists_zeroWinding_cluster :
    ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π) := by
  exact SeqCompactSpace.tendsto_subseq zeroWindingProbability

/-- Translation invariance passes to every zero-winding torus cluster law. -/
theorem measurePreserving_translate_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (z : Lattice) :
    MeasurePreserving (translate z) (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_translate z, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (zeroWindingProbability ∘ φ) π hlim (continuous_translate z)
  have hm' : Tendsto (zeroWindingProbability ∘ φ) atTop
      (𝓝 (π.map (continuous_translate z).measurable.aemeasurable)) := by
    simpa only [Function.comp_def, zeroWindingProbability_map_translate] using hm
  have heq := tendsto_nhds_unique hm' hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- Reversal invariance passes to every zero-winding torus cluster law. -/
theorem measurePreserving_reverse_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) :
    MeasurePreserving SquareIce.reverse (π : Measure Environment) (π : Measure Environment) := by
  refine ⟨InfiniteVolume.measurable_reverse, ?_⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (zeroWindingProbability ∘ φ) π hlim continuous_reverse
  have hm' : Tendsto (zeroWindingProbability ∘ φ) atTop
      (𝓝 (π.map continuous_reverse.measurable.aemeasurable)) := by
    simpa only [Function.comp_def, zeroWindingProbability_map_reverse] using hm
  have heq := tendsto_nhds_unique hm' hlim
  exact congrArg ProbabilityMeasure.toMeasure heq

/-- A zero-winding torus cluster point as a realized stationary model. -/
noncomputable def stationaryModelOfZeroWindingCluster
    (π : ProbabilityMeasure Environment) (φ : ℕ → ℕ)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) : StationaryModel where
  π := (π : Measure Environment)
  probability := inferInstance
  stationary z := measurePreserving_translate_of_zeroWinding_cluster hlim z

/-- Existence of a stationary, reversal-invariant weak cluster point of the
actual zero-winding uniform torus laws. -/
theorem exists_stationary_reversal_invariant_zeroWinding_cluster :
    ∃ D : StationaryModel, ∃ π : ProbabilityMeasure Environment, ∃ φ : ℕ → ℕ,
      D.π = (π : Measure Environment) ∧ StrictMono φ ∧
      Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π) ∧
      MeasurePreserving SquareIce.reverse D.π D.π := by
  obtain ⟨π, φ, hφ, hlim⟩ := exists_zeroWinding_cluster
  let D := stationaryModelOfZeroWindingCluster π φ hlim
  refine ⟨D, π, φ, rfl, hφ, hlim, ?_⟩
  exact measurePreserving_reverse_of_zeroWinding_cluster hlim

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- Height-difference second moment under the actual positive even
zero-winding uniform torus law. -/
noncomputable def zeroWindingHeightSecondMoment (k : ℕ) (x y : Lattice) : ℝ :=
  heightSecondMoment (zeroWindingProbability k : Measure Environment) x y

/-- Weak cluster convergence identifies every fixed zero-winding torus height
second moment. -/
theorem tendsto_zeroWindingHeightSecondMoment
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π)) (x y : Lattice) :
    Tendsto (fun k => zeroWindingHeightSecondMoment (φ k) x y) atTop
      (𝓝 (heightSecondMoment (π : Measure Environment) x y)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (heightSecondObservable x y)
  simpa only [Function.comp_def, zeroWindingHeightSecondMoment, heightSecondMoment,
    heightSecondObservable_apply] using h

/-- DCHLRR-shaped eventual bounds pass unchanged from the zero-winding torus
sequence to any of its weak cluster points. -/
theorem zeroWinding_heightSecondMoment_bounds_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (x y : Lattice) (A B : ℝ)
    (hA : ∀ᶠ k in atTop, A ≤ zeroWindingHeightSecondMoment k x y)
    (hB : ∀ᶠ k in atTop, zeroWindingHeightSecondMoment k x y ≤ B) :
    A ≤ heightSecondMoment (π : Measure Environment) x y ∧
      heightSecondMoment (π : Measure Environment) x y ≤ B := by
  have ht := tendsto_zeroWindingHeightSecondMoment hlim x y
  exact ⟨ge_of_tendsto ht (hφ.tendsto_atTop.eventually hA),
    le_of_tendsto ht (hφ.tendsto_atTop.eventually hB)⟩

/-- Exact logarithmic-variance reduction for the zero-winding torus sequence.
The only remaining analytic ingredient is the eventual finite-volume bound. -/
theorem zeroWinding_log_height_variance_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (C : ℝ)
    (hbounds : ∀ x y : Lattice, ∀ᶠ k in atTop,
      C⁻¹ * logL1Distance x y ≤ zeroWindingHeightSecondMoment k x y ∧
        zeroWindingHeightSecondMoment k x y ≤ C * logL1Distance x y) :
    ∀ x y : Lattice,
      C⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
        heightSecondMoment (π : Measure Environment) x y ≤ C * logL1Distance x y := by
  intro x y
  exact zeroWinding_heightSecondMoment_bounds_of_cluster hφ hlim x y _ _
    ((hbounds x y).mono (fun k hk => hk.1))
    ((hbounds x y).mono (fun k hk => hk.2))

end
end SquareIce.TorusLimit
