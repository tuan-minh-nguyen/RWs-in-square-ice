import SquareIce.Probability.TiledCorrectorQbrackFourCell
import SquareIce.Probability.FullPlaneIncrementStationarity

/-!
# Time occupation of the actual tiled corrector bracket

The augmented skeleton translates the square-ice environment and its independent grid offset
by the actual walk position.  It has its natural discrete filtration.  Subordinating that
skeleton by the pre-existing independent rate-two Poisson clock gives the fixed-time quenched
law used below.  We prove exact annealed stationarity and hence a real-time integrated
occupation identity for bounded complex observables.

The specialization to `tiledPredictableBracketDensity` turns the accepted four-cell one-step
identity into the corresponding time-integrated expectation of the local residual energy and
cell bracket error.  This is an annealed expected occupation identity.  It is not a pathwise
predictable-bracket construction, a continuous-time martingale or FCLT theorem, `qbrsum`, or a
proof of `qip`/`thm:main`.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace SquareIce.InfiniteVolume.StationaryCellTrial

open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open SquareIce.FullPlaneWalk

noncomputable section

local instance timeBracketNeZeroM (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance timeBracketNeZeroN (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩

local instance timeBracketOffsetProbability (U : Rect) :
    IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- Translation as a measurable function of both a countable lattice vector and an environment. -/
lemma measurable_translate_uncurry :
    Measurable (fun q : Environment × Lattice => translate q.2 q.1) :=
  measurable_from_prod_countable_left (fun z => measurable_translate z)

/-- Joint translation is measurable jointly in the initial augmented environment and lattice vector. -/
lemma measurable_jointTranslate_uncurry (U : Rect) :
    Measurable (fun q : (Environment × GridOffset U) × Lattice =>
      jointTranslate U q.2 q.1) := by
  apply Measurable.prodMk
  · exact measurable_translate_uncurry.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  · exact (measurable_snd.comp measurable_fst).sub
      ((measurable_of_countable (offsetCast U)).comp measurable_snd)

/-- The actual environment/offset state after `k` outgoing square-ice choices. -/
def tiledSkeletonState (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (C : ℕ → Choice) (k : ℕ) : Environment × GridOffset U :=
  jointTranslate U (walkState start C k) a

/-- The same state as a discrete-time process on choice space. -/
def tiledSkeletonProcess (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) : ℕ → (ℕ → Choice) → Environment × GridOffset U :=
  fun k C => tiledSkeletonState U a start C k

lemma measurable_tiledSkeletonState_uncurry (U : Rect) (start : Lattice) (k : ℕ) :
    Measurable (Function.uncurry fun (a : Environment × GridOffset U) (C : ℕ → Choice) =>
      tiledSkeletonState U a start C k) := by
  exact (measurable_jointTranslate_uncurry U).comp
    (measurable_fst.prodMk ((measurable_walkState start k).comp measurable_snd))

lemma measurable_tiledSkeletonProcess_at (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    Measurable (tiledSkeletonProcess U a start k) := by
  exact (measurable_tiledSkeletonState_uncurry U start k).comp
    (measurable_const.prodMk measurable_id)

/-- The literal lattice-position process of the outgoing-edge skeleton. -/
def tiledWalkPositionProcess (start : Lattice) : ℕ → (ℕ → Choice) → Lattice :=
  fun k C => walkState start C k

/-- The natural filtration of the actual lattice positions.  Successive positions determine
successive choices, so this is a filtration of the realized skeleton, not a surrogate process. -/
def tiledSkeletonFiltration (start : Lattice) :
    @Filtration (ℕ → Choice) ℕ _ (inferInstance : MeasurableSpace (ℕ → Choice)) :=
  Filtration.natural (β := fun _ => Lattice) (tiledWalkPositionProcess start)
    (fun k => (measurable_walkState start k).stronglyMeasurable)

/-- The augmented state is adapted to the genuine position filtration. -/
theorem adapted_tiledSkeletonProcess (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) :
    Adapted (tiledSkeletonFiltration start) (tiledSkeletonProcess U a start) := by
  have hp : StronglyAdapted (tiledSkeletonFiltration start) (tiledWalkPositionProcess start) :=
    Filtration.stronglyAdapted_natural _
  intro k
  exact (measurable_of_countable (fun z : Lattice => jointTranslate U z a)).comp
    (hp k).measurable

/-- State after the independently subordinated rate-two clock has produced `q.1` jumps. -/
def tiledClockSkeletonState (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (q : ℕ × (ℕ → Choice)) : Environment × GridOffset U :=
  tiledSkeletonState U a start q.2 q.1

lemma measurable_tiledClockSkeletonState_uncurry (U : Rect) (start : Lattice) :
    Measurable (Function.uncurry fun (a : Environment × GridOffset U)
      (q : ℕ × (ℕ → Choice)) => tiledClockSkeletonState U a start q) := by
  exact (measurable_jointTranslate_uncurry U).comp
    (measurable_fst.prodMk ((measurable_subordinatedState start).comp measurable_snd))

/-- The original independent rate-two clock and outgoing skeleton, as a measurable kernel. -/
noncomputable def tiledClockSkeletonKernel (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    Kernel Environment (ℕ × (ℕ → Choice)) :=
  (Kernel.const Environment (ProbabilityTheory.poissonMeasure (clockRate t ht))) ×ₖ (skeletonKernel start)

instance tiledClockSkeletonKernel_isMarkov (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    IsMarkovKernel (tiledClockSkeletonKernel start t ht) := by
  rw [tiledClockSkeletonKernel]
  infer_instance

lemma tiledClockSkeletonKernel_apply (start : Lattice) (t : ℝ) (ht : 0 ≤ t)
    (ω : Environment) :
    tiledClockSkeletonKernel start t ht ω = jointClockSkeletonLaw ω start t ht := by
  rw [tiledClockSkeletonKernel, Kernel.prod_apply]
  rfl

/-- Fixed-time quenched law of the actual augmented state. -/
noncomputable def tiledTimeStateLaw (U : Rect) (a : Environment × GridOffset U)
    (start : Lattice) (t : ℝ) (ht : 0 ≤ t) : Measure (Environment × GridOffset U) :=
  (jointClockSkeletonLaw a.1 start t ht).map
    (fun q => tiledClockSkeletonState U a start q)

instance tiledTimeStateLaw_isProbability (U : Rect)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    IsProbabilityMeasure (tiledTimeStateLaw U a start t ht) :=
  Measure.isProbabilityMeasure_map
    ((measurable_tiledClockSkeletonState_uncurry U start).comp
      (measurable_const.prodMk measurable_id)).aemeasurable

/-- Quenched expectation at a finite skeleton time. -/
def tiledSkeletonExpectation (U : Rect) (Φ : Environment × GridOffset U → ℂ)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) : ℂ :=
  ∫ C, Φ (tiledSkeletonState U a start C k) ∂skeletonLaw a.1 start

/-- Quenched expectation for the actual independent-clock time law. -/
def tiledTimeExpectation (U : Rect) (Φ : Environment × GridOffset U → ℂ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) : ℂ :=
  ∫ q, Φ (tiledClockSkeletonState U a start q) ∂jointClockSkeletonLaw a.1 start t ht

lemma integral_tiledTimeStateLaw (U : Rect) (Φ : Environment × GridOffset U → ℂ)
    (hΦ : Measurable Φ) (a : Environment × GridOffset U) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ b, Φ b ∂tiledTimeStateLaw U a start t ht) =
      tiledTimeExpectation U Φ a start t ht := by
  have hm : Measurable (fun q : ℕ × (ℕ → Choice) =>
      tiledClockSkeletonState U a start q) :=
    (measurable_tiledClockSkeletonState_uncurry U start).comp
      (measurable_const.prodMk measurable_id)
  rw [tiledTimeStateLaw, integral_map hm.aemeasurable hΦ.aestronglyMeasurable]
  rfl

lemma measurable_tiledSkeletonExpectation (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ) (start : Lattice) (k : ℕ) :
    Measurable (fun a => tiledSkeletonExpectation U Φ a start k) := by
  have h : StronglyMeasurable (Function.uncurry fun a C =>
      Φ (tiledSkeletonState U a start C k)) :=
    (hΦ.comp (measurable_tiledSkeletonState_uncurry U start k)).stronglyMeasurable
  have hi := h.integral_kernel_prod_right
    (κ := Kernel.prodMkRight (GridOffset U) (skeletonKernel start))
  exact hi.measurable

lemma measurable_tiledTimeExpectation (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    Measurable (fun a => tiledTimeExpectation U Φ a start t ht) := by
  have h : StronglyMeasurable (Function.uncurry fun a q =>
      Φ (tiledClockSkeletonState U a start q)) :=
    (hΦ.comp (measurable_tiledClockSkeletonState_uncurry U start)).stronglyMeasurable
  have hi := h.integral_kernel_prod_right
    (κ := Kernel.prodMkRight (GridOffset U) (tiledClockSkeletonKernel start t ht))
  simpa only [tiledTimeExpectation, Kernel.prodMkRight_apply,
    tiledClockSkeletonKernel_apply] using hi.measurable

lemma norm_tiledSkeletonExpectation_le (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (k : ℕ) :
    ‖tiledSkeletonExpectation U Φ a start k‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const
    (μ := skeletonLaw a.1 start) (C := B)
    (ae_of_all _ (fun C => hB (tiledSkeletonState U a start C k)))
  simpa [tiledSkeletonExpectation] using h

lemma norm_tiledTimeExpectation_le (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    ‖tiledTimeExpectation U Φ a start t ht‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const
    (μ := jointClockSkeletonLaw a.1 start t ht) (C := B)
    (ae_of_all _ (fun q => hB (tiledClockSkeletonState U a start q)))
  simpa [tiledTimeExpectation] using h

lemma integrable_tiledSkeletonExpectation (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) (k : ℕ) :
    Integrable (fun a => tiledSkeletonExpectation U Φ a start k) (jointLaw D U) :=
  Integrable.of_bound (measurable_tiledSkeletonExpectation U Φ hΦ start k).aestronglyMeasurable
    B (ae_of_all _ (fun a => norm_tiledSkeletonExpectation_le U Φ hB a start k))

lemma integrable_tiledTimeExpectation (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun a => tiledTimeExpectation U Φ a start t ht) (jointLaw D U) :=
  Integrable.of_bound (measurable_tiledTimeExpectation U Φ hΦ start t ht).aestronglyMeasurable
    B (ae_of_all _ (fun a => norm_tiledTimeExpectation_le U Φ hB a start t ht))

/-- The offset fibre average of a joint observable. -/
def tiledOffsetMarginal (U : Rect) (Φ : Environment × GridOffset U → ℂ) :
    Environment → ℂ :=
  fun ω => ∫ θ, Φ (ω, θ) ∂offsetLaw U

lemma measurable_tiledOffsetMarginal (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ) :
    Measurable (tiledOffsetMarginal U Φ) := by
  have h : StronglyMeasurable (Function.uncurry fun ω θ => Φ (ω, θ)) :=
    hΦ.stronglyMeasurable
  have hi := h.integral_kernel_prod_right
    (κ := Kernel.const Environment (offsetLaw U))
  exact hi.measurable

lemma norm_tiledOffsetMarginal_le (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B)
    (ω : Environment) :
    ‖tiledOffsetMarginal U Φ ω‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := offsetLaw U) (C := B)
    (ae_of_all _ (fun θ => hB (ω, θ)))
  simpa [tiledOffsetMarginal] using h

lemma integrable_tiledOffsetMarginal (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) :
    Integrable (tiledOffsetMarginal U Φ) D.π :=
  Integrable.of_bound (measurable_tiledOffsetMarginal U Φ hΦ).aestronglyMeasurable B
    (ae_of_all _ (norm_tiledOffsetMarginal_le U Φ hB))

lemma integral_jointTranslate_offset (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (z : Lattice) (ω : Environment) :
    (∫ θ, Φ (jointTranslate U z (ω, θ)) ∂offsetLaw U) =
      tiledOffsetMarginal U Φ (translate z ω) := by
  let e : GridOffset U ≃ᵐ GridOffset U :=
    { toFun := fun θ => θ - offsetCast U z
      invFun := fun θ => θ + offsetCast U z
      left_inv := fun θ => by simp [sub_eq_add_neg, add_comm, add_left_comm]
      right_inv := fun θ => by simp [sub_eq_add_neg, add_assoc]
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  have he : MeasurePreserving e (offsetLaw U) (offsetLaw U) := by
    exact measurePreserving_offset_sub U (offsetCast U z)
  have h := he.integral_comp' (fun θ => Φ (translate z ω, θ))
  change (∫ θ, Φ (translate z ω, θ - offsetCast U z) ∂offsetLaw U) =
    tiledOffsetMarginal U Φ (translate z ω) at h
  exact h

/-- Fubini and uniform-offset invariance, simultaneously for any fixed jump-count law. -/
lemma integral_offset_integral_jointTranslate {ι : Type*} [MeasurableSpace ι]
    (U : Rect) (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (μ : Measure ι) [IsProbabilityMeasure μ]
    (z : ι → Lattice) (hz : Measurable z) (ω : Environment) :
    (∫ θ, ∫ j, Φ (jointTranslate U (z j) (ω, θ)) ∂μ ∂offsetLaw U) =
      ∫ j, tiledOffsetMarginal U Φ (translate (z j) ω) ∂μ := by
  let f : GridOffset U → ι → ℂ := fun θ j => Φ (jointTranslate U (z j) (ω, θ))
  have hf : Measurable (Function.uncurry f) := by
    apply hΦ.comp
    exact (measurable_jointTranslate_uncurry U).comp
      (((measurable_const.prodMk measurable_fst).prodMk (hz.comp measurable_snd)))
  have hfi : Integrable (Function.uncurry f) ((offsetLaw U).prod μ) :=
    Integrable.of_bound hf.aestronglyMeasurable B
      (ae_of_all _ (fun q => hB (jointTranslate U (z q.2) (ω, q.1))))
  calc
    (∫ θ, ∫ j, Φ (jointTranslate U (z j) (ω, θ)) ∂μ ∂offsetLaw U) =
        ∫ j, ∫ θ, Φ (jointTranslate U (z j) (ω, θ)) ∂offsetLaw U ∂μ :=
      integral_integral_swap hfi
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun j => integral_jointTranslate_offset U Φ (z j) ω)


lemma integral_offset_tiledSkeletonExpectation (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (ω : Environment) (start : Lattice) (k : ℕ) :
    (∫ θ, tiledSkeletonExpectation U Φ (ω, θ) start k ∂offsetLaw U) =
      ∫ C, tiledOffsetMarginal U Φ (environmentSeen ω start C k) ∂skeletonLaw ω start := by
  simpa only [tiledSkeletonExpectation, tiledSkeletonState, environmentSeen] using
    integral_offset_integral_jointTranslate U Φ hΦ hB (skeletonLaw ω start)
      (fun C => walkState start C k) (measurable_walkState start k) ω

/-- Annealed stationarity at every literal skeleton time, with the independent offset included. -/
theorem annealed_tiledSkeletonExpectation_stationarity (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) (k : ℕ) :
    (∫ a, tiledSkeletonExpectation U Φ a start k ∂jointLaw D U) =
      ∫ a, Φ a ∂jointLaw D U := by
  have hi := integrable_tiledSkeletonExpectation D U Φ hΦ hB start k
  have hΦi : Integrable Φ (jointLaw D U) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  calc
    (∫ a, tiledSkeletonExpectation U Φ a start k ∂jointLaw D U) =
        ∫ ω, ∫ θ, tiledSkeletonExpectation U Φ (ω, θ) start k ∂offsetLaw U ∂D.π := by
      exact integral_prod _ hi
    _ = ∫ ω, (∫ C, tiledOffsetMarginal U Φ (environmentSeen ω start C k)
        ∂skeletonLaw ω start) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => integral_offset_tiledSkeletonExpectation U Φ hΦ hB ω start k)
    _ = ∫ ω, tiledOffsetMarginal U Φ ω ∂D.π :=
      annealed_fullPlaneEnvironment_stationarity D start k
        (measurable_tiledOffsetMarginal U Φ hΦ) (norm_tiledOffsetMarginal_le U Φ hB)
    _ = ∫ a, Φ a ∂jointLaw D U := by
      rw [jointLaw, integral_prod Φ hΦi]
      rfl

lemma integral_offset_tiledTimeExpectation (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (ω : Environment) (start : Lattice)
    (t : ℝ) (ht : 0 ≤ t) :
    (∫ θ, tiledTimeExpectation U Φ (ω, θ) start t ht ∂offsetLaw U) =
      ∫ η, tiledOffsetMarginal U Φ η ∂timeEnvironmentLaw ω start t ht := by
  calc
    (∫ θ, tiledTimeExpectation U Φ (ω, θ) start t ht ∂offsetLaw U) =
        ∫ q, tiledOffsetMarginal U Φ (environmentSeen ω start q.2 q.1)
          ∂jointClockSkeletonLaw ω start t ht := by
      simpa only [tiledTimeExpectation, tiledClockSkeletonState, tiledSkeletonState,
        environmentSeen] using
        integral_offset_integral_jointTranslate U Φ hΦ hB
          (jointClockSkeletonLaw ω start t ht)
          (fun q => walkState start q.2 q.1) (measurable_subordinatedState start) ω
    _ = ∫ η, tiledOffsetMarginal U Φ η ∂timeEnvironmentLaw ω start t ht := by
      rw [timeEnvironmentLaw, integral_map
        (measurable_subordinatedEnvironment ω start).aemeasurable
        (measurable_tiledOffsetMarginal U Φ hΦ).aestronglyMeasurable]

/-- Annealed stationarity of the actual independent-clock augmented time law. -/
theorem annealed_tiledTimeExpectation_stationarity (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) (t : ℝ) (ht : 0 ≤ t) :
    (∫ a, tiledTimeExpectation U Φ a start t ht ∂jointLaw D U) =
      ∫ a, Φ a ∂jointLaw D U := by
  have hi := integrable_tiledTimeExpectation D U Φ hΦ hB start t ht
  have hΦi : Integrable Φ (jointLaw D U) :=
    Integrable.of_bound hΦ.aestronglyMeasurable B (ae_of_all _ hB)
  calc
    (∫ a, tiledTimeExpectation U Φ a start t ht ∂jointLaw D U) =
        ∫ ω, ∫ θ, tiledTimeExpectation U Φ (ω, θ) start t ht ∂offsetLaw U ∂D.π := by
      exact integral_prod _ hi
    _ = ∫ ω, (∫ η, tiledOffsetMarginal U Φ η ∂timeEnvironmentLaw ω start t ht) ∂D.π := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => integral_offset_tiledTimeExpectation U Φ hΦ hB ω start t ht)
    _ = ∫ ω, tiledOffsetMarginal U Φ ω ∂D.π :=
      annealed_timeEnvironmentLaw_stationarity D start ht
        (measurable_tiledOffsetMarginal U Φ hΦ) (norm_tiledOffsetMarginal_le U Φ hB)
    _ = ∫ a, Φ a ∂jointLaw D U := by
      rw [jointLaw, integral_prod Φ hΦi]
      rfl

/-- All-real-time extension using the project's existing nonnegative time cutoff. -/
def tiledTimeCutExpectation (U : Rect) (Φ : Environment × GridOffset U → ℂ)
    (a : Environment × GridOffset U) (start : Lattice) (t : ℝ) : ℂ :=
  tiledTimeExpectation U Φ a start (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)

/-- Expected occupation over the genuine continuous-time parameter. -/
def tiledAnnealedOccupation (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (start : Lattice) (T : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..T,
    ∫ a, tiledTimeCutExpectation U Φ a start t ∂jointLaw D U

/-- **Exact time-integrated annealed occupation.**  Stationarity converts the entire time
integral to `T` times the stationary expectation, with no asymptotic or quenched assertion. -/
theorem tiledAnnealedOccupation_eq (D : StationaryModel) (U : Rect)
    (Φ : Environment × GridOffset U → ℂ) (hΦ : Measurable Φ)
    {B : ℝ} (hB : ∀ a, ‖Φ a‖ ≤ B) (start : Lattice) (T : ℝ) :
    tiledAnnealedOccupation D U Φ start T = T • (∫ a, Φ a ∂jointLaw D U) := by
  unfold tiledAnnealedOccupation tiledTimeCutExpectation
  calc
    (∫ t in (0 : ℝ)..T,
        ∫ a, tiledTimeExpectation U Φ a start (TorusWalk.timeCut t)
          (TorusWalk.timeCut_nonneg t) ∂jointLaw D U) =
        ∫ _t in (0 : ℝ)..T, ∫ a, Φ a ∂jointLaw D U := by
      apply intervalIntegral.integral_congr
      intro t _ht
      exact annealed_tiledTimeExpectation_stationarity D U Φ hΦ hB start
        (TorusWalk.timeCut t) (TorusWalk.timeCut_nonneg t)
    _ = T • (∫ a, Φ a ∂jointLaw D U) := by
      rw [intervalIntegral.integral_const]
      simp


lemma measurable_tiledMinimizingValue_apply (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    Measurable (fun a => tiledMinimizingValue G U ν hν P i a x) := by
  exact (tiledMinimizingJointField G U ν hν P i).data.measurable_comp (fun H => H x)

lemma exists_tiledMinimizingValue_bound (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) (i : Axis) (x : Lattice) :
    ∃ B : ℝ, ∀ a, ‖tiledMinimizingValue G U ν hν P i a x‖ ≤ B := by
  exact (tiledMinimizingJointField G U ν hν P i).data.bound_comp (fun H => H x)

lemma measurable_tiledPredictableBracketDensity (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (fun a => tiledPredictableBracketDensity G U ν hν P a 0) := by
  unfold tiledPredictableBracketDensity
  apply Finset.measurable_sum
  intro i _hi
  have hf : Measurable (fun a => currentForwardRate a.1 0 i *
      (tiledMinimizingValue G U ν hν P i a 0) ^ 2) :=
    ((measurable_currentForwardRate 0 i).comp measurable_fst).mul
      ((measurable_tiledMinimizingValue_apply G U ν hν P i 0).pow_const (2 : ℕ))
  have hb : Measurable (fun a => currentBackwardRate a.1 0 i *
      (tiledMinimizingValue G U ν hν P i a (0 - step i)) ^ 2) :=
    ((measurable_currentBackwardRate 0 i).comp measurable_fst).mul
      ((measurable_tiledMinimizingValue_apply G U ν hν P i (0 - step i)).pow_const (2 : ℕ))
  exact hf.add hb

/-- A finite-range, mass-independent bound for the literal rate-two bracket density. -/
lemma exists_tiledPredictableBracketDensity_bound (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ, ∀ a, ‖tiledPredictableBracketDensity G U ν hν P a 0‖ ≤ B := by
  let A : Axis → Lattice → ℝ := fun i x =>
    Classical.choose (exists_tiledMinimizingValue_bound G U ν hν P i x)
  have hA (i : Axis) (x : Lattice) (a : Environment × GridOffset U) :
      ‖tiledMinimizingValue G U ν hν P i a x‖ ≤ A i x :=
    Classical.choose_spec (exists_tiledMinimizingValue_bound G U ν hν P i x) a
  let B : ℝ := ∑ i : Axis, ((A i 0) ^ 2 + (A i (0 - step i)) ^ 2)
  have hsquare {y C : ℝ} (hy : ‖y‖ ≤ C) : y ^ 2 ≤ C ^ 2 := by
    have hC : 0 ≤ C := (norm_nonneg y).trans hy
    have hya : |y| ≤ C := by simpa only [Real.norm_eq_abs] using hy
    have hs := (sq_le_sq₀ (abs_nonneg y) hC).2 hya
    simpa only [sq_abs] using hs
  refine ⟨B, fun a => ?_⟩
  rw [Real.norm_of_nonneg (tiledPredictableBracketDensity_nonneg G U ν hν P a 0)]
  change _ ≤ ∑ i : Axis, ((A i 0) ^ 2 + (A i (0 - step i)) ^ 2)
  unfold tiledPredictableBracketDensity
  apply Finset.sum_le_sum
  intro i _hi
  have hfRate : currentForwardRate a.1 0 i ≤ 1 := by
    simpa only [currentRate] using currentRate_le_one a.1 0 (i, true)
  have hf : currentForwardRate a.1 0 i *
      (tiledMinimizingValue G U ν hν P i a 0) ^ 2 ≤ (A i 0) ^ 2 := by
    calc
      _ ≤ 1 * (tiledMinimizingValue G U ν hν P i a 0) ^ 2 :=
        mul_le_mul_of_nonneg_right hfRate (sq_nonneg _)
      _ = (tiledMinimizingValue G U ν hν P i a 0) ^ 2 := one_mul _
      _ ≤ (A i 0) ^ 2 := hsquare (hA i 0 a)
  have hbRate : currentBackwardRate a.1 0 i ≤ 1 := by
    simpa only [currentRate] using currentRate_le_one a.1 0 (i, false)
  have hb : currentBackwardRate a.1 0 i *
      (tiledMinimizingValue G U ν hν P i a (0 - step i)) ^ 2 ≤
        (A i (0 - step i)) ^ 2 := by
    calc
      _ ≤ 1 * (tiledMinimizingValue G U ν hν P i a (0 - step i)) ^ 2 :=
        mul_le_mul_of_nonneg_right hbRate (sq_nonneg _)
      _ = (tiledMinimizingValue G U ν hν P i a (0 - step i)) ^ 2 := one_mul _
      _ ≤ (A i (0 - step i)) ^ 2 := hsquare (hA i (0 - step i) a)
  exact add_le_add hf hb

/-- The actual bracket density as a bounded complex observable on augmented space. -/
def tiledBracketComplex (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) : Environment × GridOffset U → ℂ :=
  fun a => (tiledPredictableBracketDensity G U ν hν P a 0 : ℂ)

lemma measurable_tiledBracketComplex (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    Measurable (tiledBracketComplex G U ν hν P) :=
  Complex.measurable_ofReal.comp (measurable_tiledPredictableBracketDensity G U ν hν P)

lemma exists_tiledBracketComplex_bound (G : FiniteRangeFaceField)
    (U : Rect) (ν : ℝ) (hν : 0 < ν) (P : Datum2) :
    ∃ B : ℝ, ∀ a, ‖tiledBracketComplex G U ν hν P a‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_tiledPredictableBracketDensity_bound G U ν hν P
  exact ⟨B, fun a => by simpa only [tiledBracketComplex, Complex.norm_real] using hB a⟩

/-- **Time-integrated actual corrector bracket.**  The literal outgoing-rate bracket density,
at the same rate-two normalization as `qbrack`, has annealed expected time occupation equal to
`T` times the local residual energy plus twice the cell error. -/
theorem tiledAnnealedOccupation_bracket_eq_residual_add_error
    (D : StationaryModel) (G : FiniteRangeFaceField) (U : Rect)
    (ν : ℝ) (hν : 0 < ν) (P : Datum2) (T : ℝ) :
    tiledAnnealedOccupation D U (tiledBracketComplex G U ν hν P) 0 T =
      T • (((∫ a, ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2
          ∂jointLaw D U : ℝ) : ℂ) +
        (2 : ℂ) * ((∫ a, cellBracketError
          (localGradient U ν hν (fieldCellFaceData G U a 0) P)
          (localResidual U ν hν (fieldCellFaceData G U a 0) P)
          ∂jointLaw D U : ℝ) : ℂ)) := by
  obtain ⟨B, hB⟩ := exists_tiledBracketComplex_bound G U ν hν P
  rw [tiledAnnealedOccupation_eq D U (tiledBracketComplex G U ν hν P)
    (measurable_tiledBracketComplex G U ν hν P) hB 0 T]
  congr 1
  let R : ℝ := ∫ a, ‖localResidual U ν hν (fieldCellFaceData G U a 0) P‖ ^ 2 ∂jointLaw D U
  let E : ℝ := ∫ a, cellBracketError
    (localGradient U ν hν (fieldCellFaceData G U a 0) P)
    (localResidual U ν hν (fieldCellFaceData G U a 0) P) ∂jointLaw D U
  have hfour : (∫ a, tiledPredictableBracketDensity G U ν hν P a 0 ∂jointLaw D U) = R + 2 * E := by
    exact integral_tiledPredictableBracketDensity_eq_residual_add_error D G U ν hν P
  calc
    (∫ a, tiledBracketComplex G U ν hν P a ∂jointLaw D U) =
        ((∫ a, tiledPredictableBracketDensity G U ν hν P a 0 ∂jointLaw D U : ℝ) : ℂ) :=
      integral_ofReal
    _ = ((R + 2 * E : ℝ) : ℂ) := congrArg (fun r : ℝ => (r : ℂ)) hfour
    _ = (R : ℂ) + (2 : ℂ) * (E : ℂ) := by push_cast; ring

end

end SquareIce.InfiniteVolume.StationaryCellTrial
