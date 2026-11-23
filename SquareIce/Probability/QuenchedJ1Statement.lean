import SquareIce.Probability.ActualTiledCorrectorQjump
import SquareIce.Probability.IndependentClockSkeleton
import SquareIce.Probability.FullPlaneCovarianceMoments
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Bounded-horizon Skorokhod paths and the faithful square-ice QIP target

The path topology in this file is the `J₁` topology, defined by infimizing
combined time-change and path distortion over all increasing homeomorphisms of
a bounded time interval.  Truncating every distortion at one changes neither
the topology nor the time changes needed for local convergence.  The extended
nonnegative reals make the suprema and infima unconditional.

The later probability definitions use convergence of *whole paths on every
bounded horizon*, not convergence of finite-dimensional marginals.  Since a
standard Brownian path is continuous at every deterministic endpoint, this is
the usual bounded-horizon characterization of local `J₁` convergence on
`D([0,∞), ℝ²)`.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The real interval `[0,T]`, with `T` recorded as a nonnegative real. -/
abbrev Horizon (T : ℝ≥0) := Set.Icc (0 : ℝ) (T : ℝ)

/-- Càdlàg functions on one bounded horizon. -/
def CadlagInterval (T : ℝ≥0) (E : Type*) [TopologicalSpace E] :=
  {x : Horizon T → E //
    (∀ t, ContinuousWithinAt x (Set.Ioi t) t) ∧
    (∀ t, ∃ l, Tendsto x (𝓝[<] t) (𝓝 l))}

instance (T : ℝ≥0) (E : Type*) [TopologicalSpace E] :
    CoeFun (CadlagInterval T E) (fun _ => Horizon T → E) where
  coe x := x.1

@[simp] lemma CadlagInterval_apply {T : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : CadlagInterval T E) (t : Horizon T) : x t = x.1 t := rfl

/-- An increasing homeomorphism of the time interval. -/
abbrev TimeChange (T : ℝ≥0) := Horizon T ≃o Horizon T

/-- Distances truncated at one. -/
def boundedEDist {α : Type*} [PseudoEMetricSpace α] (x y : α) : ℝ≥0∞ :=
  min 1 (edist x y)

@[simp] lemma boundedEDist_self {α : Type*} [PseudoEMetricSpace α] (x : α) :
    boundedEDist x x = 0 := by simp [boundedEDist]

lemma boundedEDist_comm {α : Type*} [PseudoEMetricSpace α] (x y : α) :
    boundedEDist x y = boundedEDist y x := by
  simp only [boundedEDist, edist_comm]

lemma boundedEDist_le_one {α : Type*} [PseudoEMetricSpace α] (x y : α) :
    boundedEDist x y ≤ 1 := min_le_left _ _

lemma boundedEDist_triangle {α : Type*} [PseudoEMetricSpace α] (x y z : α) :
    boundedEDist x z ≤ boundedEDist x y + boundedEDist y z := by
  by_cases hxy : 1 ≤ edist x y
  · calc
      boundedEDist x z ≤ 1 := boundedEDist_le_one _ _
      _ ≤ boundedEDist x y + boundedEDist y z := by
        simp [boundedEDist, min_eq_left hxy]
  · by_cases hyz : 1 ≤ edist y z
    · calc
        boundedEDist x z ≤ 1 := boundedEDist_le_one _ _
        _ ≤ boundedEDist x y + boundedEDist y z := by
          simp [boundedEDist, min_eq_left hyz]
    · have hxy' : edist x y ≤ 1 := le_of_not_ge hxy
      have hyz' : edist y z ≤ 1 := le_of_not_ge hyz
      calc
        boundedEDist x z ≤ edist x z := min_le_right _ _
        _ ≤ edist x y + edist y z := edist_triangle _ _ _
        _ = boundedEDist x y + boundedEDist y z := by
          simp [boundedEDist, min_eq_right hxy', min_eq_right hyz']

/-- Time distortion of an order isomorphism. -/
def timeDistortion {T : ℝ≥0} (e : TimeChange T) : ℝ≥0∞ :=
  ⨆ t, boundedEDist (e t) t

/-- Path distortion after reparametrizing the second path. -/
def pathDistortion {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) (e : TimeChange T) : ℝ≥0∞ :=
  ⨆ t, boundedEDist (x t) (y (e t))

/-- The combined distortion; both time and path errors must be small. -/
def distortion {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) (e : TimeChange T) : ℝ≥0∞ :=
  max (timeDistortion e) (pathDistortion x y e)

@[simp] lemma distortion_self {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval T E) : distortion x x (OrderIso.refl _) = 0 := by
  simp [distortion, timeDistortion, pathDistortion]

lemma timeDistortion_symm {T : ℝ≥0} (e : TimeChange T) :
    timeDistortion e.symm = timeDistortion e := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have h := le_iSup (fun u => boundedEDist (e u) u) (e.symm t)
    simpa only [timeDistortion, e.apply_symm_apply t, boundedEDist_comm] using h
  · refine iSup_le fun t => ?_
    have h := le_iSup (fun u => boundedEDist (e.symm u) u) (e t)
    simpa only [timeDistortion, e.symm_apply_apply t, boundedEDist_comm] using h

lemma pathDistortion_symm {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) (e : TimeChange T) :
    pathDistortion y x e.symm = pathDistortion x y e := by
  apply le_antisymm
  · refine iSup_le fun t => ?_
    have h := le_iSup (fun u => boundedEDist (x u) (y (e u))) (e.symm t)
    simpa only [pathDistortion, e.apply_symm_apply t, boundedEDist_comm] using h
  · refine iSup_le fun t => ?_
    have h := le_iSup (fun u => boundedEDist (y u) (x (e.symm u))) (e t)
    simpa only [pathDistortion, e.symm_apply_apply t, boundedEDist_comm] using h

lemma distortion_symm {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) (e : TimeChange T) :
    distortion y x e.symm = distortion x y e := by
  rw [distortion, distortion, timeDistortion_symm, pathDistortion_symm]

lemma timeDistortion_trans_le {T : ℝ≥0} (e f : TimeChange T) :
    timeDistortion (e.trans f) ≤ timeDistortion e + timeDistortion f := by
  refine iSup_le fun t => ?_
  calc
    boundedEDist ((e.trans f) t) t ≤
        boundedEDist (f (e t)) (e t) + boundedEDist (e t) t :=
      boundedEDist_triangle _ _ _
    _ = boundedEDist (e t) t + boundedEDist (f (e t)) (e t) := add_comm _ _
    _ ≤ timeDistortion e + timeDistortion f := add_le_add
      (le_iSup (fun u => boundedEDist (e u) u) t)
      (le_iSup (fun u => boundedEDist (f u) u) (e t))

lemma pathDistortion_trans_le {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y z : CadlagInterval T E) (e f : TimeChange T) :
    pathDistortion x z (e.trans f) ≤ pathDistortion x y e + pathDistortion y z f := by
  refine iSup_le fun t =>
    (boundedEDist_triangle (x t) (y (e t)) (z (f (e t)))).trans ?_
  exact add_le_add
    (le_iSup (fun u => boundedEDist (x u) (y (e u))) t)
    (le_iSup (fun u => boundedEDist (y u) (z (f u))) (e t))

lemma distortion_trans_le {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y z : CadlagInterval T E) (e f : TimeChange T) :
    distortion x z (e.trans f) ≤ distortion x y e + distortion y z f := by
  apply max_le
  · exact (timeDistortion_trans_le e f).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (pathDistortion_trans_le x y z e f).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

/-- The bounded form of the Skorokhod `J₁` extended distance. -/
def j1EDist {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) : ℝ≥0∞ :=
  ⨅ e : TimeChange T, distortion x y e

@[simp] lemma j1EDist_self {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval T E) : j1EDist x x = 0 := by
  apply le_antisymm _ (zero_le)
  calc
    j1EDist x x ≤ distortion x x (OrderIso.refl _) := iInf_le _ _
    _ = 0 := distortion_self x

lemma j1EDist_comm {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y : CadlagInterval T E) : j1EDist x y = j1EDist y x := by
  unfold j1EDist
  apply le_antisymm
  · refine le_iInf fun e => ?_
    calc
      (⨅ e : TimeChange T, distortion x y e) ≤ distortion x y e.symm := iInf_le_of_le e.symm le_rfl
      _ = distortion y x e := distortion_symm y x e
  · refine le_iInf fun e => ?_
    calc
      (⨅ e : TimeChange T, distortion y x e) ≤ distortion y x e.symm := iInf_le_of_le e.symm le_rfl
      _ = distortion x y e := distortion_symm x y e

lemma j1EDist_triangle {T : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x y z : CadlagInterval T E) :
    j1EDist x z ≤ j1EDist x y + j1EDist y z := by
  apply ENNReal.le_iInf_add_iInf
  intro e f
  exact (iInf_le_of_le (e.trans f) (distortion_trans_le x y z e f))

/-- The actual bounded-horizon `J₁` topology.  No finite-dimensional or
pointwise topology is used. -/
instance (T : ℝ≥0) (E : Type*) [PseudoEMetricSpace E] :
    PseudoEMetricSpace (CadlagInterval T E) where
  edist := j1EDist
  edist_self := j1EDist_self
  edist_comm := j1EDist_comm
  edist_triangle := j1EDist_triangle

/-- Path measurability is the Borel sigma-algebra of this `J₁` topology. -/
instance (T : ℝ≥0) (E : Type*) [PseudoEMetricSpace E] :
    MeasurableSpace (CadlagInterval T E) := borel _

instance (T : ℝ≥0) (E : Type*) [PseudoEMetricSpace E] :
    BorelSpace (CadlagInterval T E) := ⟨rfl⟩


/-! ## Transport of genuine real-time càdlàg paths -/

lemma isCadlagPath_map_continuous {E F : Type*} [TopologicalSpace E]
    [TopologicalSpace F] (f : E → F) (hf : Continuous f)
    {X : ℝ → E} (hX : JumpClock.IsCadlagPath X) :
    JumpClock.IsCadlagPath (fun t => f (X t)) := by
  constructor
  · intro t
    simpa only [Function.comp_def] using
      hf.continuousAt.comp_continuousWithinAt (hX.1 t)
  · intro t
    obtain ⟨l, hl⟩ := hX.2 t
    exact ⟨f l, hf.continuousAt.tendsto.comp hl⟩

lemma isCadlagPath_comp_time_of_strictMono {E : Type*} [TopologicalSpace E]
    {X : ℝ → E} (hX : JumpClock.IsCadlagPath X) (δ : ℝ → ℝ)
    (hδ : Continuous δ) (hmono : StrictMono δ) :
    JumpClock.IsCadlagPath (fun t => X (δ t)) := by
  constructor
  · intro t
    exact (hX.1 (δ t)).comp hδ.continuousAt.continuousWithinAt
      (fun _ hs => hmono hs)
  · intro t
    obtain ⟨l, hl⟩ := hX.2 (δ t)
    refine ⟨l, hl.comp ?_⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hmono hs

lemma isCadlagPath_const_real {E : Type*} [TopologicalSpace E] (x : E) :
    JumpClock.IsCadlagPath (fun _ : ℝ => x) :=
  JumpClock.IsCadlagPath.const x

/-- Restrict a whole-real càdlàg path to a bounded nonnegative horizon. -/
def restrictRealPath (U : ℝ≥0) {E : Type*} [TopologicalSpace E]
    (X : ℝ → E) (hX : JumpClock.IsCadlagPath X) : CadlagInterval U E where
  val := fun t => X t.1
  property := by
    constructor
    · intro t
      exact (hX.1 t.1).comp continuous_subtype_val.continuousAt.continuousWithinAt
        (fun _ hu => hu)
    · intro t
      obtain ⟨l, hl⟩ := hX.2 t.1
      refine ⟨l, hl.comp ?_⟩
      rw [tendsto_nhdsWithin_iff]
      refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs

/-- Continuous paths are càdlàg on every horizon. -/
def CadlagInterval.ofContinuous (U : ℝ≥0) {E : Type*} [TopologicalSpace E]
    (X : Horizon U → E) (hX : Continuous X) : CadlagInterval U E where
  val := X
  property := by
    constructor
    · exact fun t => hX.continuousAt.continuousWithinAt
    · intro t
      exact ⟨X t, hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩

@[simp] lemma restrictRealPath_apply (U : ℝ≥0) {E : Type*} [TopologicalSpace E]
    (X : ℝ → E) (hX : JumpClock.IsCadlagPath X) (t : Horizon U) :
    restrictRealPath U X hX t = X t.1 := rfl

@[simp] lemma CadlagInterval.ofContinuous_apply (U : ℝ≥0) {E : Type*}
    [TopologicalSpace E] (X : Horizon U → E) (hX : Continuous X) (t : Horizon U) :
    CadlagInterval.ofContinuous U X hX t = X t := rfl

@[simp] lemma CadlagInterval.ofContinuous_zero (U : ℝ≥0) {E : Type*}
    [TopologicalSpace E] [Zero E] :
    CadlagInterval.ofContinuous U (fun _ => 0) continuous_const =
      ⟨fun _ => 0, by
        exact ⟨fun _ => continuousWithinAt_const,
          fun t => ⟨0, tendsto_const_nhds⟩⟩⟩ := rfl

/-- The actual square-ice path, accelerated by `T`, embedded in Euclidean space
and divided by the supplied spatial scale. -/
noncomputable def normalizedRealPath (T a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  a⁻¹ • SquareIce.euclideanEmbed (quenchedContinuousPath start z (T * t))

lemma isCadlagPath_normalizedRealPath {T : ℝ} (hT : 0 < T) (a : ℝ)
    (start : InfiniteVolume.Lattice) (z : RateTwoClockSpace × (ℕ → Choice)) :
    JumpClock.IsCadlagPath (normalizedRealPath T a start z) := by
  have htime : JumpClock.IsCadlagPath
      (fun t => quenchedContinuousPath start z (T * t)) :=
    isCadlagPath_comp_time_of_strictMono (isCadlagPath_quenchedContinuousPath start z)
      (fun t => T * t) (by fun_prop) (fun _ _ h => mul_lt_mul_of_pos_left h hT)
  have heuclidean : Continuous (SquareIce.euclideanEmbed :
      InfiniteVolume.Lattice → WithLp 2 (ℝ × ℝ)) := continuous_of_discreteTopology
  exact isCadlagPath_map_continuous _ (continuous_const_smul _)
    (isCadlagPath_map_continuous _ heuclidean htime)

/-- Bounded-horizon normalized square-ice path.  The time-zero fallback is
explicit; the paper's limit uses only positive times tending to infinity. -/
noncomputable def scaledSquareIcePath (U T : ℝ≥0) (a : ℝ)
    (start : InfiniteVolume.Lattice) (z : RateTwoClockSpace × (ℕ → Choice)) :
    CadlagInterval U (WithLp 2 (ℝ × ℝ)) :=
  if hT : T = 0 then
    CadlagInterval.ofContinuous U (fun _ => 0) continuous_const
  else
    restrictRealPath U (normalizedRealPath (T : ℝ) a start z)
      (isCadlagPath_normalizedRealPath (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)) a start z)

@[simp] lemma scaledSquareIcePath_apply_of_ne_zero {U T : ℝ≥0}
    (hT : T ≠ 0) (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) (t : Horizon U) :
    scaledSquareIcePath U T a start z t =
      a⁻¹ • SquareIce.euclideanEmbed (quenchedContinuousPath start z ((T : ℝ) * t.1)) := by
  simp [scaledSquareIcePath, hT, normalizedRealPath]

@[simp] lemma scaledSquareIcePath_apply_zero (U : ℝ≥0) (a : ℝ)
    (start : InfiniteVolume.Lattice) (z : RateTwoClockSpace × (ℕ → Choice))
    (t : Horizon U) : scaledSquareIcePath U 0 a start z t = 0 := by
  simp [scaledSquareIcePath]


/-! ## Standard planar Brownian motion and the literal paper target -/

open InfiniteVolume

/-- A jointly Gaussian planar process with the standard Brownian covariance and
continuous paths on every sample point.  Requiring a continuous version here is
harmless: the associated path-valued map is used explicitly in the QIP. -/
structure IsStandardPlanarBrownian {Ω : Type*} [MeasurableSpace Ω]
    (B : Axis → ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  gaussian : IsGaussianProcess (fun p : Axis × ℝ≥0 => B p.1 p.2) P
  mean : ∀ i t, P[B i t] = 0
  covariance : ∀ i j s t,
    cov[B i s, B j t; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0
  cont : ∀ ω i, Continuous (B i · ω)

lemma IsStandardPlanarBrownian.isBrownianReal {Ω : Type*} [MeasurableSpace Ω]
    {B : Axis → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsStandardPlanarBrownian B P) (i : Axis) :
    IsBrownianReal (B i) P where
  toIsPreBrownianReal := by
    apply IsGaussianProcess.isPreBrownianReal_of_covariance
      (hB.gaussian.comp_right (fun t => (i, t))) (hB.mean i)
    intro s t hst
    simpa [min_eq_left hst] using hB.covariance i i s t
  cont := Filter.Eventually.of_forall (fun ω => hB.cont ω i)

/-- The exact spatial scale `(qscale)` evaluated at `bar{s}_{sqrt T}`. -/
noncomputable def paperSpatialScale (sbar : ℝ → ℝ) (T : ℝ≥0) : ℝ :=
  qpaperNormalization (T : ℝ) (sbar (Real.sqrt (T : ℝ)))

@[simp] lemma paperSpatialScale_eq (sbar : ℝ → ℝ) (T : ℝ≥0) :
    paperSpatialScale sbar T = Real.sqrt ((T : ℝ) * sbar (Real.sqrt (T : ℝ))) := rfl

/-- Brownian motion as a continuous, hence càdlàg, Euclidean path on `[0,U]`. -/
noncomputable def brownianPath (U : ℝ≥0) {Ω : Type*}
    (B : Axis → ℝ≥0 → Ω → ℝ) (hB : ∀ ω i, Continuous (B i · ω))
    (ω : Ω) : CadlagInterval U (WithLp 2 (ℝ × ℝ)) := by
  have hcoord (i : Axis) : Continuous
      (fun t : Horizon U => B i (Real.toNNReal t.1) ω) :=
    (hB ω i).comp (continuous_real_toNNReal.comp continuous_subtype_val)
  have hpair : Continuous (fun t : Horizon U =>
      (B 0 (Real.toNNReal t.1) ω, B 1 (Real.toNNReal t.1) ω)) :=
    (hcoord 0).prodMk (hcoord 1)
  have hpath : Continuous (fun t : Horizon U =>
      WithLp.toLp 2 (B 0 (Real.toNNReal t.1) ω, B 1 (Real.toNNReal t.1) ω)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp hpair
  exact CadlagInterval.ofContinuous U _ hpath

@[simp] lemma brownianPath_apply (U : ℝ≥0) {Ω : Type*}
    (B : Axis → ℝ≥0 → Ω → ℝ) (hB : ∀ ω i, Continuous (B i · ω))
    (ω : Ω) (t : Horizon U) :
    brownianPath U B hB ω t =
      WithLp.toLp 2 (B 0 (Real.toNNReal t.1) ω, B 1 (Real.toNNReal t.1) ω) := rfl

/-- A standard planar Brownian law and process on one common sample space. -/
structure StandardPlanarBrownianModel where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  P : Measure Ω
  [hP : IsProbabilityMeasure P]
  B : Axis → ℝ≥0 → Ω → ℝ
  isStandard : IsStandardPlanarBrownian B P

attribute [instance] StandardPlanarBrownianModel.mΩ StandardPlanarBrownianModel.hP

/-- The Brownian path-valued map on a bounded horizon. -/
noncomputable def StandardPlanarBrownianModel.path (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    CadlagInterval U (WithLp 2 (ℝ × ℝ)) :=
  brownianPath U M.B M.isStandard.cont ω

/-- Quenched convergence in bounded-horizon `J₁`, on the original independent
clock/outgoing-skeleton law. -/
def QuenchedLocalJ1Convergence (_D : StationaryModel) (sbar : ℝ → ℝ)
    (M : StandardPlanarBrownianModel) (ω : Environment) (start : Lattice) : Prop :=
  ∀ U : ℝ≥0, TendstoInDistribution
    (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start z)
    atTop (M.path U) (fun _ => independentQuenchedLaw ω start) M.P

/-- The same full-path convergence after sampling the environment from `D.π`. -/
def AnnealedLocalJ1Convergence (D : StationaryModel) (sbar : ℝ → ℝ)
    (M : StandardPlanarBrownianModel) (start : Lattice) : Prop :=
  ∀ U : ℝ≥0, TendstoInDistribution
    (fun T z => scaledSquareIcePath U T (paperSpatialScale sbar T) start (z.1, z.2.2))
    atTop (M.path U) (fun _ => independentAnnealedLaw D start) M.P

/-- Entrywise `qcov`, with the root's literal `a⁻¹ ^ 2` normalization. -/
def NormalizedIdentityCovariance (D : StationaryModel) (sbar : ℝ → ℝ)
    (start : Lattice) : Prop :=
  ∀ i j, Tendsto (fun T : ℝ≥0 => normalizedFullPlaneAnnealedSecondMomentEntry
    D start (paperSpatialScale sbar T) (T : ℝ) i j) atTop
      (𝓝 (if i = j then 1 else 0))

/-- The paper's three directional inputs really do imply its full matrix `qcov`. -/
theorem normalizedIdentityCovariance_of_axis_and_diagonalSum
    (D : StationaryModel) (sbar : ℝ → ℝ) (start : Lattice)
    (h0 : Tendsto (fun T : ℝ≥0 => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (paperSpatialScale sbar T) (T : ℝ) 0 0) atTop (𝓝 1))
    (h1 : Tendsto (fun T : ℝ≥0 => normalizedFullPlaneAnnealedSecondMomentEntry
      D start (paperSpatialScale sbar T) (T : ℝ) 1 1) atTop (𝓝 1))
    (hdiag : Tendsto (fun T : ℝ≥0 => (paperSpatialScale sbar T)⁻¹ ^ 2 *
      fullPlaneAnnealedDiagonalSumSecondMoment D start (T : ℝ)) atTop (𝓝 2)) :
    NormalizedIdentityCovariance D sbar start := by
  intro i j
  exact tendsto_normalizedSecondMomentEntry_identity_of_axis_and_diagonalSum
    D start (fun T : ℝ≥0 => paperSpatialScale sbar T) (fun T => (T : ℝ))
    h0 h1 hdiag i j

/-- **Faithful statement of the paper's `qip`.**  This is a definition of the
remaining theorem, not a proof.  `sbar r` is the paper's `bar{s}_r`; in
particular `sbar r ^ 2` is `V(h_{≤r})`, so `paperSpatialScale` is exactly
`sqrt T * V(h_{≤sqrt T})^(1/4)`.  The root does not yet identify that physical
cutoff-energy function, and no surrogate is supplied here. -/
def qip (D : StationaryModel) (sbar : ℝ → ℝ) : Prop :=
  ∃ M : StandardPlanarBrownianModel,
    (∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) ∧
    AnnealedLocalJ1Convergence D sbar M 0 ∧
    NormalizedIdentityCovariance D sbar 0

end
end SquareIce.FullPlaneWalk.QuenchedJ1
