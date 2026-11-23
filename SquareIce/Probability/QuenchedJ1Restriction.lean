import SquareIce.Probability.QuenchedJ1Mapping

/-!
# Bounded-horizon restriction of `J₁` paths

The inclusion of a shorter horizon into a longer one preserves càdlàg paths.
Restriction is not continuous at an arbitrary càdlàg limit, so this file does
not assert a global continuous-mapping theorem.  Instead it proves the standard
fact needed for continuous (in particular Brownian) limits: `J₁` convergence to
a continuous path is equivalent to uniform convergence on the compact time
interval.  Consequently restriction to every shorter horizon preserves such
convergence, with no reparametrization or endpoint assumption hidden in the
statement.

The final compatibility lemmas show that the actual scaled square-ice paths
and Brownian paths form projective families under these restrictions.  They do
not construct square-ice tightness or a global path law.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- The canonical inclusion of a shorter bounded horizon into a longer one. -/
def horizonEmbed {U T : ℝ≥0} (hUT : U ≤ T) (t : Horizon U) : Horizon T :=
  ⟨t.1, t.2.1, t.2.2.trans (NNReal.coe_le_coe.mpr hUT)⟩

@[simp] lemma horizonEmbed_apply {U T : ℝ≥0} (hUT : U ≤ T) (t : Horizon U) :
    (horizonEmbed hUT t : ℝ) = t.1 := rfl

lemma continuous_horizonEmbed {U T : ℝ≥0} (hUT : U ≤ T) :
    Continuous (horizonEmbed hUT) := by
  exact continuous_subtype_val.subtype_mk _

/-- Restrict a càdlàg path to a shorter horizon.  Right continuity and left
limits are transported along the literal interval inclusion. -/
def CadlagInterval.restrictHorizon {U T : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (hUT : U ≤ T) (x : CadlagInterval T E) : CadlagInterval U E where
  val := fun t => x (horizonEmbed hUT t)
  property := by
    constructor
    · intro t
      exact (x.property.1 (horizonEmbed hUT t)).comp
        (continuous_horizonEmbed hUT).continuousAt.continuousWithinAt
        (fun _ hs => hs)
    · intro t
      obtain ⟨l, hl⟩ := x.property.2 (horizonEmbed hUT t)
      refine ⟨l, hl.comp ?_⟩
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_horizonEmbed hUT).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs

@[simp] lemma CadlagInterval.restrictHorizon_apply {U T : ℝ≥0} {E : Type*}
    [TopologicalSpace E] (hUT : U ≤ T) (x : CadlagInterval T E) (t : Horizon U) :
    x.restrictHorizon hUT t = x (horizonEmbed hUT t) := rfl

lemma CadlagInterval.restrictHorizon_refl {T : ℝ≥0} {E : Type*}
    [TopologicalSpace E] (x : CadlagInterval T E) :
    x.restrictHorizon (le_refl T) = x := by
  apply Subtype.ext
  rfl

lemma CadlagInterval.restrictHorizon_trans {S U T : ℝ≥0} {E : Type*}
    [TopologicalSpace E] (hSU : S ≤ U) (hUT : U ≤ T) (x : CadlagInterval T E) :
    (x.restrictHorizon hUT).restrictHorizon hSU =
      x.restrictHorizon (hSU.trans hUT) := by
  apply Subtype.ext
  rfl

/-- Uniform convergence implies bounded-horizon `J₁` convergence using the
identity time change.  The limit need not be continuous in this direction. -/
theorem tendsto_of_tendstoUniformly {ι : Type*} {T : ℝ≥0}
    {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (hu : TendstoUniformly (fun i (t : Horizon T) => u i t) (fun t => x t) l) :
    Tendsto u l (𝓝 x) := by
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  have hevent : ∀ᶠ i in l, ∀ t, edist (x t) (u i t) < η :=
    EMetric.tendstoUniformly_iff.mp hu η hη
  filter_upwards [hevent] with i hi
  calc
    edist (u i) x = j1EDist (u i) x := rfl
    _ ≤ distortion (u i) x (OrderIso.refl _) := iInf_le _ _
    _ = pathDistortion (u i) x (OrderIso.refl _) := by
      simp [distortion, timeDistortion]
    _ ≤ η := by
      refine iSup_le fun t => ?_
      calc
        boundedEDist (u i t) (x ((OrderIso.refl _) t)) ≤ edist (u i t) (x t) := by
          simp only [OrderIso.coe_refl, id_eq]
          exact min_le_right _ _
        _ = edist (x t) (u i t) := edist_comm _ _
        _ ≤ η := (hi t).le
    _ < ε := hηε

/-- On a compact horizon, `J₁` convergence to a continuous path implies
uniform convergence.  Heine--Cantor converts continuity of the limit into the
single uniform modulus needed for all sample times simultaneously. -/
theorem tendstoUniformly_of_tendsto_of_continuous {ι : Type*} {T : ℝ≥0}
    {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (hu : Tendsto u l (𝓝 x)) (hx : Continuous x) :
    TendstoUniformly (fun i (t : Horizon T) => u i t) (fun t => x t) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hx) (ε / 2) (half_pos hε)
  let r := min δ (min (ε / 2) 1)
  have hr : 0 < r := lt_min hδ (lt_min (half_pos hε) zero_lt_one)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrε : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hevent : ∀ᶠ i in l, edist (u i) x < ENNReal.ofReal r :=
    (EMetric.tendsto_nhds.mp hu) (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  filter_upwards [hevent] with i hi
  intro t
  have hdist : j1EDist x (u i) < ENNReal.ofReal r := by
    change j1EDist (u i) x < ENNReal.ofReal r at hi
    simpa only [j1EDist_comm] using hi
  obtain ⟨e, he⟩ : ∃ e : TimeChange T, distortion x (u i) e < ENNReal.ofReal r :=
    iInf_lt_iff.mp hdist
  have htime₀ : boundedEDist (e (e.symm t)) (e.symm t) < ENNReal.ofReal r := by
    calc
      boundedEDist (e (e.symm t)) (e.symm t) ≤ timeDistortion e :=
        le_iSup (fun s => boundedEDist (e s) s) (e.symm t)
      _ ≤ distortion x (u i) e := le_max_left _ _
      _ < ENNReal.ofReal r := he
  have htime : boundedEDist (e.symm t) t < ENNReal.ofReal r := by
    rw [boundedEDist_comm]
    simpa only [e.apply_symm_apply] using htime₀
  have hpath : boundedEDist (x (e.symm t)) (u i t) < ENNReal.ofReal r := by
    calc
      boundedEDist (x (e.symm t)) (u i t) =
          boundedEDist (x (e.symm t)) (u i (e (e.symm t))) := by
            rw [e.apply_symm_apply]
      _ ≤ pathDistortion x (u i) e :=
        le_iSup (fun s => boundedEDist (x s) (u i (e s))) (e.symm t)
      _ ≤ distortion x (u i) e := le_max_right _ _
      _ < ENNReal.ofReal r := he
  have htime' : dist (e.symm t) t < r :=
    dist_lt_of_boundedEDist_lt_ofReal hr1 htime
  have hpath' : dist (x (e.symm t)) (u i t) < r :=
    dist_lt_of_boundedEDist_lt_ofReal hr1 hpath
  have hlocal' : dist (x t) (x (e.symm t)) < ε / 2 := by
    rw [dist_comm]
    exact hlocal (by simpa only [dist_comm] using htime'.trans_le hrδ)
  calc
    dist (x t) (u i t) ≤ dist (x t) (x (e.symm t)) + dist (x (e.symm t)) (u i t) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      apply add_lt_add hlocal'
      exact hpath'.trans_le hrε
    _ = ε := by ring

/-- For a continuous limit, bounded-horizon `J₁` convergence is exactly
uniform convergence of the underlying functions. -/
theorem tendstoUniformly_iff_tendsto_of_continuous {ι : Type*} {T : ℝ≥0}
    {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (hx : Continuous x) :
    TendstoUniformly (fun i (t : Horizon T) => u i t) (fun t => x t) l ↔
      Tendsto u l (𝓝 x) :=
  ⟨tendsto_of_tendstoUniformly, fun hu => tendstoUniformly_of_tendsto_of_continuous hu hx⟩

/-- Restriction preserves every `J₁` convergence whose limit is continuous on
the whole source horizon. -/
theorem tendsto_restrictHorizon_of_tendsto_of_continuous
    {ι : Type*} {U T : ℝ≥0} {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (hUT : U ≤ T) (hu : Tendsto u l (𝓝 x)) (hx : Continuous x) :
    Tendsto (fun i => (u i).restrictHorizon hUT) l (𝓝 (x.restrictHorizon hUT)) := by
  apply tendsto_of_tendstoUniformly
  have huniform := tendstoUniformly_of_tendsto_of_continuous hu hx
  exact huniform.comp (horizonEmbed hUT)

/-- Restriction is continuous at every globally continuous limiting path. -/
theorem continuousAt_restrictHorizon {U T : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (hUT : U ≤ T) (x : CadlagInterval T E) (hx : Continuous x) :
    ContinuousAt (fun y : CadlagInterval T E => y.restrictHorizon hUT) x :=
  tendsto_restrictHorizon_of_tendsto_of_continuous hUT tendsto_id hx

/-- The corresponding continuity-on statement, limited precisely to the
continuous-path class used in its proof. -/
theorem continuousOn_restrictHorizon {U T : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (hUT : U ≤ T) :
    ContinuousOn (fun x : CadlagInterval T E => x.restrictHorizon hUT)
      {x | Continuous x} := by
  intro x hx
  exact (continuousAt_restrictHorizon hUT x hx).continuousWithinAt

/-- Restriction and post-composition commute exactly, using the same càdlàg
witness transported by the state map. -/
lemma CadlagInterval.restrictHorizon_map {U T : ℝ≥0} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (hUT : U ≤ T)
    (f : E → F) (hf : Continuous f) (x : CadlagInterval T E) :
    (CadlagInterval.map f hf x).restrictHorizon hUT =
      CadlagInterval.map f hf (x.restrictHorizon hUT) := by
  apply Subtype.ext
  rfl

/-- Bounded restrictions of a whole-real càdlàg path agree on their common
horizon. -/
lemma restrictRealPath_restrictHorizon {U T : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (hUT : U ≤ T) (X : ℝ → E) (hX : JumpClock.IsCadlagPath X) :
    (restrictRealPath T X hX).restrictHorizon hUT = restrictRealPath U X hX := by
  apply Subtype.ext
  rfl

/-- The actual normalized square-ice trajectories are a projective family of
path-valued maps over bounded horizons. -/
@[simp] lemma scaledSquareIcePath_restrictHorizon {U V : ℝ≥0} (hUV : U ≤ V)
    (T : ℝ≥0) (a : ℝ) (start : InfiniteVolume.Lattice)
    (z : RateTwoClockSpace × (ℕ → Choice)) :
    (scaledSquareIcePath V T a start z).restrictHorizon hUV =
      scaledSquareIcePath U T a start z := by
  apply Subtype.ext
  funext t
  by_cases hT : T = 0
  · subst T
    simp
  · simp [hT]

/-- Brownian bounded-horizon paths are compatible with the same literal time
restriction; no time change is involved. -/
@[simp] lemma brownianPath_restrictHorizon {U T : ℝ≥0} (hUT : U ≤ T) {Ω : Type*}
    (B : Axis → ℝ≥0 → Ω → ℝ) (hB : ∀ ω i, Continuous (B i · ω)) (ω : Ω) :
    (brownianPath T B hB ω).restrictHorizon hUT = brownianPath U B hB ω := by
  apply Subtype.ext
  rfl

@[simp] lemma StandardPlanarBrownianModel.path_restrictHorizon {U T : ℝ≥0}
    (hUT : U ≤ T) (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    (M.path T ω).restrictHorizon hUT = M.path U ω := by
  exact brownianPath_restrictHorizon hUT M.B M.isStandard.cont ω

/-- **Brownian-limit restriction convergence.**  If paths on a long horizon
converge in `J₁` to the supplied Brownian trajectory, their literal shorter-
horizon restrictions converge in the shorter-horizon `J₁` topology to the
corresponding Brownian trajectory. -/
theorem tendsto_restrictHorizon_of_tendsto_brownian
    {ι : Type*} {U T : ℝ≥0} {l : Filter ι}
    {u : ι → CadlagInterval T (WithLp 2 (ℝ × ℝ))}
    (M : StandardPlanarBrownianModel) (ω : M.Ω) (hUT : U ≤ T)
    (hu : Tendsto u l (𝓝 (M.path T ω))) :
    Tendsto (fun i => (u i).restrictHorizon hUT) l (𝓝 (M.path U ω)) := by
  simpa only [StandardPlanarBrownianModel.path_restrictHorizon] using
    tendsto_restrictHorizon_of_tendsto_of_continuous hUT hu (M.continuous_path T ω)

end
end SquareIce.FullPlaneWalk.QuenchedJ1
