import SquareIce.Probability.QuenchedJ1Statement

/-!
# Evaluation of bounded-horizon `J₁` paths

Evaluation at a jump time is not continuous in the Skorokhod topology.  At a
continuity point of the limiting path, however, the time and path bounds in a
single sufficiently small time change prove convergence of the evaluations.
This file proves that statement for arbitrary filters and the corresponding
continuity-on theorem.  It does not assert that every evaluation is continuous.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

open InfiniteVolume

noncomputable section

/-- Below radius at most one, truncating an extended distance at one does not
change the corresponding strict estimate. -/
lemma edist_lt_of_boundedEDist_lt {E : Type*} [PseudoEMetricSpace E]
    {a b : E} {r : ℝ≥0∞} (hr : r ≤ 1) (h : boundedEDist a b < r) :
    edist a b < r := by
  have hab : edist a b < 1 := by
    by_contra hn
    have hmin : boundedEDist a b = 1 := min_eq_left (le_of_not_gt hn)
    rw [hmin] at h
    exact (not_lt_of_ge hr) h
  simpa only [boundedEDist, min_eq_right hab.le] using h

/-- Real-distance form of `edist_lt_of_boundedEDist_lt`. -/
lemma dist_lt_of_boundedEDist_lt_ofReal {E : Type*} [PseudoMetricSpace E]
    {a b : E} {r : ℝ} (hr : r ≤ 1) (h : boundedEDist a b < ENNReal.ofReal r) :
    dist a b < r := by
  exact edist_lt_ofReal.mp
    (edist_lt_of_boundedEDist_lt (ENNReal.ofReal_le_one.mpr hr) h)

/-- **Evaluation at continuity points.**  A J1-small time change both moves
the sample time by an arbitrarily small amount and makes the path error small.
Continuity of the limiting path converts the former into a small increment. -/
theorem tendsto_eval_of_tendsto {ι : Type*} {T : ℝ≥0}
    {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E} {t : Horizon T}
    (hu : Tendsto u l (𝓝 x)) (hx : ContinuousAt x t) :
    Tendsto (fun i => u i t) l (𝓝 (x t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hlocal⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  let r := min δ (min (ε / 2) 1)
  have hr : 0 < r := lt_min hδ (lt_min (half_pos hε) zero_lt_one)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrε : r ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hevent : ∀ᶠ i in l, edist (u i) x < ENNReal.ofReal r :=
    (EMetric.tendsto_nhds.mp hu) (ENNReal.ofReal r) (ENNReal.ofReal_pos.mpr hr)
  filter_upwards [hevent] with i hi
  have hdist : j1EDist x (u i) < ENNReal.ofReal r := by
    change j1EDist (u i) x < ENNReal.ofReal r at hi
    simpa only [j1EDist_comm] using hi
  obtain ⟨e, he⟩ : ∃ e : TimeChange T, distortion x (u i) e < ENNReal.ofReal r := by
    exact iInf_lt_iff.mp hdist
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
  have hlocal' : dist (x (e.symm t)) (x t) < ε / 2 :=
    hlocal (htime'.trans_le hrδ)
  calc
    dist (u i t) (x t) ≤ dist (u i t) (x (e.symm t)) + dist (x (e.symm t)) (x t) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      apply add_lt_add _ hlocal'
      simpa only [dist_comm] using hpath'.trans_le hrε
    _ = ε := by ring

/-- At a limiting path continuous at `t`, evaluation at `t` is continuous for
the genuine bounded-horizon J1 topology. -/
theorem continuousAt_eval {T : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (x : CadlagInterval T E) (t : Horizon T) (hx : ContinuousAt x t) :
    ContinuousAt (fun y : CadlagInterval T E => y t) x := by
  exact tendsto_eval_of_tendsto tendsto_id hx

/-- Evaluation is continuous on precisely the declared class of limiting paths
continuous at its sample time; no global evaluation continuity is claimed. -/
theorem continuousOn_eval {T : ℝ≥0} {E : Type*} [PseudoMetricSpace E]
    (t : Horizon T) :
    ContinuousOn (fun x : CadlagInterval T E => x t)
      {x | ContinuousAt x t} := by
  intro x hx
  exact (continuousAt_eval x t hx).continuousWithinAt

/-- J1 convergence to a path continuous at every point of a finite time set
implies joint finite-dimensional convergence on that set. -/
theorem tendsto_finset_eval_of_tendsto {ι : Type*} {T : ℝ≥0}
    {E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {u : ι → CadlagInterval T E} {x : CadlagInterval T E}
    (I : Finset (Horizon T)) (hx : ∀ t ∈ I, ContinuousAt x t)
    (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i (t : {t // t ∈ I}) => u i t.1) l
      (𝓝 (fun (t : {t // t ∈ I}) => x t.1)) := by
  rw [tendsto_pi_nhds]
  intro t
  exact tendsto_eval_of_tendsto hu (hx t.1 t.2)

/-- Brownian paths supplied by `StandardPlanarBrownianModel` are continuous
on their whole bounded horizon, before being viewed as càdlàg paths. -/
theorem StandardPlanarBrownianModel.continuous_path (U : ℝ≥0)
    (M : StandardPlanarBrownianModel) (ω : M.Ω) :
    Continuous (M.path U ω) := by
  have hcoord (i : Axis) : Continuous
      (fun t : Horizon U => M.B i (Real.toNNReal t.1) ω) :=
    (M.isStandard.cont ω i).comp
      (continuous_real_toNNReal.comp continuous_subtype_val)
  have hpair : Continuous (fun t : Horizon U =>
      (M.B 0 (Real.toNNReal t.1) ω, M.B 1 (Real.toNNReal t.1) ω)) :=
    (hcoord 0).prodMk (hcoord 1)
  have hpath : Continuous (fun t : Horizon U =>
      WithLp.toLp 2 (M.B 0 (Real.toNNReal t.1) ω,
        M.B 1 (Real.toNNReal t.1) ω)) :=
    (WithLp.prod_continuous_toLp 2 ℝ ℝ).comp hpair
  exact hpath

/-- Evaluation convergence at **every** deterministic time when the limiting
path is a standard planar Brownian path supplied by the exact QIP model. -/
theorem tendsto_eval_of_tendsto_brownian {ι : Type*} {U : ℝ≥0}
    {l : Filter ι} {u : ι → CadlagInterval U (WithLp 2 (ℝ × ℝ))}
    (M : StandardPlanarBrownianModel) (ω : M.Ω)
    (hu : Tendsto u l (𝓝 (M.path U ω))) (t : Horizon U) :
    Tendsto (fun i => u i t) l (𝓝 (M.path U ω t)) :=
  tendsto_eval_of_tendsto hu (M.continuous_path U ω).continuousAt

/-- The corresponding joint finite-dimensional convergence at all times in a
finite set for a Brownian limiting path. -/
theorem tendsto_finset_eval_of_tendsto_brownian {ι : Type*} {U : ℝ≥0}
    {l : Filter ι} {u : ι → CadlagInterval U (WithLp 2 (ℝ × ℝ))}
    (M : StandardPlanarBrownianModel) (ω : M.Ω)
    (hu : Tendsto u l (𝓝 (M.path U ω))) (I : Finset (Horizon U)) :
    Tendsto (fun i (t : {t // t ∈ I}) => u i t.1) l
      (𝓝 (fun (t : {t // t ∈ I}) => M.path U ω t.1)) :=
  tendsto_finset_eval_of_tendsto I
    (fun _ _ => (M.continuous_path U ω).continuousAt) hu

end
end SquareIce.FullPlaneWalk.QuenchedJ1
