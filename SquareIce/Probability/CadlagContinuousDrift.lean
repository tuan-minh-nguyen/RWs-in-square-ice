import SquareIce.Probability.QuenchedJ1Evaluation

/-!
# Adding a fixed continuous drift to a bounded `J₁` path

Pointwise addition of a fixed continuous path is continuous for the genuine
bounded-horizon Skorokhod topology.  The same time change is used for both
paths; Heine--Cantor controls the drift after that time change uniformly on the
compact horizon.  No second-countability assumption on path space is used.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- Pointwise addition of bounded càdlàg paths. -/
def CadlagInterval.add {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    [Add E] [ContinuousAdd E] (x y : CadlagInterval U E) : CadlagInterval U E where
  val := fun t => x t + y t
  property := by
    constructor
    · intro t
      exact (x.property.1 t).add (y.property.1 t)
    · intro t
      obtain ⟨lx, hx⟩ := x.property.2 t
      obtain ⟨ly, hy⟩ := y.property.2 t
      exact ⟨lx + ly, hx.add hy⟩

@[simp] theorem CadlagInterval.add_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    [Add E] [ContinuousAdd E] (x y : CadlagInterval U E) (t : Horizon U) :
    CadlagInterval.add x y t = x t + y t := rfl

/-- Add a fixed continuous drift to a bounded càdlàg path. -/
def CadlagInterval.addContinuous {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    [Add E] [ContinuousAdd E] (x : CadlagInterval U E)
    (g : Horizon U → E) (hg : Continuous g) : CadlagInterval U E :=
  CadlagInterval.add x (CadlagInterval.ofContinuous U g hg)

@[simp] theorem CadlagInterval.addContinuous_apply {U : ℝ≥0} {E : Type*}
    [TopologicalSpace E] [Add E] [ContinuousAdd E] (x : CadlagInterval U E)
    (g : Horizon U → E) (hg : Continuous g) (t : Horizon U) :
    CadlagInterval.addContinuous x g hg t = x t + g t := rfl

/-- Truncated distances split under addition in a seminormed group. -/
theorem boundedEDist_add_add_le {E : Type*} [SeminormedAddCommGroup E]
    (a b c d : E) :
    boundedEDist (a + c) (b + d) ≤ boundedEDist a b + boundedEDist c d := by
  calc
    boundedEDist (a + c) (b + d) ≤
        boundedEDist (a + c) (b + c) + boundedEDist (b + c) (b + d) :=
      boundedEDist_triangle _ _ _
    _ = boundedEDist a b + boundedEDist c d := by
      simp only [boundedEDist, edist_add_right, edist_add_left]

/-- Formation of `x + g` is continuous in `x` for the genuine bounded `J₁`
topology whenever `g` is continuous.  Continuity of `g`, rather than a global
Lipschitz bound, supplies the uniform estimate after a small time change. -/
theorem continuous_addContinuous {U : ℝ≥0} {E : Type*} [NormedAddCommGroup E]
    (g : Horizon U → E) (hg : Continuous g) :
    Continuous (fun x : CadlagInterval U E => CadlagInterval.addContinuous x g hg) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [EMetric.continuousAt_iff']
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  have hηtop : η ≠ ∞ := ne_top_of_lt hηε
  have hhalf : 0 < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
  have hhalflt : η / 2 < η := ENNReal.half_lt_self hη.ne' hηtop
  obtain ⟨δ, hδ, hδg⟩ := EMetric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hg) (η / 2) hhalf
  let r := min δ (min (η / 2) 1)
  have hr : 0 < r := lt_min hδ (lt_min hhalf zero_lt_one)
  have hrδ : r ≤ δ := min_le_left _ _
  have hrhalf : r ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrone : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [EMetric.tendsto_nhds.mp continuousAt_id r hr] with y hy
  obtain ⟨e, he⟩ : ∃ e : TimeChange U, distortion y x e < r := by
    apply iInf_lt_iff.mp
    exact hy
  have htime : timeDistortion e < η / 2 := by
    exact ((le_max_left _ _).trans_lt he).trans_le hrhalf
  have hpath : pathDistortion
      (CadlagInterval.addContinuous y g hg)
      (CadlagInterval.addContinuous x g hg) e ≤ η := by
    rw [← ENNReal.add_halves η]
    refine iSup_le fun t => ?_
    have hyt : boundedEDist (y t) (x (e t)) < η / 2 := by
      calc
        boundedEDist (y t) (x (e t)) ≤ pathDistortion y x e :=
          le_iSup (fun s => boundedEDist (y s) (x (e s))) t
        _ ≤ distortion y x e := le_max_right _ _
        _ < r := he
        _ ≤ η / 2 := hrhalf
    have het : boundedEDist (e t) t < r := by
      calc
        boundedEDist (e t) t ≤ timeDistortion e :=
          le_iSup (fun s => boundedEDist (e s) s) t
        _ < r := ((le_max_left _ _).trans_lt he)
    have het' : edist (e t) t < δ :=
      (edist_lt_of_boundedEDist_lt hrone het).trans_le hrδ
    have hgt : boundedEDist (g t) (g (e t)) < η / 2 := by
      calc
        boundedEDist (g t) (g (e t)) ≤ edist (g t) (g (e t)) := min_le_right _ _
        _ = edist (g (e t)) (g t) := edist_comm _ _
        _ < η / 2 := hδg het'
    calc
      boundedEDist (CadlagInterval.addContinuous y g hg t)
          (CadlagInterval.addContinuous x g hg (e t)) ≤
          boundedEDist (y t) (x (e t)) + boundedEDist (g t) (g (e t)) := by
        simpa only [CadlagInterval.addContinuous_apply] using
          boundedEDist_add_add_le (y t) (x (e t)) (g t) (g (e t))
      _ ≤ η / 2 + η / 2 := (ENNReal.add_lt_add hyt hgt).le
  change j1EDist (CadlagInterval.addContinuous y g hg)
    (CadlagInterval.addContinuous x g hg) < ε
  calc
    j1EDist (CadlagInterval.addContinuous y g hg)
        (CadlagInterval.addContinuous x g hg) ≤
        distortion (CadlagInterval.addContinuous y g hg)
          (CadlagInterval.addContinuous x g hg) e := iInf_le _ _
    _ ≤ η := max_le (htime.le.trans hhalflt.le) hpath
    _ < ε := hηε

/-- Strong measurability is preserved by adding a fixed continuous drift. -/
theorem stronglyMeasurable_addContinuous {Ω E : Type*} [MeasurableSpace Ω]
    {T : ℝ≥0} [NormedAddCommGroup E] {X : Ω → CadlagInterval T E}
    (hX : StronglyMeasurable X) (g : Horizon T → E) (hg : Continuous g) :
    StronglyMeasurable (fun ω => CadlagInterval.addContinuous (X ω) g hg) :=
  (continuous_addContinuous g hg).comp_stronglyMeasurable hX

/-- The constant path on the zero horizon, as a function of its sole value. -/
def CadlagInterval.constZeroHorizon {E : Type*} [TopologicalSpace E] (v : E) :
    CadlagInterval 0 E :=
  CadlagInterval.ofContinuous 0 (fun _ => v) continuous_const

@[simp] theorem CadlagInterval.constZeroHorizon_apply {E : Type*} [TopologicalSpace E]
    (v : E) (t : Horizon 0) : CadlagInterval.constZeroHorizon v t = v := rfl

/-- The sole-value embedding on the zero horizon is uniformly continuous for
`J₁`; the identity time change gives exactly the value error. -/
theorem uniformContinuous_constZeroHorizon {E : Type*} [PseudoMetricSpace E] :
    UniformContinuous (CadlagInterval.constZeroHorizon : E → CadlagInterval 0 E) := by
  rw [EMetric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun {a b} hab => ?_⟩
  letI : Nonempty (Horizon 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
  change j1EDist (CadlagInterval.constZeroHorizon a)
    (CadlagInterval.constZeroHorizon b) < ε
  calc
    j1EDist (CadlagInterval.constZeroHorizon a)
        (CadlagInterval.constZeroHorizon b) ≤
        distortion (CadlagInterval.constZeroHorizon a)
          (CadlagInterval.constZeroHorizon b) (OrderIso.refl _) := iInf_le _ _
    _ = boundedEDist a b := by
      simp [distortion, timeDistortion, pathDistortion]
    _ ≤ edist a b := min_le_right _ _
    _ < ε := hab

end
end SquareIce.FullPlaneWalk.QuenchedJ1
