import SquareIce.Probability.Trajectories.CadlagSingleJumpTimeChange

/-!
# Finite-knot approximation from half-open cell oscillation

A finite list of jump times and right values determines a càdlàg path, with no
ordering or distinctness requirement on the knots.  The recursive cell error
below compares the original path with the value used by that path on every
half-open cell.  It gives a uniform `J₁` estimate through the identity time
change, not merely pointwise coordinate convergence.

The remaining approximation problem for an arbitrary càdlàg path is exactly to
choose knots whose cell errors tend to zero.  In particular, this file does not
assume that a path has finitely many jumps, and does not claim to construct those
knots measurably for the square-ice process.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- The left endpoint of the literal horizon. -/
private def horizonZero (U : ℝ≥0) : Horizon U :=
  ⟨0, ⟨le_rfl, U.property⟩⟩

/-- Prefix a càdlàg path by a constant left value at one knot. -/
private def prefixStep {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (p : Horizon U) (l : E) (y : CadlagInterval U E) : CadlagInterval U E where
  val t := if t < p then l else y t
  property := by
    constructor
    · intro t
      by_cases htp : t < p
      · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (if_pos htp)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htp)] with s hs
        change s < p at hs
        exact if_pos hs
      · have hpt : p ≤ t := not_lt.mp htp
        refine (y.property.1 t).congr_of_eventuallyEq ?_ (if_neg htp)
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hps : ¬ s < p := not_lt.mpr (hpt.trans hs.le)
        exact if_neg hps
    · intro t
      rcases lt_trichotomy t p with htp | htp | hpt
      · refine ⟨l, (tendsto_congr' ?_).2 tendsto_const_nhds⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htp)] with s hs
        change s < p at hs
        exact if_pos hs
      · subst p
        refine ⟨l, (tendsto_congr' ?_).2 tendsto_const_nhds⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        change s < t at hs
        exact if_pos hs
      · obtain ⟨m, hm⟩ := y.property.2 t
        refine ⟨m, (tendsto_congr' ?_).2 hm⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpt)] with s hs
        change p < s at hs
        exact if_neg (not_lt.mpr hs.le)

@[simp] private lemma prefixStep_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (p : Horizon U) (l : E) (y : CadlagInterval U E) (t : Horizon U) :
    prefixStep p l y t = if t < p then l else y t := rfl

/-- The càdlàg path with left value `l` and the listed knot/right-value pairs.
Repeated and unsorted knots are accepted: later pairs simply act on the path
already constructed, so no finite-jump assumption on the input path is hidden
in this construction. -/
def finiteKnotPath {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (l : E) : List (Horizon U × E) → CadlagInterval U E
  | [] => CadlagInterval.ofContinuous U (fun _ => l) continuous_const
  | (p, r) :: zs => prefixStep p l (finiteKnotPath r zs)

@[simp] lemma finiteKnotPath_nil_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (l : E) (t : Horizon U) : finiteKnotPath (U := U) l [] t = l := rfl

@[simp] lemma finiteKnotPath_cons_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (p : Horizon U) (l r : E) (zs : List (Horizon U × E)) (t : Horizon U) :
    finiteKnotPath l ((p, r) :: zs) t =
      if t < p then l else finiteKnotPath r zs t := rfl

/-- Cell error relative to an active left endpoint `a`.  On the initial cell,
`x` is compared with `l`; after a knot `p`, the active endpoint is `max a p`
and the comparison value is the new right value. -/
private def knotCellBoundFrom {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (a : Horizon U) (l : E) :
    List (Horizon U × E) → ℝ≥0∞ → Prop
  | [], η => ∀ t, a ≤ t → boundedEDist (x t) l ≤ η
  | (p, r) :: zs, η =>
      (∀ t, a ≤ t → t < p → boundedEDist (x t) l ≤ η) ∧
        knotCellBoundFrom x (max a p) r zs η

/-- The half-open-cell oscillation gate for `finiteKnotPath`.  The third
argument is the prescribed uniform error; no time reparametrization is needed
beyond the identity for this estimate. -/
def FiniteKnotCellBound {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (l : E) (zs : List (Horizon U × E))
    (η : ℝ≥0∞) : Prop :=
  knotCellBoundFrom x (horizonZero U) l zs η

private lemma boundedEDist_finiteKnotPath_of_boundFrom
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (a : Horizon U) (l : E)
    (zs : List (Horizon U × E)) (η : ℝ≥0∞)
    (h : knotCellBoundFrom x a l zs η) (t : Horizon U) (ha : a ≤ t) :
    boundedEDist (x t) (finiteKnotPath l zs t) ≤ η := by
  induction zs generalizing a l with
  | nil => exact h t ha
  | cons z zs ih =>
      rcases z with ⟨p, r⟩
      by_cases htp : t < p
      · rw [finiteKnotPath_cons_apply, if_pos htp]
        exact h.1 t ha htp
      · have hpt : p ≤ t := not_lt.mp htp
        rw [finiteKnotPath_cons_apply, if_neg htp]
        exact ih (max a p) r h.2 (max_le ha hpt)

/-- A finite half-open-cell error is a uniform `J₁` error, with zero time
distortion.  This applies to paths with infinitely many jumps whenever the
stated finite-cell gate is available; shrinking jumps below the chosen cell
error need not be enumerated. -/
theorem j1EDist_finiteKnotPath_le {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (l : E) (zs : List (Horizon U × E)) (η : ℝ≥0∞)
    (h : FiniteKnotCellBound x l zs η) :
    j1EDist x (finiteKnotPath l zs) ≤ η := by
  calc
    j1EDist x (finiteKnotPath l zs) ≤
        distortion x (finiteKnotPath l zs) (OrderIso.refl _) := iInf_le _ _
    _ = pathDistortion x (finiteKnotPath l zs) (OrderIso.refl _) := by
      simp [distortion, timeDistortion]
    _ ≤ η := by
      refine iSup_le fun t => ?_
      exact boundedEDist_finiteKnotPath_of_boundFrom x (horizonZero U) l zs η h t t.property.1

/-- The finite-knot path formed by sampling `x` at zero and at every listed
knot. -/
def sampledFiniteKnotPath {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (x : CadlagInterval U E) (ps : List (Horizon U)) : CadlagInterval U E :=
  finiteKnotPath (x (horizonZero U)) (ps.map fun p => (p, x p))

/-- Sampled finite-knot specialization of the exact cell-to-`J₁` estimate. -/
theorem j1EDist_sampledFiniteKnotPath_le
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (ps : List (Horizon U)) (η : ℝ≥0∞)
    (h : FiniteKnotCellBound x (x ⟨0, ⟨le_rfl, U.property⟩⟩) (ps.map fun p => (p, x p)) η) :
    j1EDist x (sampledFiniteKnotPath x ps) ≤ η :=
  j1EDist_finiteKnotPath_le x (x (horizonZero U)) (ps.map fun p => (p, x p)) η h

/-- Uniform `J₁` convergence from any sequence of finite-knot constructions
whose cell errors tend to zero.  The knots and values may vary arbitrarily
with `n`; collisions are allowed and no finite-jump structure is imposed on
`x`. -/
theorem tendsto_finiteKnotPath_of_cellBound
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (l : ℕ → E)
    (zs : ℕ → List (Horizon U × E)) (η : ℕ → ℝ≥0∞)
    (hbound : ∀ n, FiniteKnotCellBound x (l n) (zs n) (η n))
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => finiteKnotPath (l n) (zs n)) atTop (𝓝 x) := by
  apply tendsto_iff_edist_tendsto_0.2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hη
  · intro n
    exact bot_le
  · intro n
    change j1EDist (finiteKnotPath (l n) (zs n)) x ≤ η n
    rw [j1EDist_comm]
    exact j1EDist_finiteKnotPath_le x (l n) (zs n) (η n) (hbound n)

/-- Sampled form of finite-knot `J₁` convergence. -/
theorem tendsto_sampledFiniteKnotPath_of_cellBound
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (ps : ℕ → List (Horizon U)) (η : ℕ → ℝ≥0∞)
    (hbound : ∀ n, FiniteKnotCellBound x (x ⟨0, ⟨le_rfl, U.property⟩⟩)
      ((ps n).map fun p => (p, x p)) (η n))
    (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun n => sampledFiniteKnotPath x (ps n)) atTop (𝓝 x) :=
  tendsto_finiteKnotPath_of_cellBound x (fun _ => x (horizonZero U))
    (fun n => (ps n).map fun p => (p, x p)) η hbound hη


/-! ## Existence of the cell-small partitions -/

/-- The right endpoint of the literal horizon. -/
private def horizonRight (U : ℝ≥0) : Horizon U :=
  ⟨(U : ℝ), ⟨U.property, le_rfl⟩⟩

/-- Half-open local cell bounds up to `b`; every listed knot is before `b`. -/
private def localKnotCellBound {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (b a : Horizon U) (l : E) :
    List (Horizon U × E) → ℝ≥0∞ → Prop
  | [], η => ∀ t, a ≤ t → t < b → boundedEDist (x t) l ≤ η
  | (p, r) :: zs, η =>
      p < b ∧
        (∀ t, a ≤ t → t < p → boundedEDist (x t) l ≤ η) ∧
          localKnotCellBound x b (max a p) r zs η

/-- Existence of a finite partition controlling all half-open cells before `b`. -/
private def ApproximatesTo {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (b : Horizon U) (η : ℝ≥0∞) : Prop :=
  ∃ l zs, localKnotCellBound x b (horizonZero U) l zs η

/-- Appending one controlled half-open cell preserves local approximation. -/
private lemma extend_localKnotCellBound
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    {x : CadlagInterval U E} {b c a : Horizon U} {l m : E}
    {zs : List (Horizon U × E)} {η : ℝ≥0∞}
    (h : localKnotCellBound x b a l zs η) (hbc : b < c)
    (hnew : ∀ t, b ≤ t → t < c → boundedEDist (x t) m ≤ η) :
    localKnotCellBound x c a l (zs ++ [(b, m)]) η := by
  induction zs generalizing a l with
  | nil =>
      refine ⟨hbc, ?_, ?_⟩
      · intro t ha htb
        exact h t ha htb
      · intro t ht htc
        exact hnew t ((le_max_right a b).trans ht) htc
  | cons z zs ih =>
      rcases z with ⟨p, r⟩
      refine ⟨h.1.trans hbc, h.2.1, ?_⟩
      exact ih h.2.2

/-- Convert half-open control on the entire horizon to the global cell gate by
appending the actual right-endpoint value. -/
private lemma knotCellBoundFrom_of_local_right
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    {x : CadlagInterval U E} {a : Horizon U} {l : E}
    {zs : List (Horizon U × E)} {η : ℝ≥0∞}
    (h : localKnotCellBound x (horizonRight U) a l zs η) :
    knotCellBoundFrom x a l (zs ++ [(horizonRight U, x (horizonRight U))]) η := by
  induction zs generalizing a l with
  | nil =>
      refine ⟨h, ?_⟩
      intro t ht
      have htR : horizonRight U ≤ t := (le_max_right a _).trans ht
      have het : t = horizonRight U := by
        apply Subtype.ext
        exact le_antisymm t.property.2 htR
      subst t
      rw [boundedEDist_self]
      exact bot_le
  | cons z zs ih =>
      rcases z with ⟨p, r⟩
      exact ⟨h.2.1, ih h.2.2⟩

private lemma boundedEDist_le_of_edist_lt
    {E : Type*} [PseudoEMetricSpace E] {u v : E} {η : ℝ≥0∞}
    (h : edist u v < η) : boundedEDist u v ≤ η :=
  (min_le_right _ _).trans h.le

private lemma approximatesTo_zero {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) (η : ℝ≥0∞) :
    ApproximatesTo x (horizonZero U) η := by
  refine ⟨x (horizonZero U), [], ?_⟩
  intro t ht htz
  exact (not_lt_of_ge ht htz).elim

/-- Every bounded-horizon càdlàg path admits finite half-open partitions with
arbitrarily small cell error.  Right limits extend good partitions and left
limits close the good set at its supremum. -/
private lemma approximatesTo_right {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) {η : ℝ≥0∞} (hη : 0 < η) :
    ApproximatesTo x (horizonRight U) η := by
  let S : Set (Horizon U) := {b | ApproximatesTo x b η}
  let T : Set ℝ := (fun b : Horizon U => (b : ℝ)) '' S
  have hzero : horizonZero U ∈ S := approximatesTo_zero x η
  have hTne : T.Nonempty := ⟨0, ⟨horizonZero U, hzero, rfl⟩⟩
  have hTbdd : BddAbove T := by
    refine ⟨(U : ℝ), ?_⟩
    rintro y ⟨b, hb, rfl⟩
    exact b.property.2
  let r : ℝ := sSup T
  have hr0 : 0 ≤ r := by
    exact le_csSup hTbdd ⟨horizonZero U, hzero, rfl⟩
  have hrU : r ≤ (U : ℝ) := by
    apply csSup_le hTne
    rintro y ⟨b, hb, rfl⟩
    exact b.property.2
  let s : Horizon U := ⟨r, hr0, hrU⟩
  have hsS : s ∈ S := by
    by_cases hs0 : s = horizonZero U
    · simpa [hs0] using hzero
    · have hspos : horizonZero U < s := by
        exact lt_of_le_of_ne s.property.1 (Ne.symm hs0)
      obtain ⟨L, hL⟩ := x.property.2 s
      have hev : {t | x t ∈ Metric.eball L η} ∈ 𝓝[<] s :=
        hL.eventually (Metric.eball_mem_nhds L hη)
      obtain ⟨a, ha, hwindow⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hspos).1 hev
      have har : (a : ℝ) < sSup T := ha
      obtain ⟨y, hy, hay⟩ := exists_lt_of_lt_csSup hTne har
      rcases hy with ⟨b, hbS, rfl⟩
      have hab : a < b := hay
      by_cases hbs : b = s
      · simpa [← hbs] using hbS
      · have hbsle : b ≤ s := le_csSup hTbdd ⟨b, hbS, rfl⟩
        have hbslt : b < s := lt_of_le_of_ne hbsle hbs
        rcases hbS with ⟨l, zs, hfine⟩
        refine ⟨l, zs ++ [(b, L)], extend_localKnotCellBound hfine hbslt ?_⟩
        intro t hbt hts
        exact boundedEDist_le_of_edist_lt (hwindow ⟨hab.trans_le hbt, hts⟩)
  have hsright : s = horizonRight U := by
    by_contra hne
    have hsR : s < horizonRight U := by
      apply lt_of_le_of_ne _ hne
      exact s.property.2
    have hev : {t | x t ∈ Metric.eball (x s) η} ∈ 𝓝[>] s :=
      (x.property.1 s).eventually (Metric.eball_mem_nhds (x s) hη)
    obtain ⟨c, hsc, hwindow⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsR).1 hev
    rcases hsS with ⟨l, zs, hfine⟩
    have hcS : c ∈ S := by
      refine ⟨l, zs ++ [(s, x s)], extend_localKnotCellBound hfine hsc ?_⟩
      intro t hst htc
      by_cases hts : t = s
      · subst t
        rw [boundedEDist_self]
        exact bot_le
      · have hst' : s < t := lt_of_le_of_ne hst (Ne.symm hts)
        exact boundedEDist_le_of_edist_lt (hwindow ⟨hst', htc⟩)
    have hcs : c ≤ s := le_csSup hTbdd ⟨c, hcS, rfl⟩
    exact (not_le_of_gt hsc) hcs
  rw [← hsright]
  exact hsS

/-- Unconditional finite-knot approximation at every positive extended-metric
error.  No finite-jump or separability premise occurs. -/
theorem exists_finiteKnotCellBound
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ l zs, FiniteKnotCellBound x l zs η := by
  rcases approximatesTo_right x hη with ⟨l, zs, hfine⟩
  exact ⟨l, zs ++ [(horizonRight U, x (horizonRight U))],
    knotCellBoundFrom_of_local_right hfine⟩

/-- Consequently every càdlàg path is a genuine `J₁` limit of finite-knot
càdlàg paths.  The choices produce a pathwise approximation; they do not prove
measurable selection of the knots or values for square ice. -/
theorem exists_tendsto_finiteKnotPath
    {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (x : CadlagInterval U E) :
    ∃ (l : ℕ → E) (zs : ℕ → List (Horizon U × E)),
      Tendsto (fun n => finiteKnotPath (l n) (zs n)) atTop (𝓝 x) := by
  let ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((n : ℝ) + 1)⁻¹)
  have hε : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    exact ENNReal.ofReal_pos.mpr (by positivity)
  choose l zs hbound using fun n => exists_finiteKnotCellBound x (hε n)
  refine ⟨l, zs, tendsto_finiteKnotPath_of_cellBound x l zs ε hbound ?_⟩
  have hr : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
    have hadd := tendsto_atTop_add_const_right atTop (1 : ℝ) hnat
    have h := tendsto_inv_atTop_zero.comp hadd
    simpa only [Function.comp_def] using h
  simpa [ε] using ENNReal.tendsto_ofReal hr

end
end SquareIce.FullPlaneWalk.QuenchedJ1
