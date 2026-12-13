import SquareIce.Components.Crossings.OrderedRectangleCrossings
import SquareIce.TorusLimit.TorusHeightRepresentatives

/-!
# Ordered rectangle crossing events on zero-winding tori

We use the existing normalized torus height and actual uniform
zero-winding measure. The same rectangle boundary order determines the
event on the torus and on its periodic lift. In the size range below,
reduction modulo the period preserves the induced diagonal graph on the
rectangle, including both directions of the adjacency test.
-/

open Filter MeasureTheory Set Topology
open SquareIce.Environment.Torus

namespace SquareIce.TorusLimit

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings

/-- A torus diagonal is the reduction of one of the four unit diagonal steps. -/
def TorusDiagonalAdjacent (L : ℕ) (u v : Vertex L) : Prop :=
  ∃ step : Lattice, DiagonalAdjacent 0 step ∧ v = u + vertexMod L step

private lemma eq_of_cast_eq_of_abs_sub_lt {L : ℕ} {a b : ℤ}
    (hmod : (a : ZMod L) = (b : ZMod L)) (h : |b - a| < (L : ℤ)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hmod
  have habs : (b - a).natAbs < (L : ℤ).natAbs := by
    have hh : ((b - a).natAbs : ℤ) < (L : ℤ) := by
      simpa only [Int.abs_eq_natAbs] using h
    simpa only [Int.natAbs_natCast] using (Int.ofNat_lt.mp hh)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd habs)).symm

private lemma abs_sub_le_of_mem_crossingRectangle {x u v : Lattice} {n : ℕ} {d : Fin 4}
    (hu : integerToPlane u ∈ crossingRectangle x n d)
    (hv : integerToPlane v ∈ crossingRectangle x n d) :
    |v.1 - u.1| ≤ 48 * (n : ℤ) ∧ |v.2 - u.2| ≤ 48 * (n : ℤ) := by
  have hu' := mem_centeredFaceBox.mp (mem_centeredFaceBox_of_mem_crossingRectangle hu)
  have hv' := mem_centeredFaceBox.mp (mem_centeredFaceBox_of_mem_crossingRectangle hv)
  push_cast at hu' hv'
  simp only [abs_le]
  omega

/-- A period longer than the long side embeds the rectangle's vertices. -/
theorem injOn_vertexMod_crossingRectangle {L n : ℕ} {x : Lattice} {d : Fin 4}
    (hL : 48 * n < L) :
    InjOn (vertexMod L) {z | integerToPlane z ∈ crossingRectangle x n d} := by
  intro u hu v hv heq
  obtain ⟨h₁, h₂⟩ := abs_sub_le_of_mem_crossingRectangle hu hv
  have hL' : (48 : ℤ) * n < L := by exact_mod_cast hL
  exact Prod.ext (eq_of_cast_eq_of_abs_sub_lt (congrArg Prod.fst heq) (h₁.trans_lt hL'))
    (eq_of_cast_eq_of_abs_sub_lt (congrArg Prod.snd heq) (h₂.trans_lt hL'))

private lemma diagonalAdjacent_sub_iff (u v : Lattice) :
    DiagonalAdjacent 0 (v - u) ↔ DiagonalAdjacent u v := by
  simp only [DiagonalAdjacent, zero_add, zero_sub, sub_eq_iff_eq_add,
    ← sub_eq_add_neg, add_comm]

/-- The additional unit of margin excludes modular diagonals that would
join opposite sides of the rectangle through its exterior. -/
theorem torusDiagonalAdjacent_iff_of_mem_crossingRectangle {L n : ℕ} {x u v : Lattice}
    {d : Fin 4} (hL : 48 * n + 1 < L)
    (hu : integerToPlane u ∈ crossingRectangle x n d)
    (hv : integerToPlane v ∈ crossingRectangle x n d) :
    TorusDiagonalAdjacent L (vertexMod L u) (vertexMod L v) ↔ DiagonalAdjacent u v := by
  constructor
  · rintro ⟨s, hs, heq⟩
    rw [← vertexMod_add] at heq
    obtain ⟨h₁, h₂⟩ := abs_sub_le_of_mem_crossingRectangle hu hv
    have hs₁ : |s.1| = 1 := by
      rcases hs with h | h | h | h <;> subst s <;> norm_num
    have hs₂ : |s.2| = 1 := by
      rcases hs with h | h | h | h <;> subst s <;> norm_num
    have hL' : (48 : ℤ) * n + 1 < L := by exact_mod_cast hL
    have h₁' : |(u + s).1 - v.1| < (L : ℤ) := by
      rw [Prod.fst_add, show u.1 + s.1 - v.1 = -(v.1 - u.1) + s.1 by ring]
      exact (abs_add_le ..).trans_lt (by rw [abs_neg, hs₁]; omega)
    have h₂' : |(u + s).2 - v.2| < (L : ℤ) := by
      rw [Prod.snd_add, show u.2 + s.2 - v.2 = -(v.2 - u.2) + s.2 by ring]
      exact (abs_add_le ..).trans_lt (by rw [abs_neg, hs₂]; omega)
    have hvs : v = u + s := Prod.ext
      (eq_of_cast_eq_of_abs_sub_lt (congrArg Prod.fst heq) h₁')
      (eq_of_cast_eq_of_abs_sub_lt (congrArg Prod.snd heq) h₂')
    apply (diagonalAdjacent_sub_iff u v).mp
    simpa [hvs] using hs
  · intro h
    exact ⟨v - u, (diagonalAdjacent_sub_iff u v).mpr h, by
      rw [← vertexMod_add, show u + (v - u) = v by abel]⟩

/-- A signed path read in the torus diagonal graph. The integer vertices
are the specified lifts in the rectangle. At each projected vertex we
read the parity and spin from the descended zero-winding height. -/
def TorusSignedAgreementPath {L : ℕ} [NeZero L] (ω : ZeroWindingEnvironment L)
    (sign : ℤ) (path : List Lattice) : Prop :=
  path.Forall (fun z =>
    Even (torusHeight L ω.1 (vertexMod L z)) ∧
      signPow (torusHeight L ω.1 (vertexMod L z) / 2) = sign) ∧
  (path.map (vertexMod L)).IsChain (TorusDiagonalAdjacent L)

theorem torusSignedAgreementPath_iff {L n : ℕ} [NeZero L]
    (ω : ZeroWindingEnvironment L) {x : Lattice} {d : Fin 4} {sign : ℤ}
    {path : List Lattice} (hL : 48 * n + 1 < L)
    (hsupp : ∀ z ∈ path, integerToPlane z ∈ crossingRectangle x n d) :
    TorusSignedAgreementPath ω sign path ↔
      SignedAgreementPath (normalizedHeight (periodicLift ω.1)) sign path := by
  have hzero := normalizedHeight_zero (periodicLift ω.1)
  have hlip := normalizedHeight_oneLipschitz (periodicLift ω.1)
  have hpar (z : Lattice) : Even (normalizedHeight (periodicLift ω.1) z) ↔ EvenFace z := by
    refine ⟨fun he => ?_, even_height hzero hlip⟩
    rcases evenFace_or_oddFace z with hz | hz
    · exact hz
    · obtain ⟨a, ha⟩ := he
      obtain ⟨b, hb⟩ := odd_height hzero hlip hz
      omega
  unfold TorusSignedAgreementPath SignedAgreementPath
  simp only [torusHeight_vertexMod ω.1 ω.2, evenSpin, hpar, List.isChain_map]
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨hs, List.IsChain.imp_of_mem_imp ?_ hc⟩
    intro u v hu hv hadj
    obtain ⟨he, hu'⟩ := List.forall_iff_forall_mem.mp hs u hu
    have hv' := (List.forall_iff_forall_mem.mp hs v hv).2
    exact ⟨(torusDiagonalAdjacent_iff_of_mem_crossingRectangle hL
      (hsupp u hu) (hsupp v hv)).mp hadj, he, hu'.trans hv'.symm⟩
  · rintro ⟨hs, hc⟩
    refine ⟨hs, List.IsChain.imp_of_mem_imp ?_ hc⟩
    intro u v hu hv hadj
    exact (torusDiagonalAdjacent_iff_of_mem_crossingRectangle hL
      (hsupp u hu) (hsupp v hv)).mpr hadj.1

/-- Every prefix event, including each published even threshold, has the
same witnesses in the embedded torus rectangle and its periodic lift. -/
theorem torusHasOrderedCrossings_iff {L n : ℕ} [NeZero L]
    (ω : ZeroWindingEnvironment L) (x : Lattice) (d : Fin 4) (sign : ℤ) (m : ℕ)
    (hL : 48 * n + 1 < L) :
    HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x n d sign m ↔
      HasOrderedCrossings (normalizedHeight (periodicLift ω.1)) x n d sign m :=
  hasOrderedCrossingsOn_congr (fun _ _ hsupp => torusSignedAgreementPath_iff ω hL hsupp)

theorem le_actualOrderedCrossingZ_periodicLift_iff {L : ℕ} [NeZero L]
    (ω : ZeroWindingEnvironment L) (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ)
    (hL : 48 * crossingN t + 1 < L) :
    2 * j ≤ actualOrderedCrossingZ (periodicLift ω.1) x t d ↔
      HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x (crossingN t) d 1 (2 * j) :=
  (le_actualOrderedCrossingZ_iff _ x t d j).trans
    (torusHasOrderedCrossings_iff ω x d 1 (2 * j) hL).symm

/-- The event on actual environments for a prefix of length `m`. For the
published even threshold we take `sign = 1` and `m = 2 * j`. -/
def orderedCrossingEvent (x : Lattice) (t : ℝ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Set Environment :=
  {ω | HasOrderedCrossings (normalizedHeight ω) x (crossingN t) d sign m}

theorem isClopen_orderedCrossingEvent (x : Lattice) (t : ℝ) (d : Fin 4)
    (sign : ℤ) (m : ℕ) : IsClopen (orderedCrossingEvent x t d sign m) := by
  let box := centeredFaceBox x (24 * crossingN t)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let profiles : Set (box → ℤ) :=
    {a | HasOrderedCrossings (extend a) x (crossingN t) d sign m}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => continuous_normalizedHeight_int v)
  have heq : orderedCrossingEvent x t d sign m =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' profiles := by
    ext ω
    apply hasOrderedCrossings_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete profiles).preimage hrestrict

/-- Exact event probabilities for the actual finite uniform measure and
its image on full-plane environments. This holds for every term of the
positive-even sequence that contains the rectangle with the stated margin. -/
theorem zeroWindingProbability_orderedCrossingEvent (k : ℕ) (x : Lattice) (t : ℝ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) (hL : 48 * crossingN t + 1 < 2 * (k + 1)) :
    (zeroWindingProbability k : Measure Environment) (orderedCrossingEvent x t d sign m) =
      zeroWindingMeasure (2 * (k + 1)) {ω |
        HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x (crossingN t) d sign m} := by
  change Measure.map (fun ω : ZeroWindingEnvironment (2 * (k + 1)) => periodicLift ω.1)
    (zeroWindingMeasure (2 * (k + 1))) _ = _
  rw [Measure.map_apply (measurable_zeroWindingLift _) (isClopen_orderedCrossingEvent ..).2.measurableSet]
  congr 1
  ext ω
  exact (torusHasOrderedCrossings_iff ω x d sign m hL).symm

/-- The actual torus probabilities converge along the full sequence of
periods whenever the zero-winding sequence converges weakly. -/
theorem tendsto_zeroWinding_orderedCrossingEvent {π : ProbabilityMeasure Environment}
    (hlim : Tendsto zeroWindingProbability atTop (𝓝 π))
    (x : Lattice) (t : ℝ) (d : Fin 4) (sign : ℤ) (m : ℕ) :
    Tendsto (fun k => zeroWindingMeasure (2 * (k + 1)) {ω |
      HasOrderedCrossingsOn (TorusSignedAgreementPath ω) x (crossingN t) d sign m}) atTop
      (𝓝 ((π : Measure Environment) (orderedCrossingEvent x t d sign m))) := by
  have hC := isClopen_orderedCrossingEvent x t d sign m
  have h : Tendsto (fun k => (zeroWindingProbability k : Measure Environment)
      (orderedCrossingEvent x t d sign m)) atTop
      (𝓝 ((π : Measure Environment) (orderedCrossingEvent x t d sign m))) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim
      (by rw [hC.frontier_eq, measure_empty])
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (48 * crossingN t + 1)] with k hk
  exact zeroWindingProbability_orderedCrossingEvent k x t d sign m (by omega)

/-- The rectangle tail with prefactor two holds uniformly over bounded
short-side widths by packing the distinct starts. The rate depends on the
width bound `N`. This applies to every term of the zero-winding sequence. -/
theorem exists_orderedCrossing_tail_of_bounded_width (N : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ (μ : Measure Environment) [IsProbabilityMeasure μ]
      (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ), crossingN t ≤ N →
      μ {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} ≤ ENNReal.ofReal (2 * q ^ j) := by
  let q : ℝ := (2 : ℝ) ^ (-(24 * (N : ℝ) + 1)⁻¹)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq' : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (by positivity))
  refine ⟨q, hq, hq', fun μ _ x t d j hn => ?_⟩
  by_cases hj : j ≤ 24 * N + 1
  · have hM : (24 * (N : ℝ) + 1) ≠ 0 := by positivity
    have hpow : q ^ (24 * N + 1) = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast]
      unfold q
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast
      rw [neg_mul, inv_mul_cancel₀ hM, Real.rpow_neg_one]
    have hreal : (2 : ℝ)⁻¹ ≤ q ^ j := by
      rw [← hpow, ← Real.rpow_natCast, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hq hq'.le (by exact_mod_cast hj)
    calc
      μ {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (2 * q ^ j) := ENNReal.ofReal_le_ofReal (by linarith)
  · have hZ : {ω | 2 * j ≤ actualOrderedCrossingZ ω x t d} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hlen := ((le_actualOrderedCrossingZ_iff ω x t d j).mp h).length_le
      omega
    rw [hZ, measure_empty]
    exact bot_le

end SquareIce.TorusLimit
