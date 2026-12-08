import SquareIce.TorusLimit.DKKLMRectangleExteriorFiniteEnergy

set_option warningAsError true

/-!
# Periodic lifts make the full-plane rectangle exterior observe every spin

On an even-period E8 state, the spin at a torus residue can be read from any
planar representative. For every even residue and every source rectangle we
construct a period translate beyond the literal `n/5` buffer. Consequently
the full-plane `rectangleExteriorSpinField` determines every even torus spin.
Thus a genuine full exterior fibre on a periodic torus cannot leave a target
spin unread. Canonical-representative cylinders can be proper exterior events,
but must not be mistaken for those full fibres or used for macroscopic (333).
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.PeriodicObstruction

open InfiniteVolume ProjectedSignedLaw
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior

noncomputable section

variable {L : ℕ} [NeZero L]

/-- An explicit point in each source crossing rectangle, including the four
orientations. -/
lemma crossingRectangle_nonempty' (x : Lattice) (n : ℕ) (d : Fin 4) :
    (crossingRectangle x n d).Nonempty := by
  fin_cases d
  · refine ⟨Pick.toReal (x + ((n : ℤ), 0)), ?_⟩
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Pick.toReal, Components.integerToPlane]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · refine ⟨Pick.toReal (x + (0, (n : ℤ))), ?_⟩
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Pick.toReal, Components.integerToPlane]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · refine ⟨Pick.toReal (x + (-(n : ℤ), 0)), ?_⟩
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Pick.toReal, Components.integerToPlane]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  · refine ⟨Pick.toReal (x + (0, -(n : ℤ))), ?_⟩
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Pick.toReal, Components.integerToPlane]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

/-- **No even torus spin is hidden from the full-plane buffered exterior.**
A sufficiently large horizontal period translate has the same residue and is
at distance at least `n/5` from the actual source rectangle. -/
theorem exists_period_lift_mem_rectangleExteriorSupport (hL : Even L)
    (x : Lattice) (n : ℕ) (d : Fin 4) {v : Vertex L}
    (hv : EvenFace (vertexRep L v)) :
    ∃ z : Lattice, vertexMod L z = v ∧ z ∈ rectangleExteriorSupport x n d := by
  obtain ⟨k, hk⟩ := exists_nat_gt
    ((n : ℝ) / 5 + |(x.1 : ℝ)| + 24 * (n : ℝ) + |((vertexRep L v).1 : ℝ)|)
  let z : Lattice := vertexRep L v + (((k : ℤ) * (L : ℤ)), 0)
  have hmod : vertexMod L z = v := by
    have hp : vertexMod L (((k : ℤ) * (L : ℤ)), 0) = 0 := by
      simp [vertexMod]
    rw [show z = vertexRep L v + (((k : ℤ) * (L : ℤ)), 0) from rfl,
      vertexMod_add, hp, add_zero, vertexMod_vertexRep]
  have hLint : Even (L : ℤ) := by exact_mod_cast hL
  have hzEven : EvenFace z := by
    apply (evenFace_add_even_displacement (x := vertexRep L v)
      (z := (((k : ℤ) * (L : ℤ)), 0)) (hLint.mul_left (k : ℤ)) (by simp)).mpr hv
  have hL1_nat : 1 ≤ L := by
    have hpos := NeZero.pos L
    omega
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1_nat
  have hkL : (k : ℝ) ≤ (k : ℝ) * (L : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith
  have hzfirst : (n : ℝ) / 5 + ((x.1 : ℝ) + 24 * (n : ℝ)) <
      (Pick.toReal z).1 := by
    dsimp [z, Pick.toReal]
    push_cast
    have hxabs := le_abs_self (x.1 : ℝ)
    have hrabs := neg_abs_le ((vertexRep L v).1 : ℝ)
    nlinarith
  have hdist (y : ℝ × ℝ) (hy : y ∈ crossingRectangle x n d) :
      (n : ℝ) / 5 ≤ dist (Pick.toReal z) y := by
    obtain⟨hb₁, _hb₂⟩ := abs_coordinate_sub_le_of_mem_crossingRectangle hy
    rw [abs_le] at hb₁
    have hyfirst : y.1 ≤ (x.1 : ℝ) + 24 * (n : ℝ) := by linarith [hb₁.2]
    have hnonneg : 0 ≤ (Pick.toReal z).1 - y.1 := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) / 5 := by positivity
      nlinarith
    have hfirst : (n : ℝ) / 5 ≤ dist (Pick.toReal z).1 y.1 := by
      rw [Real.dist_eq, abs_of_nonneg hnonneg]
      nlinarith
    rw [Prod.dist_eq]
    exact hfirst.trans (le_max_left _ _)
  refine ⟨z, hmod, hzEven, (Metric.le_infDist (crossingRectangle_nonempty' x n d)).mpr ?_⟩
  intro y hy
  exact hdist y hy

/-- The even spin at every planar face is read from the corresponding torus
residue using the original E8 gauge height. -/
lemma evenSpin_gaugeHeight_apply (hL : Even L) (a : E8Environment L × Bool)
    {z : Lattice} (hz : EvenFace z) :
    evenSpin (gaugeHeight a) z = if torusSpin a (vertexMod L z) then 1 else -1 := by
  have hread := torusSpin_vertexMod hL a z
  simpa only [faceSpin, if_pos hz] using hread.symm

/-- **Full-exterior invariance.** Two E8 states with the same literal masked
rectangle-exterior field have exactly the same spin at every even torus face. -/
theorem torusSpin_eq_of_rectangleExteriorSpinField_eq (hL : Even L)
    (x : Lattice) (n : ℕ) (d : Fin 4) {a b : State L}
    (hst : rectangleExteriorSpinField (fun q : State L => gaugeHeight q.1) x n d a =
      rectangleExteriorSpinField (fun q : State L => gaugeHeight q.1) x n d b)
    {v : Vertex L} (hv : EvenFace (vertexRep L v)) :
    torusSpin a.1 v = torusSpin b.1 v := by
  obtain ⟨z, hmod, hz⟩ := exists_period_lift_mem_rectangleExteriorSupport hL x n d hv
  have hvalue := congrFun hst z
  simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos hz] at hvalue
  rw [evenSpin_gaugeHeight_apply hL a.1 hz.1,
    evenSpin_gaugeHeight_apply hL b.1 hz.1, hmod] at hvalue
  cases ha : torusSpin a.1 v <;> cases hb : torusSpin b.1 v <;> simp_all

/-- Every one-spin cylinder on an even torus face is measurable for the full
literal rectangle exterior sigma field, even when its canonical
representative is inside the rectangle. -/
theorem measurableSet_torusSpin_eq (hL : Even L) (x : Lattice) (n : ℕ) (d : Fin 4)
    {v : Vertex L} (hv : EvenFace (vertexRep L v)) (s : Bool) :
    MeasurableSet[rectangleExteriorSigma (fun a : State L => gaugeHeight a.1) x n d]
      {a : State L | torusSpin a.1 v = s} := by
  obtain ⟨z, hmod, hz⟩ := exists_period_lift_mem_rectangleExteriorSupport hL x n d hv
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{g : Lattice → ℤ | g z = if s then 1 else -1},
    (measurable_pi_apply z) (measurableSet_singleton _), ?_⟩
  ext a
  change rectangleExteriorSpinField (fun q : State L => gaugeHeight q.1) x n d a z =
    (if s then 1 else -1) ↔ torusSpin a.1 v = s
  simp only [rectangleExteriorSpinField, maskedEvenSpin, if_pos hz]
  rw [evenSpin_gaugeHeight_apply hL a.1 hz.1, hmod]
  cases hvspin : torusSpin a.1 v <;> cases hs : s <;> simp_all

/-- The full exterior observation therefore leaves precisely no even spin
coordinate unread on an even-period E8 carrier. -/
theorem not_all_lifts_not_mem_rectangleExteriorSupport (hL : Even L)
    (x : Lattice) (n : ℕ) (d : Fin 4) {v : Vertex L}
    (hv : EvenFace (vertexRep L v)) :
    ¬ (∀ z : Lattice, vertexMod L z = v → z ∉ rectangleExteriorSupport x n d) := by
  intro hnone
  obtain ⟨z, hmod, hz⟩ := exists_period_lift_mem_rectangleExteriorSupport hL x n d hv
  exact hnone z hmod hz

end

end SquareIce.TorusLimit.DKKLMAuxiliary.SignedOpenFiniteEnergy.SpinRaise.RectangleExterior.PeriodicObstruction
