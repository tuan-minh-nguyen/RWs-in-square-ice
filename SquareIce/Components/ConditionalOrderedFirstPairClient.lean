import SquareIce.Components.ConditionalOrderedFirstPair
import SquareIce.Components.ActualCircuitRectangleArcsClient
import SquareIce.Components.ZeroWindingFibreFiniteEnergy

set_option autoImplicit false
set_option warningAsError true

/-!
# Proper exterior conditioning and non-vacuity clients

The finite client uses the actual six-configuration normalized period-two
height ensemble.  Its conditioning event is a proper four-configuration spin
cylinder based at `(1,25)`, which lies beyond the east rectangle's `1/5`
buffer at `x = 0`, `n = 1`.  The event is proved measurable for the exact
`rectangleExteriorSigma`.  A separate accepted charged-height client proves
that the literal first-pair ordered event is not globally vacuous.
-/

open scoped BigOperators ENNReal
open MeasureTheory Set
open scoped Classical
namespace SquareIce.CrossingFirstMoment.OrderedFirstPair.Client

open SquareIce Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.CrossingFirstMoment
open SquareIce.CrossingFirstMoment.TwoTorus
open SquareIce.UnpinnedDKKLM.FullPlaneConditional
open SquareIce.TorusLimit
open SquareIce.TorusLimit.ChargedFrozenFibre
open SquareIce.TorusLimit.DKKLMAuxiliary.WindingNonMeasurability

noncomputable section

/-- The proper conditioning event in the actual two-torus height ensemble. -/
def centerZeroEvent : Set (TorusHeight 2) := {h | TwoTorus.center h = 0}

instance twoTorusMeasurableSpace : MeasurableSpace (TorusHeight 2) := ⊤

/-- The remote even face used to generate the conditioning event. -/
def exteriorFace : Lattice := (1, 25)

/-- Read a normalized periodic height as a full-plane height function. -/
def twoTorusPlaneHeight (h : TorusHeight 2) : Lattice → ℤ := h.1.1

instance centerZeroEventFintype : Fintype centerZeroEvent :=
  Fintype.ofFinite centerZeroEvent

instance torusHeightTwoNonempty : Nonempty (TorusHeight 2) :=
  ⟨patternHeight .pp0⟩

instance centerZeroEventNonempty : Nonempty centerZeroEvent :=
  ⟨⟨patternHeight .pp0, by
    change (patternHeight .pp0).1.1 (1, 1) = 0
    simpa [Pattern.d] using patternHeight_d .pp0⟩⟩

/-- The selected face is even and at distance at least one from the literal
unit east rectangle; in particular it passes the strict `1/5` buffer test. -/
theorem exteriorFace_mem_rectangleExteriorSupport :
    exteriorFace ∈ rectangleExteriorSupport (0 : Lattice) 1 0 := by
  have hrect : (crossingRectangle (0 : Lattice) 1 0).Nonempty := by
    refine ⟨Pick.toReal (1, 0), ?_⟩
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Components.integerToPlane, Pick.toReal]
  have hdist : (1 : ℝ) ≤ Metric.infDist (Pick.toReal exteriorFace)
      (crossingRectangle (0 : Lattice) 1 0) := by
    apply (Metric.le_infDist hrect).mpr
    intro y hy
    have hy' := hy
    norm_num [crossingRectangle, crossingRectangleE, mem_translatedRectangle,
      Components.integerToPlane, Pick.toReal] at hy'
    have hsecond : (1 : ℝ) ≤ dist (25 : ℝ) y.2 := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hy'.2.2])]
      linarith [hy'.2.2]
    norm_num [exteriorFace, Pick.toReal, Prod.dist_eq]
    exact Or.inr hsecond
  refine ⟨?_, ?_⟩
  · norm_num [exteriorFace, EvenFace]
  · norm_num [exteriorFace]
    exact (by linarith : (1 : ℝ) / 5 ≤ 1) |>.trans hdist

/-- At the remote face, positivity of the selected spin is exactly the
centre-zero event. -/
theorem spin_exteriorFace_iff_center_zero (h : TorusHeight 2) :
    evenSpin h.1.1 exteriorFace = 1 ↔ TwoTorus.center h = 0 := by
  have he : EvenFace exteriorFace := by
    norm_num [exteriorFace, EvenFace]
  have hvm : vertexMod 2 exteriorFace = vertexMod 2 (1, 1) := by
    norm_num [exteriorFace, vertexMod]; decide
  have hvpp : (patternHeight .pp2).1.1 exteriorFace = 2 := by
    calc
      (patternHeight .pp2).1.1 exteriorFace = (patternHeight .pp2).1.1 (1, 1) :=
        torusHeight_apply_of_vertexMod_eq 2 hvm
      _ = 2 := by rw [patternHeight_d]; rfl
  rcases spin_dichotomy exteriorFace with htriv | hc
  · have hone := htriv (patternHeight .pp2) he
    rw [evenSpin, hvpp] at hone
    norm_num [signPow] at hone
  · constructor
    · intro hs
      exact (hc h).mp (fun _he => hs)
    · intro hz
      exact (hc h).mpr hz he

/-- The proper cylinder is measurable in the exact exterior sigma field from
`FullPlaneConditional.ConditionalInput.rectangle`. -/
theorem measurable_centerZeroEvent :
    MeasurableSet[rectangleExteriorSigma twoTorusPlaneHeight 0 1 0]
      centerZeroEvent := by
  apply MeasurableSpace.measurableSet_comap.mpr
  refine ⟨{g : Lattice → ℤ | g exteriorFace = 1}, ?_, ?_⟩
  · exact (measurable_pi_apply exteriorFace) (measurableSet_singleton 1)
  · ext h
    change (if exteriorFace ∈ rectangleExteriorSupport (0 : Lattice) 1 0 then
      evenSpin (twoTorusPlaneHeight h) exteriorFace else 0) = 1 ↔ TwoTorus.center h = 0
    rw [if_pos exteriorFace_mem_rectangleExteriorSupport]
    exact spin_exteriorFace_iff_center_zero h

/-- Its mass under the actual finite uniform height law is exactly `4/6`. -/
theorem uniform_centerZeroEvent_mass :
    (PMF.uniformOfFintype (TorusHeight 2)).toMeasure centerZeroEvent =
      (4 : ℝ≥0∞) / 6 := by
  classical
  rw [PMF.toMeasure_uniformOfFintype_apply centerZeroEvent trivial]
  have hc : Fintype.card centerZeroEvent = 4 := by
    let e : centerZeroEvent ≃ {p : Pattern // p.d = 0} := centerZeroEquiv
    calc
      Fintype.card centerZeroEvent = Fintype.card {p : Pattern // p.d = 0} :=
        Fintype.card_congr e
      _ = 4 := by decide +kernel
  rw [hc, card_torusHeightTwo]
  norm_num

theorem uniform_centerZeroEvent_mass_pos :
    0 < (PMF.uniformOfFintype (TorusHeight 2)).toMeasure centerZeroEvent := by
  rw [uniform_centerZeroEvent_mass]
  norm_num

/-- The event is not the whole ensemble: the `pp2` pattern has centre two. -/
theorem centerZeroEvent_ne_univ : centerZeroEvent ≠ Set.univ := by
  intro heq
  have hh : patternHeight .pp2 ∈ centerZeroEvent := by
    rw [heq]
    exact Set.mem_univ _
  change TwoTorus.center (patternHeight .pp2) = 0 at hh
  change (patternHeight .pp2).1.1 (1, 1) = 0 at hh
  have hd : (patternHeight .pp2).1.1 (1, 1) = 2 := by
    simpa [Pattern.d] using patternHeight_d .pp2
  rw [hd] at hh
  norm_num at hh

/-- Conditioned finite energy on the proper cylinder.  On this carrier every
selected-spin constraint is either automatic or is the conditioning event;
the deliberately nonsharp constant two avoids replacing the general estimate
by an empty-event shortcut. -/
theorem centerZero_leftBoundaryPlusBranching (x : Lattice) (n : ℕ) :
    LeftBoundaryPlusBranching
      (fun h : centerZeroEvent => twoTorusPlaneHeight h.1) x n 2 := by
  classical
  let p : centerZeroEvent → {u // u ∈ eastLeftBoundary x n} → Prop :=
    fun h j => EvenFace j.1 → evenSpin (twoTorusPlaneHeight h.1) j.1 = 1
  change HasPlusBranching p 2
  have hp (h : centerZeroEvent) (j : {u // u ∈ eastLeftBoundary x n}) : p h j := by
    rcases spin_dichotomy j.1 with htriv | hc
    · exact fun he => htriv h.1 he
    · exact (hc h.1).mpr h.2
  intro s i _hi
  rw [← plusSet_insert]
  have hplus (t : Finset {u // u ∈ eastLeftBoundary x n}) :
      plusSet p t = Finset.univ := by
    ext h
    simp only [mem_plusSet, Finset.mem_univ, iff_true]
    exact fun j _hj => hp h j
  rw [hplus, hplus, Finset.card_univ]
  exact Nat.le_mul_of_pos_left _ (by norm_num)

/-- The normalized conditional first-pair estimate on the proper positive-
mass cylinder, uniform in every pair count `m ≥ 1`. -/
theorem centerZero_conditioned_ordered_firstPair_bound (m : ℕ) (hm : 1 ≤ m) :
    (𝔼 h : centerZeroEvent,
      if HasOrderedCrossings (twoTorusPlaneHeight h.1) 0 1 0 1 (2 * m)
      then (1 : ℝ) else 0) ≤ 1 - ((2 : ℝ) ^ (48 * 1 + 1))⁻¹ :=
  conditioned_expect_hasOrderedCrossings_east_le centerZeroEvent
    twoTorusPlaneHeight 0 1 m 2 hm
    (centerZero_leftBoundaryPlusBranching 0 1)

/-- The finite uniform carrier is exactly the pushforward of the genuine
zero-winding environment ensemble, not a surrogate finite law. -/
theorem actual_twoTorusHeightLaw :
    OrbitFiniteEnergy.actualTorusHeightLaw 2 =
      PMF.uniformOfFintype (TorusHeight 2) :=
  OrbitFiniteEnergy.actualTorusHeightLaw_eq_uniform 2

/-- The exact ENNReal conditional-probability bound on the proper exterior
cylinder, normalized in the same way as `ConditionalInput.rectangle`. -/
theorem centerZero_conditional_ordered_firstPair_ratio_bound (m : ℕ) (hm : 1 ≤ m) :
    let μ := (PMF.uniformOfFintype (TorusHeight 2)).toMeasure
    μ (centerZeroEvent ∩
      {h | HasOrderedCrossings (twoTorusPlaneHeight h) 0 1 0 1 (2 * m)}) /
        μ centerZeroEvent ≤
      ENNReal.ofReal (1 - ((2 : ℝ) ^ (48 * 1 + 1))⁻¹) :=
  uniform_conditional_hasOrderedCrossings_east_le centerZeroEvent
    twoTorusPlaneHeight 0 1 m 2 hm
    (centerZero_leftBoundaryPlusBranching 0 1)

/-- The literal ordered first-pair event is genuinely nonempty on an accepted
full-plane square-ice height; no zero pair count or zero-count shortcut was
used in the finite bound above. -/
theorem chargedHeight_ordered_firstPair_witness :
    HasOrderedCrossings periodicHeight 0 1 0 1 (2 * 1) := by
  simpa using chargedHeight_hasOrderedCrossings_two_via_arcAssembly


#print axioms centerZeroEvent
#print axioms exteriorFace
#print axioms twoTorusPlaneHeight
#print axioms twoTorusMeasurableSpace
#print axioms centerZeroEventFintype
#print axioms torusHeightTwoNonempty
#print axioms centerZeroEventNonempty
#print axioms exteriorFace_mem_rectangleExteriorSupport
#print axioms spin_exteriorFace_iff_center_zero
#print axioms measurable_centerZeroEvent
#print axioms actual_twoTorusHeightLaw
#print axioms uniform_centerZeroEvent_mass
#print axioms uniform_centerZeroEvent_mass_pos
#print axioms centerZeroEvent_ne_univ
#print axioms centerZero_leftBoundaryPlusBranching
#print axioms centerZero_conditioned_ordered_firstPair_bound
#print axioms centerZero_conditional_ordered_firstPair_ratio_bound
#print axioms chargedHeight_ordered_firstPair_witness

end
end SquareIce.CrossingFirstMoment.OrderedFirstPair.Client
