import SquareIce.Components.ActualStrictAnnulusInterface
import SquareIce.TorusLimit.HighestOrderedExploration
import SquareIce.Components.TailMoments

/-!
# Measurability and moments of the actual alternating crossing families

This module works on the literal full-plane square-ice `Environment`.  It uses
only the existing local/clopen geometry and the existing `CrossingArmTails`
probability record.  It supplies the Borel-measurability declarations needed
by their actual consumers, and turns the published even rectangle counter into
an exact exponential-tail/moment package at every scale `32 ≤ t`.

The pair count is definitionally half of the published even counter.  The full
counter is recovered by the proved identity `Z = 2 * (Z / 2)`, including its
moment bounds with the exact factor `2 ^ p`.  The complete highest-start
history and every optional selected index are measurable, not merely an
existential finite family.

The alternating-arm event and both native Jordan cut-arm counters are also
measurable.  Fixed-angle and strict-annulus conventions are left unchanged.
No DKKLM tail, circuit-to-component count interface, external parent rule, or
full O1 realization is asserted.  All probability bounds remain conditional
on the supplied tail record and its pointwise identification with the actual
counter.
-/

set_option warningAsError true

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace

namespace SquareIce.OrderedRectangleCrossings

open Components InfiniteVolume EnvironmentCompact TorusLimit

noncomputable section

local instance : MeasurableSpace (List ℕ) := ⊤
local instance : MeasurableSpace (Option ℕ) := ⊤

/-- Measurability of the literal full-plane ordered-crossing events. -/
theorem measurableSet_orderedCrossingEvent_native (x : Lattice) (t : ℝ)
    (d : Fin 4) (sign : ℤ) (m : ℕ) :
    MeasurableSet (TorusLimit.orderedCrossingEvent x t d sign m) :=
  (TorusLimit.isClopen_orderedCrossingEvent x t d sign m).2.measurableSet

/-- The published even crossing counter is Borel measurable. -/
theorem measurable_actualOrderedCrossingZ_native (x : Lattice) (t : ℝ) (d : Fin 4) :
    Measurable (fun ω => actualOrderedCrossingZ ω x t d) := by
  classical
  unfold actualOrderedCrossingZ orderedCrossingCount
  apply Measurable.const_mul
  apply measurable_findGreatest
  intro j _hj
  exact measurableSet_orderedCrossingEvent_native x t d 1 (2 * j)

/-- The crossing count in an arbitrary real rectangle is Borel measurable. -/
theorem measurable_realOrderedCrossingCount (d : Fin 4) (a b w ℓ : ℝ) :
    Measurable (fun ω : Environment => realOrderedCrossingCount (normalizedHeight ω) d a b w ℓ) := by
  classical
  unfold realOrderedCrossingCount
  apply Measurable.const_mul
  apply measurable_findGreatest
  intro j _hj
  apply ComponentBandBridge.measurableSet_of_heightLocallyPersistent
  intro ω hω
  obtain ⟨s, hs⟩ := hω.exists_finite_witness
  exact ⟨s, fun η heq => hs (normalizedHeight η) (fun v hv => (heq v hv).symm)⟩

/-- The maximal odd-or-even alternating prefix length is Borel measurable. -/
theorem measurable_maximalOrderedPrefixLength_native
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) :
    Measurable (fun ω => maximalOrderedPrefixLength
      (normalizedHeight ω) x n d sign) := by
  classical
  unfold maximalOrderedPrefixLength
  apply measurable_findGreatest
  intro m _hm
  have hset : {ω | HasOrderedCrossings (normalizedHeight ω) x n d sign m} =
      TorusLimit.orderedCrossingEvent x (8 * (n : ℝ)) d sign m := by
    ext ω
    simp [TorusLimit.orderedCrossingEvent, crossingN]
  rw [hset]
  exact (TorusLimit.isClopen_orderedCrossingEvent x
    (8 * (n : ℝ)) d sign m).2.measurableSet

/-- The complete canonical highest-start history is measurable as a list. -/
theorem measurable_highestStartObservation_native
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) :
    Measurable (fun ω => highestStartObservation
      (normalizedHeight ω) x n d sign) := by
  apply measurable_to_countable'
  intro l
  exact (isClopen_highestStartObservationEvent x n d sign l).2.measurableSet

/-- Every selected highest-start index is measurable, including `none` after
termination of the complete alternating family. -/
theorem measurable_highestStartObservation_get?_native
    (x : Lattice) (n : ℕ) (d : Fin 4) (sign : ℤ) (i : ℕ) :
    Measurable (fun ω => (highestStartObservation
      (normalizedHeight ω) x n d sign)[i]?) :=
  (measurable_of_countable (fun l : List ℕ => l[i]?)).comp
    (measurable_highestStartObservation_native x n d sign)

/-- The number of complete positive-start crossing pairs. This is exactly half
of the published even counter, not a different crossing model. -/
noncomputable def actualOrderedCrossingPairCount
    (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4) : ℕ :=
  actualOrderedCrossingZ ω x t d / 2

/-- Exact dictionary between the published even counter and its pair count. -/
theorem actualOrderedCrossingZ_eq_two_mul_pairCount
    (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4) :
    actualOrderedCrossingZ ω x t d = 2 * actualOrderedCrossingPairCount ω x t d := by
  unfold actualOrderedCrossingPairCount actualOrderedCrossingZ orderedCrossingCount
  omega

/-- The pair count is Borel measurable on the actual full-plane environment. -/
theorem measurable_actualOrderedCrossingPairCount_native
    (x : Lattice) (t : ℝ) (d : Fin 4) :
    Measurable (fun ω => actualOrderedCrossingPairCount ω x t d) :=
  (measurable_of_countable (fun n : ℕ => n / 2)).comp
    (measurable_actualOrderedCrossingZ_native x t d)

/-- Exponential-tail record for the actual published crossing-pair count.
The rectangle-tail premise is the existing field of `E`; no new probability
estimate is introduced. The scale restriction is the literal `32 ≤ t`. -/
noncomputable def actualOrderedCrossingPairTail
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) :
    NatExponentialTail Environment D.π where
  N := fun ω => actualOrderedCrossingPairCount ω x t d
  measurable_N := measurable_actualOrderedCrossingPairCount_native x t d
  C := 2
  c := -Real.log E.q
  C_pos := by norm_num
  c_pos := by
    have hq := Real.log_neg E.q_pos E.q_lt_one
    linarith
  tail := by
    intro m
    have hset : {ω | m ≤ actualOrderedCrossingPairCount ω x t d} =
        {ω | 2 * m ≤ E.Z ω x t d} := by
      ext ω
      simp only [Set.mem_ofPred_eq, hZ, actualOrderedCrossingPairCount]
      omega
    rw [hset]
    have hpow : E.q ^ m = Real.exp (-(-Real.log E.q) * (m : ℝ)) := by
      calc
        E.q ^ m = E.q ^ (m : ℝ) := (Real.rpow_natCast E.q m).symm
        _ = Real.exp (Real.log E.q * (m : ℝ)) := Real.rpow_def_of_pos E.q_pos _
        _ = Real.exp (-(-Real.log E.q) * (m : ℝ)) := by congr 1; ring
    calc
      D.π {ω | 2 * m ≤ E.Z ω x t d} ≤ ENNReal.ofReal (2 * E.q ^ m) :=
        E.rectangle_crossing_tail x t d m ht
      _ = ENNReal.ofReal (2 * Real.exp (-(-Real.log E.q) * (m : ℝ))) := by rw [hpow]

/-- Every natural moment of the actual crossing-pair count is integrable. -/
theorem integrable_actualOrderedCrossingPairCount_moment
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) (p : ℕ) :
    Integrable (fun ω => (actualOrderedCrossingPairCount ω x t d : ℝ) ^ p) D.π :=
  (actualOrderedCrossingPairTail D E hZ x ht d).integrable_moment p

/-- Explicit uniform moment bound for the actual crossing-pair count. -/
theorem integral_actualOrderedCrossingPairCount_moment_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) (p : ℕ) :
    (∫ ω, (actualOrderedCrossingPairCount ω x t d : ℝ) ^ p ∂D.π) ≤
      NatExponentialTail.momentBound (actualOrderedCrossingPairTail D E hZ x ht d) p :=
  (actualOrderedCrossingPairTail D E hZ x ht d).integral_moment_le p

/-- The full published even counter is integrable in every natural power. -/
theorem integrable_actualOrderedCrossingZ_moment
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) (p : ℕ) :
    Integrable (fun ω => (actualOrderedCrossingZ ω x t d : ℝ) ^ p) D.π := by
  have hpair := integrable_actualOrderedCrossingPairCount_moment D E hZ x ht d p
  apply Integrable.congr (hpair.const_mul ((2 : ℝ) ^ p))
  filter_upwards [] with ω
  rw [actualOrderedCrossingZ_eq_two_mul_pairCount]
  push_cast
  ring

/-- Moment bounds for the pair count give explicit moment bounds for the full
published even counter, with the exact factor `2 ^ p`. -/
theorem integral_actualOrderedCrossingZ_moment_le
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) {t : ℝ} (ht : 32 ≤ t) (d : Fin 4) (p : ℕ) :
    (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ^ p ∂D.π) ≤
      (2 : ℝ) ^ p *
        NatExponentialTail.momentBound (actualOrderedCrossingPairTail D E hZ x ht d) p := by
  calc
    (∫ ω, (actualOrderedCrossingZ ω x t d : ℝ) ^ p ∂D.π) =
        ∫ ω, (2 : ℝ) ^ p * (actualOrderedCrossingPairCount ω x t d : ℝ) ^ p ∂D.π := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [actualOrderedCrossingZ_eq_two_mul_pairCount]
      push_cast
      ring
    _ = (2 : ℝ) ^ p *
        ∫ ω, (actualOrderedCrossingPairCount ω x t d : ℝ) ^ p ∂D.π :=
      integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ p *
        NatExponentialTail.momentBound (actualOrderedCrossingPairTail D E hZ x ht d) p :=
      mul_le_mul_of_nonneg_left
        (integral_actualOrderedCrossingPairCount_moment_le D E hZ x ht d p)
        (by positivity)

end

end SquareIce.OrderedRectangleCrossings

namespace SquareIce

open Components InfiniteVolume EnvironmentCompact TorusLimit
open OrderedRectangleCrossings

noncomputable section

private lemma signedAgreementPath_congr_on {h g : Lattice → ℤ} {sign : ℤ}
    {path : List Lattice} (heq : ∀ z ∈ path, h z = g z)
    (hp : SignedAgreementPath h sign path) : SignedAgreementPath g sign path := by
  constructor
  · rw [List.forall_iff_forall_mem]
    intro z hz
    have hs := List.forall_iff_forall_mem.mp hp.1 z hz
    simpa only [evenSpin, heq z hz] using hs
  · apply List.IsChain.imp_of_mem_imp _ hp.2
    intro u v hu hv hadj
    simpa only [AgreementDiagonal, evenSpin, heq u hu, heq v hv] using hadj

private def transportArmOnBox {h g : Lattice → ℤ}
    (heq : ∀ z, z ∈ centeredFaceBox seed R → h z = g z)
    {κ : ℤ} (A : SignedAgreementArm h κ seed r R) :
    SignedAgreementArm g κ seed r R where
  firstVertex := A.firstVertex
  lastVertex := A.lastVertex
  vertices := A.vertices
  path := signedAgreementPath_congr_on
    (fun z hz => heq z (A.support z hz).1) A.path
  nodup := A.nodup
  head_eq := A.head_eq
  last_eq := A.last_eq
  inner_radius := A.inner_radius
  outer_radius := A.outer_radius
  support := A.support

private lemma alternatingArms_congr_on_aux {h g : Lattice → ℤ}
    {seed : Lattice} {r R m : ℕ}
    (heq : ∀ z, z ∈ centeredFaceBox seed R → h z = g z)
    (A : AlternatingArms h seed r R m) : AlternatingArms g seed r R m := by
  obtain ⟨F, hsign, hdisj, hang⟩ := A
  let F' : AgreementArmFamily g seed r R (2 * m) := fun i =>
    ⟨(F i).1, transportArmOnBox heq (F i).2⟩
  refine ⟨F', ?_, ?_, ?_⟩
  · exact hsign
  · exact hdisj
  · exact hang

/-- Alternating arm families depend only on heights in their outer box. -/
theorem alternatingArms_congr_on_box {h g : Lattice → ℤ}
    {seed : Lattice} {r R m : ℕ}
    (heq : ∀ z, z ∈ centeredFaceBox seed R → h z = g z) :
    AlternatingArms h seed r R m ↔ AlternatingArms g seed r R m :=
  ⟨alternatingArms_congr_on_aux heq,
    alternatingArms_congr_on_aux (fun z hz => (heq z hz).symm)⟩

/-- The event carrying exactly `2 * m` ordered alternating arms. -/
def alternatingArmsEvent (seed : Lattice) (r R m : ℕ) : Set Environment :=
  {ω | AlternatingArms (normalizedHeight ω) seed r R m}

/-- Every fixed alternating-arm event is clopen in the arrow-cylinder topology. -/
theorem isClopen_alternatingArmsEvent (seed : Lattice) (r R m : ℕ) :
    IsClopen (alternatingArmsEvent seed r R m) := by
  let box := centeredFaceBox seed R
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let profiles : Set (box → ℤ) := {a | AlternatingArms (extend a) seed r R m}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : alternatingArmsEvent seed r R m =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' profiles := by
    ext ω
    change AlternatingArms (normalizedHeight ω) seed r R m ↔
      AlternatingArms (extend (fun v : box => normalizedHeight ω v)) seed r R m
    apply alternatingArms_congr_on_box
    intro z hz
    have hb : z ∈ box := hz
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete profiles).preimage hrestrict

/-- The native alternating-arm maximum is Borel measurable. -/
theorem measurable_alternatingArmNumber_native
    (seed : Lattice) (r R : ℕ) :
    Measurable (fun ω => alternatingArmNumber (normalizedHeight ω) seed r R) := by
  classical
  unfold alternatingArmNumber
  apply Measurable.const_mul
  apply measurable_findGreatest
  intro m _hm
  exact (isClopen_alternatingArmsEvent seed r R m).2.measurableSet

/-- The Jordan-repaired full-plane cut-arm counter is Borel measurable. -/
theorem measurable_actualJordanCutArmK_native
    (seed : Lattice) (R r : ℝ) :
    Measurable (fun ω => actualJordanCutArmK ω seed R r) := by
  classical
  have hc : MeasurableSet {ω : Environment |
      Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) seed ⌈r⌉₊ ⌊R⌋₊)} :=
    measurableSet_actualNestedPositiveCircuitEvent seed ⌈r⌉₊ ⌊R⌋₊
  have ha := measurable_alternatingArmNumber_native
    seed (⌈r⌉₊ + 1) (⌊R⌋₊ - 1)
  unfold actualJordanCutArmK
  exact (Measurable.ite hc measurable_const measurable_const).max ha

/-- The strict-annulus Jordan cut-arm counter is Borel measurable. -/
theorem measurable_actualStrictJordanCutArmK_native
    (seed : Lattice) (R r : ℝ) :
    Measurable (fun ω => actualStrictJordanCutArmK ω seed R r) := by
  classical
  have hc : MeasurableSet {ω : Environment |
      Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) seed (⌊r⌋₊ + 1) ⌊R⌋₊)} :=
    measurableSet_actualNestedPositiveCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊
  have ha := measurable_alternatingArmNumber_native
    seed (⌈r⌉₊ + 1) (⌊R⌋₊ - 1)
  unfold actualStrictJordanCutArmK
  exact (Measurable.ite hc measurable_const measurable_const).max ha

/-- Pointwise identification with the native Jordan counter transports
Borel measurability to the counter field of an actual tail record. -/
theorem measurable_K_of_eq_actualJordanCutArmK
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualJordanCutArmK ω seed R r)
    (seed : Lattice) (R r : ℝ) :
    Measurable (fun ω => E.K ω seed R r) := by
  simpa only [hK] using measurable_actualJordanCutArmK_native seed R r

/-- Pointwise identification with the strict native counter transports Borel
measurability to the counter field used by the strict-annulus clients. -/
theorem measurable_K_of_eq_actualStrictJordanCutArmK
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (seed : Lattice) (R r : ℝ) :
    Measurable (fun ω => E.K ω seed R r) := by
  simpa only [hK] using measurable_actualStrictJordanCutArmK_native seed R r

/-- Pointwise identification with the published ordered counter likewise
transports Borel measurability to the rectangle field of an actual tail record. -/
theorem measurable_Z_of_eq_actualOrderedCrossingZ
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hZ : ∀ (ω : Environment) (x : Lattice) (t : ℝ) (d : Fin 4),
      E.Z ω x t d = actualOrderedCrossingZ ω x t d)
    (x : Lattice) (t : ℝ) (d : Fin 4) :
    Measurable (fun ω => E.Z ω x t d) := by
  simpa only [hZ] using OrderedRectangleCrossings.measurable_actualOrderedCrossingZ_native x t d

end

end SquareIce
