import Mathlib.Algebra.Order.Floor.Semifield
import SquareIce.Components.Annuli.ActualJordanCutArmBridge
import SquareIce.Components.Annuli.EnclosingCircuitProbability
import SquareIce.TorusLimit.PlanarComponentRadius

/-!
# Exact open-annulus circuit interface

`CircuitInAnnulus seed r R` includes the inner boundary `latticeRadius = r`.
The manuscript's `Annulus(R,r) = Q_R \ Q_r` excludes that boundary.  On lattice
vertices at nonnegative real scales, the exact translation is therefore the
native support at inner parameter `floor r + 1` and outer parameter `floor R`.
This file proves that conversion and uses it in a separate strict-annulus
cut-arm counter.  The existing `actualJordanCutArmK` is not changed.

The arm operand and every probability constant are unchanged.  All probability
conclusions remain conditional on a `CrossingArmTails` record whose literal
counter is the new strict-annulus counter.  The strict inner circuit is widened
only after it has been obtained, which gives the accepted native and planar
radius bounds and the actual protective-enclosure estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume TorusLimit Metric
open ComponentBandBridge.ComponentNormalized.ProtectiveTail

namespace Analysis.O1ActualUniformDKKLMCircuitRealization

/-- The lattice radius characterises membership in a centred box. -/
lemma mem_centeredFaceBox_iff_latticeRadius_le_realization
    {seed z : Lattice} {B : ℕ} :
    z ∈ centeredFaceBox seed B ↔ latticeRadius seed z ≤ B := by
  constructor
  · intro hz
    rw [mem_centeredFaceBox] at hz
    have h1 : |z.1 - seed.1| ≤ (B : ℤ) := abs_le.mpr ⟨hz.1.1, hz.1.2⟩
    have h2 : |z.2 - seed.2| ≤ (B : ℤ) := abs_le.mpr ⟨hz.2.1, hz.2.2⟩
    rw [Int.abs_eq_natAbs] at h1 h2
    exact max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
  · exact mem_centeredFaceBox_of_latticeRadius_le

end Analysis.O1ActualUniformDKKLMCircuitRealization

open Analysis.O1ActualUniformDKKLMCircuitRealization

/-- Exact support dictionary for the manuscript's open inner square and closed
outer square.  Both inequalities concern the literal selected-face `ℓ∞`
radius; no dyadic scale replacement is made. -/
theorem circuitInAnnulus_floor_add_one_floor_iff
    {seed : Lattice} {γ : List Lattice} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    CircuitInAnnulus seed (⌊r⌋₊ + 1) ⌊R⌋₊ γ ↔
      ∀ z ∈ γ, (latticeRadius seed z : ℝ) ≤ R ∧
        r < (latticeRadius seed z : ℝ) := by
  rw [CircuitInAnnulus, List.forall_iff_forall_mem]
  constructor
  · intro h z hz
    have hz' := h z hz
    rw [mem_centeredFaceBox_iff_latticeRadius_le_realization] at hz'
    exact ⟨(Nat.le_floor_iff hR).mp hz'.1,
      (Nat.floor_lt hr).mp (by omega : ⌊r⌋₊ < latticeRadius seed z)⟩
  · intro h z hz
    have hz' := h z hz
    rw [mem_centeredFaceBox_iff_latticeRadius_le_realization]
    exact ⟨(Nat.le_floor_iff hR).mpr hz'.1,
      by have := (Nat.floor_lt hr).mpr hz'.2; omega⟩

private theorem circuitInAnnulus_widen_inner {seed : Lattice} {q r R : ℕ}
    {γ : List Lattice} (hqr : q ≤ r) (hann : CircuitInAnnulus seed r R γ) :
    CircuitInAnnulus seed q R γ := by
  rw [CircuitInAnnulus] at hann ⊢
  exact hann.imp fun _ hz => ⟨hz.1, hqr.trans hz.2⟩

private def JordanNestedAlternatingCircuits.widenInner
    {h : Lattice → ℤ} {seed : Lattice} {q r R : ℕ}
    (A : JordanNestedAlternatingCircuits h seed r R) (hqr : q ≤ r) :
    JordanNestedAlternatingCircuits h seed q R where
  outer := A.outer
  inner := A.inner
  outer_ann := circuitInAnnulus_widen_inner hqr A.outer_ann
  inner_ann := circuitInAnnulus_widen_inner hqr A.inner_ann
  outer_signed := A.outer_signed
  inner_signed := A.inner_signed
  inner_inside := A.inner_inside
  nested := A.nested

/-- The cut-arm counter with the manuscript's strict inner circuit boundary.
Only the first operand differs from `actualJordanCutArmK`: its circuit support
is `CircuitInAnnulus seed (floor r + 1) (floor R)`.  The arm operand retains
its original inward shift and its fixed-angle native convention. -/
noncomputable def actualStrictJordanCutArmK : Environment → Lattice → ℝ → ℝ → ℕ :=
  fun ω seed R r =>
    max (if Nonempty (JordanNestedAlternatingCircuits
      (normalizedHeight ω) seed (⌊r⌋₊ + 1) ⌊R⌋₊) then 0 else 1)
      (alternatingArmNumber (normalizedHeight ω) seed
        (⌈r⌉₊ + 1) (⌊R⌋₊ - 1))

/-- Zero of the strict-annulus counter retains exactly the strict circuit
certificate and the unchanged native arm-zero clause. -/
theorem actualStrictJordanCutArmK_eq_zero_iff (ω : Environment) (seed : Lattice)
    (R r : ℝ) :
    actualStrictJordanCutArmK ω seed R r = 0 ↔
      Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) seed (⌊r⌋₊ + 1) ⌊R⌋₊) ∧
      alternatingArmNumber (normalizedHeight ω) seed
        (⌈r⌉₊ + 1) (⌊R⌋₊ - 1) = 0 := by
  classical
  unfold actualStrictJordanCutArmK
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-- Failure of the strict two-orientation event has positive strict-counter
defect.  The preceding support theorem identifies the exact lattice-vertex
condition at the manuscript's strict inner scale.  This does not assert a
separate continuum-trace or unrestricted cyclic-arm identification. -/
theorem actualTwoOrientation_compl_subset_strictJordanCutArm_failure
    (seed : Lattice) (r R : ℝ) :
    (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ⊆
      {ω : Environment | 1 ≤ actualStrictJordanCutArmK ω seed R r} := by
  intro ω hω
  by_contra hn
  change ¬ 1 ≤ actualStrictJordanCutArmK ω seed R r at hn
  have hzero : actualStrictJordanCutArmK ω seed R r = 0 := by omega
  have hc := (actualStrictJordanCutArmK_eq_zero_iff ω seed R r).mp hzero
  apply hω
  rcases hc.1 with ⟨A⟩
  exact Or.inl ⟨A.toSigned⟩

/-- The supplied quadratic tail for the strict counter bounds failure of the
strict two-orientation event with the exact original factor
`2 * (r / R) ^ β`. -/
theorem measure_twoOrientation_compl_le_of_strictJordanCutArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (seed : Lattice) {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ E.beta) := by
  calc
    D.π (actualTwoOrientationNestedCircuitEvent seed (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ ≤
        D.π {ω | 1 ≤ E.K ω seed R r} := by
      apply measure_mono
      intro ω hω
      change 1 ≤ E.K ω seed R r
      rw [hK]
      exact actualTwoOrientation_compl_subset_strictJordanCutArm_failure seed r R hω
    _ ≤ ENNReal.ofReal
        (2 * (r / R) ^ (E.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      E.quadratic_arm_tail seed R r 1 hr hrR
    _ = ENNReal.ofReal (2 * (r / R) ^ E.beta) := by norm_num

/-- A strict counter at zero supplies the accepted native radius interface.
The inner circuit's native support is widened from `floor 4 + 1 = 5` to `4`;
its sign, Jordan interior, and all other scale data are unchanged. -/
theorem actualRadiusCircuitInterface_of_strictJordanCutArmK_eq
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r) :
    ActualRadiusCircuitInterface D E := by
  intro ω seed L hL hzero
  rw [hK] at hzero
  have hc := (actualStrictJordanCutArmK_eq_zero_iff ω seed (L / 8) 4).mp hzero
  norm_num at hc
  rcases hc.1 with ⟨A⟩
  have hsep : CircuitSeparates (normalizedHeight ω) seed A.inner ⌊L / 8⌋₊ :=
    circuitSeparates_of_mem_boundedComplementInterior A.inner_signed
      (circuitInAnnulus_widen_inner (show 4 ≤ 5 by norm_num) A.inner_ann)
      A.inner_inside
  exact componentRadiusTop_le_of_circuitSeparates hL hsep

/-- The literal component-radius tail for the strict-annulus counter keeps the
original `2 * 32^β * L^(-β)` constant. -/
theorem componentRadiusTop_tail_of_strictJordanCutArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (seed : Lattice) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ E.beta) * L ^ (-E.beta)) :=
  componentRadiusTop_tail_of_crossingArmTails D E
    (actualRadiusCircuitInterface_of_strictJordanCutArmK_eq D E hK) seed L hL

/-- The same strict positive-outer/negative-inner Jordan pair bounds the
accepted filled planar-component radius. -/
theorem filledPlanarComponent_radius_le_of_strictJordanNested
    {h : Lattice → ℤ} {seed : Lattice} {L : ℝ} (hL : 64 ≤ L)
    (A : JordanNestedAlternatingCircuits h seed 5 ⌊L / 8⌋₊) :
    1 + diam (filledPlanarRegion
      (connectedComponentIn (embeddedAgreementEdges h)ᶜ (Pick.toReal seed))) ≤ L := by
  apply filledPlanarComponent_radius_le_of_surroundingAgreementCircuit hL
  exact hasSurroundingAgreementCircuit_of_jordanNested
    (A.widenInner (show 4 ≤ 5 by norm_num))

/-- Strict-circuit failure controls the literal two-endpoint protective event.
The carrier may reach the closed inner box `floor r`, exactly as permitted by
the manuscript's annulus excluding that box; the outer scale and probability
denominator are unchanged. -/
theorem measure_protective_compl_le_of_strictJordanCutArmTails
    {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    {a x y : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hp : Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) x y)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale) :
    D.π {ω | ShellConstantBetween B x y ω}ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ E.beta) := by
  apply O1O3ProtectiveBatch.measure_protective_compl_le_of_twoOrientation_failure
    B S hinner (Nat.lt_succ_self _) houter hroot hp hscale
  exact measure_twoOrientation_compl_le_of_strictJordanCutArmTails D E hK a hr hrR

namespace Analysis.O1ActualUniformDKKLMCircuitRealization

/-- The natural selected-face radius casts to the source `ℓ∞` radius. -/
lemma cast_latticeRadius (seed z : Lattice) :
    (latticeRadius seed z : ℝ) =
      max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| := by
  rw [latticeRadius, Nat.cast_max]
  congr 1
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Nat.cast_natAbs]
    norm_cast
  · rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
    simp only [Nat.cast_natAbs]
    norm_cast

/-- Exact `ℓ∞` conversion at a lattice point. -/
lemma toReal_mem_realSquareAnnulus_iff {seed z : Lattice} {r R : ℝ} :
    Pick.toReal z ∈ realSquareAnnulus (Pick.toReal seed) r R ↔
      r < (latticeRadius seed z : ℝ) ∧ (latticeRadius seed z : ℝ) ≤ R := by
  change r < max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| ∧
    max |(z.1 : ℝ) - (seed.1 : ℝ)| |(z.2 : ℝ) - (seed.2 : ℝ)| ≤ R ↔ _
  rw [← cast_latticeRadius]

end Analysis.O1ActualUniformDKKLMCircuitRealization

end SquareIce
