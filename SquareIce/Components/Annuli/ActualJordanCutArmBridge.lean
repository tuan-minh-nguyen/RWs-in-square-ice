import Mathlib.Data.NNRat.Floor
import SquareIce.Components.Annuli.ActualProtectiveCircuitOrientation

/-!
# Jordan-circuit-repaired cut-arm and circuit-probability bridges

`AlternatingCutCircuits` is a graph-theoretic cut certificate and is deliberately
weaker than the positive-outer/negative-inner Jordan-nested circuit event in the
paper's `def.K`. This file does not identify those predicates. Instead,
`actualJordanCutArmK` retains the literal Jordan event in the first operand.
The arm operand is still the current fixed-`Complex.arg`, fixed-initial-sign
counter. The separately checked `ActualCutArmAngularObstruction` shows why this
must not be identified without further work with the paper's unrestricted
cyclic-order arm event.

With the Jordan-repaired counter, the two-orientation protective event has the
required failure inclusion: if the counter is zero, its positive Jordan-nested
pair belongs to the union. The same zero-level also supplies the existing native
radius interface. All probability estimates remain conditional on an explicitly
supplied `CrossingArmTails` record for this exact counter, including its current
arm convention; no DKKLM tail transfer is asserted from the name alone.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume TorusLimit

/-- The Jordan-circuit-repaired cut-arm counter on an actual normalized
height. The circuit defect uses a positive outer and negative inner
Jordan-nested pair; the arm annulus retains the inward shift by one and the
real-scale wrapper retains its ceiling/floor conventions. The arm predicate
is the existing `alternatingArmNumber`, with its fixed-angle convention. -/
noncomputable def actualJordanCutArmK : Environment → Lattice → ℝ → ℝ → ℕ :=
  fun ω seed R r =>
    max (if Nonempty (JordanNestedAlternatingCircuits
      (normalizedHeight ω) seed ⌈r⌉₊ ⌊R⌋₊) then 0 else 1)
      (alternatingArmNumber (normalizedHeight ω) seed
        (⌈r⌉₊ + 1) (⌊R⌋₊ - 1))

/-- Zero of the Jordan-repaired counter has exactly its two formal
certificate clauses. No cyclic-arm source identification is folded into this
characterization. -/
theorem actualJordanCutArmK_eq_zero_iff (ω : Environment) (seed : Lattice)
    (R r : ℝ) :
    actualJordanCutArmK ω seed R r = 0 ↔
      Nonempty (JordanNestedAlternatingCircuits
        (normalizedHeight ω) seed ⌈r⌉₊ ⌊R⌋₊) ∧
      alternatingArmNumber (normalizedHeight ω) seed
        (⌈r⌉₊ + 1) (⌊R⌋₊ - 1) = 0 := by
  classical
  unfold actualJordanCutArmK
  split_ifs with hc
  · simp [hc]
  · simp [hc]

/-- Failure of the source two-orientation event implies a positive defect of
the Jordan-repaired cut-arm counter. No sign-interchange law is used. -/
theorem actualTwoOrientation_compl_subset_jordanCutArm_failure
    (seed : Lattice) (r R : ℕ) :
    (actualTwoOrientationNestedCircuitEvent seed r R)ᶜ ⊆
      {ω : Environment | 1 ≤ actualJordanCutArmK ω seed (R : ℝ) (r : ℝ)} := by
  intro ω hω
  by_contra hn
  change ¬ 1 ≤ actualJordanCutArmK ω seed (R : ℝ) (r : ℝ) at hn
  have hzero : actualJordanCutArmK ω seed (R : ℝ) (r : ℝ) = 0 := by omega
  have hc := (actualJordanCutArmK_eq_zero_iff ω seed (R : ℝ) (r : ℝ)).mp hzero
  norm_num at hc
  apply hω
  rcases hc.1 with ⟨A⟩
  exact Or.inl ⟨A.toSigned⟩

/-- The supplied quadratic tail for the Jordan-repaired counter bounds failure
of the actual two-orientation protective event. The factor is exactly the
first-defect instance `2 * (r / R) ^ β`; the tail itself remains a hypothesis
about the current fixed-angle counter. -/
theorem measure_twoOrientation_compl_le_of_jordanCutArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualJordanCutArmK ω seed R r)
    (seed : Lattice) {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2) :
    D.π (actualTwoOrientationNestedCircuitEvent seed ⌈r⌉₊ ⌊R⌋₊)ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ E.beta) := by
  calc
    D.π (actualTwoOrientationNestedCircuitEvent seed ⌈r⌉₊ ⌊R⌋₊)ᶜ ≤
        D.π {ω | 1 ≤ E.K ω seed R r} := by
      apply measure_mono
      intro ω hω
      change 1 ≤ E.K ω seed R r
      rw [hK]
      simpa only [actualJordanCutArmK, Nat.ceil_natCast, Nat.floor_natCast,
        Set.mem_ofPred_eq] using
        actualTwoOrientation_compl_subset_jordanCutArm_failure
          seed ⌈r⌉₊ ⌊R⌋₊ hω
    _ ≤ ENNReal.ofReal
        (2 * (r / R) ^ (E.beta * ((1 : ℕ) : ℝ) ^ 2)) :=
      E.quadratic_arm_tail seed R r 1 hr hrR
    _ = ENNReal.ofReal (2 * (r / R) ^ E.beta) := by norm_num

/-- The Jordan-repaired counter discharges the existing native radius/circuit
interface. No probability fact is added by this geometric theorem. -/
theorem actualRadiusCircuitInterface_of_jordanCutArmK_eq
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualJordanCutArmK ω seed R r) :
    ActualRadiusCircuitInterface D E := by
  intro ω seed L hL hzero
  rw [hK] at hzero
  have hc := (actualJordanCutArmK_eq_zero_iff ω seed (L / 8) 4).mp hzero
  norm_num at hc
  exact componentRadiusTop_le_of_mem_actualNestedPositiveCircuitEvent hL hc.1

/-- The resulting literal component-radius tail has the paper's explicit
`2 * 32^β * L^(-β)` bound, with no scale-uniform positive-circuit premise. -/
theorem componentRadiusTop_tail_of_jordanCutArmTails
    (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualJordanCutArmK ω seed R r)
    (seed : Lattice) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ E.beta) * L ^ (-E.beta)) :=
  componentRadiusTop_tail_of_crossingArmTails D E
    (actualRadiusCircuitInterface_of_jordanCutArmK_eq D E hK) seed L hL

end SquareIce
