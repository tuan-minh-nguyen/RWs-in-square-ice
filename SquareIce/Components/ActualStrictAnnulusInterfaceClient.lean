import SquareIce.Components.ActualStrictAnnulusInterface

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce

open Components ComponentBandBridge InfiniteVolume TorusLimit Metric
open ComponentBandBridge.ComponentNormalized.ProtectiveTail

/-- Literal pin and consumer of the previously accepted inclusive-boundary
interface: the strict repair does not replace or weaken it. -/
example (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualJordanCutArmK ω seed R r) :
    ActualRadiusCircuitInterface D E :=
  actualRadiusCircuitInterface_of_jordanCutArmK_eq D E hK

/-- Literal pin and consumer of the new strict-boundary interface. -/
example (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r) :
    ActualRadiusCircuitInterface D E :=
  actualRadiusCircuitInterface_of_strictJordanCutArmK_eq D E hK

/-- At the radius-tail scale `r = 4`, the corrected native support `5` is
exactly strict `ℓ∞` membership outside the closed square of radius `4`. -/
example {seed : Lattice} {γ : List Lattice}
    (hγ : CircuitInAnnulus seed 5 16 γ) :
    ∀ z ∈ γ, (latticeRadius seed z : ℝ) ≤ 16 ∧
      (4 : ℝ) < (latticeRadius seed z : ℝ) := by
  apply (circuitInAnnulus_floor_add_one_floor_iff (r := (4 : ℝ)) (R := (16 : ℝ))
    (by norm_num) (by norm_num)).mp
  simpa using hγ

/-- Literal pin and consumer of the exact strict-native radius-tail theorem. -/
example (D : StationaryModel)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    (seed : Lattice) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) seed} ≤
      ENNReal.ofReal ((2 * (32 : ℝ) ^ E.beta) * L ^ (-E.beta)) :=
  componentRadiusTop_tail_of_strictJordanCutArmTails D E hK seed L hL

/-- Literal pin and consumer for the strict protective enclosure, including
its real scales, closed inner carrier, path hypotheses, and exact denominator. -/
example {D : StationaryModel} {ι : Type*} [Countable ι] (B : AEActualBandData D ι)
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
      ENNReal.ofReal (2 * (r / R) ^ E.beta) :=
  measure_protective_compl_le_of_strictJordanCutArmTails
    B E hK hr hrR S hinner houter hroot hp hscale

end SquareIce
