import SquareIce.Components.ActualStrictAnnulusProtectiveMoment
import SquareIce.Components.ActualOrderedCrossingStatistics
import SquareIce.Components.O1SmallExponentIncrementTail

set_option warningAsError true

/-! Development candidate. The radius/count and whole-region consumers
need the first defect, not the full continuum arm count. The auxiliary
zero-one variable below is NOT the manuscript's K. It permits reuse of
the old algebraic tail record without any equality to a rounded arm count. -/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce.O1FirstDefect
open SquareIce Components ComponentBandBridge InfiniteVolume TorusLimit
open SquareIce.OrderedRectangleCrossings
open ComponentBandBridge.CompatibleO1.CoherentConsumer
open ComponentBandBridge.ComponentNormalized.ProtectiveTail.NativeOmittedL4
open ComponentBandBridge.ComponentNormalized.ProtectiveTail
open ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit

noncomputable section

def circuitFailure (ω : Environment) (a : Lattice) (R r : ℝ) : ℕ :=
  if ω ∈ actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊ then 0 else 1

theorem circuitFailure_eq_zero_iff (ω : Environment) (a : Lattice) (R r : ℝ) :
    circuitFailure ω a R r = 0 ↔
      ω ∈ actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊ := by
  unfold circuitFailure
  split <;> simp_all

theorem one_le_circuitFailure_set (a : Lattice) (R r : ℝ) :
    {ω | 1 ≤ circuitFailure ω a R r} =
      (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)ᶜ := by
  ext ω
  unfold circuitFailure
  by_cases h : ω ∈ actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊
  · simp [h]
  · simp [h]

theorem circuitFailure_le_one (ω : Environment) (a : Lattice) (R r : ℝ) :
    circuitFailure ω a R r ≤ 1 := by
  unfold circuitFailure
  split <;> omega

theorem measurable_circuitFailure (a : Lattice) (R r : ℝ) :
    Measurable (fun ω => circuitFailure ω a R r) := by
  exact measurable_const.piecewise
    (measurableSet_actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)
    measurable_const

/-- Only two distinct probability statements are needed by the radius,
physical component count and uniform moment clients. Both are literal
events on the same arrow law, not assumed radius/count moment bounds. -/
structure Inputs (D : StationaryModel) where
  beta : ℝ
  beta_pos : 0 < beta
  q : ℝ
  q_pos : 0 < q
  q_lt_one : q < 1
  firstDefect : ∀ (a : Lattice) (R r : ℝ), 4 ≤ r → r ≤ R/2 →
    D.π (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊+1) ⌊R⌋₊)ᶜ ≤
      ENNReal.ofReal (2*(r/R)^beta)
  crossing : ∀ (x : Lattice) (t : ℝ) (d : Fin 4) (m : ℕ), 32 ≤ t →
    D.π {ω | 2*m ≤ actualOrderedCrossingZ ω x t d} ≤ ENNReal.ofReal (2*q^m)

/-- Adapter only for consumers that use K at threshold one.
At higher thresholds the auxiliary variable is identically below m.
No claim is made about the manuscript's higher arm-count probabilities. -/
noncomputable def Inputs.toAuxiliaryTails {D : StationaryModel}
    (A : Inputs D) : CrossingArmTails Environment Lattice Lattice D.π where
  beta := A.beta
  beta_pos := A.beta_pos
  q := A.q
  q_pos := A.q_pos
  q_lt_one := A.q_lt_one
  K := circuitFailure
  Z := actualOrderedCrossingZ
  quadratic_arm_tail := by
    intro a R r m hr hrR
    rcases m with _ | m
    · have hh : {ω | 0 ≤ circuitFailure ω a R r} = Set.univ := by
        ext ω
        simp
      rw [hh, measure_univ]
      norm_num
    · cases m with
      | zero =>
          rw [one_le_circuitFailure_set]
          simpa using A.firstDefect a R r hr hrR
      | succ m =>
          have hempty : {ω | m+1+1 ≤ circuitFailure ω a R r} = ∅ := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
            constructor
            · intro hω
              have hh := circuitFailure_le_one ω a R r
              omega
            · exact False.elim
          rw [hempty, measure_empty]
          exact zero_le
  rectangle_crossing_tail := A.crossing

/-- Widen only the inner support of an already obtained circuit pair.
The existing radius estimate accepts either orientation. -/
theorem twoOrientation_widen_inner {a : Lattice} {r q R : ℕ}
    (hqr : q ≤ r) :
    actualTwoOrientationNestedCircuitEvent a r R ⊆
      actualTwoOrientationNestedCircuitEvent a q R := by
  intro ω hω
  have hwiden {γ : List Lattice} (hγ : CircuitInAnnulus a r R γ) :
      CircuitInAnnulus a q R γ := by
    rw [CircuitInAnnulus] at hγ ⊢
    exact hγ.imp fun _ hz => ⟨hz.1, hqr.trans hz.2⟩
  rcases hω with ⟨⟨C⟩⟩ | ⟨⟨C⟩⟩
  · let C' := { C with
      outer_ann := hwiden C.outer_ann
      inner_ann := hwiden C.inner_ann }
    exact Or.inl ⟨C'⟩
  · let C' := { C with
      outer_ann := hwiden C.outer_ann
      inner_ann := hwiden C.inner_ann }
    exact Or.inr ⟨C'⟩

theorem Inputs.radiusInterface {D : StationaryModel} (A : Inputs D) :
    ActualRadiusCircuitInterface D A.toAuxiliaryTails := by
  intro ω a L hL hzero
  change circuitFailure ω a (L/8) 4 = 0 at hzero
  have h := (circuitFailure_eq_zero_iff ω a (L/8) 4).mp hzero
  norm_num at h
  exact componentRadiusTop_le_of_mem_actualTwoOrientationNestedCircuitEvent hL
    (twoOrientation_widen_inner (show 4 ≤ 5 by decide) h)

/-- Direct radius tail on the actual law. -/
theorem Inputs.radiusTail {D : StationaryModel} (A : Inputs D)
    (a : Lattice) (L : ℝ) (hL : 64 ≤ L) :
    D.π {ω | ENNReal.ofReal L < componentRadiusTop (normalizedHeight ω) a} ≤
      ENNReal.ofReal ((2*(32 : ℝ)^A.beta)*L^(-A.beta)) :=
  componentRadiusTop_tail_of_crossingArmTails D A.toAuxiliaryTails A.radiusInterface a L hL

/-- One whole-region probability, no arm-count identity and no union
over the observed vertices. -/
theorem Inputs.rootedProtection {D : StationaryModel} (A : Inputs D)
    {ι : Type*} (B : AEActualBandData D ι)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R/2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1+4*(⌊R⌋₊ : ℝ) ≤ B.scale) :
    D.π {ω | RootedShellConstant B a S ω}ᶜ ≤ ENNReal.ofReal (2*(r/R)^A.beta) := by
  apply (measure_mono ?_).trans (A.firstDefect a R r hr hrR)
  intro ω hω hG
  exact hω (rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
    B hG S hinner (Nat.lt_succ_self _) houter hroot hscale)

/-- Uniform moments of the actual distinct-component count, once the
remaining deterministic rectangle extraction is supplied. -/
theorem Inputs.countMoments {D : StationaryModel} (A : Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails) (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Lattice) (t : ℝ), 1 ≤ t →
      (∫ ω, (sourceSameScaleCount (normalizedHeight ω) x t : ℝ)^p ∂D.π) ≤ C :=
  SquareIce.TorusLimit.O1AECount.exists_uniform_sourceSameScaleCount_momentBound
    D A.toAuxiliaryTails hcross p

/-- Same actual dyadic increment, with only the actual first-defect and
crossing probabilities, coherent signs and a.e. crossing geometry. -/
theorem Inputs.summable_increment_sq {D : StationaryModel} (A : Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) (x : Lattice) :
    Summable (fun j => ∫ ω,
      dyadicIncrement D (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface)
        j x ω ^ 2 ∂D.π) :=
  summable_integral_dyadicIncrement_sq_of_small_arm_exponent D A.toAuxiliaryTails
    A.radiusInterface hcross S x A.beta_pos
    (fun a r R hr hrR => A.firstDefect a R r hr hrR)

/-- The same first-defect route controls the absolute L4 series, without
assuming the full arm count or a large arm exponent. -/
theorem Inputs.summable_increment_L4 {D : StationaryModel} (A : Inputs D)
    (hcross : SquareIce.TorusLimit.O1AECount.AEInterface D A.toAuxiliaryTails)
    (S : CoherentE3Input D) (x : Lattice) :
    Summable (fun j => ‖dyadicIncrementLp4 D
      (actualOddFiniteField D A.toAuxiliaryTails A.radiusInterface) j x‖) :=
  summable_norm_dyadicIncrementLp4_of_small_arm_exponent D A.toAuxiliaryTails
    A.radiusInterface hcross S x A.beta_pos
    (fun a r R hr hrR => A.firstDefect a R r hr hrR)

end
end SquareIce.O1FirstDefect
