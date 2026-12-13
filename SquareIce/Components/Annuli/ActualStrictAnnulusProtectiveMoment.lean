import SquareIce.Components.Annuli.ActualStrictAnnulusInterface

/-!
# Whole-region enclosing-circuit protection and shell second moments

One two-orientation nested agreement circuit protects a rooted observation
region against its anchor at every point of that region simultaneously.  The
exceptional probability is therefore measured once: there is no union bound
over the faces of the region.  Cauchy--Schwarz on the same exceptional event
gives the corresponding literal normalized shell second-moment estimate.

The strict cut-arm tail is retained as the cited external input.  No circuit
existence theorem, positive denominator, sign law, or Gibbs realization is
constructed here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set Classical

namespace SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit

open SquareIce Components InfiniteVolume TorusLimit
open SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.O1O3ProtectiveBatch

noncomputable section

/-- The native protective event for an entire rooted observation region.
Every point is compared with the same anchor; no face or level is discarded. -/
def RootedShellConstant {D : StationaryModel} {ι : Type*}
    (B : AEActualBandData D ι) (a : Lattice) (S : Set Lattice)
    (ω : Environment) : Prop :=
  ∀ x ∈ S, ShellConstantBetween B a x ω

/-- The whole-region event is measurable, including for an infinite subset of
the countable lattice. -/
theorem measurableSet_rootedShellConstant {D : StationaryModel} {ι : Type*}
    [Countable ι] (B : AEActualBandData D ι) (a : Lattice) (S : Set Lattice) :
    MeasurableSet {ω | RootedShellConstant B a S ω} := by
  have heq : {ω | RootedShellConstant B a S ω} =
      ⋂ x : S, {ω | ShellConstantBetween B a x.1 ω} := by
    ext ω
    simp only [RootedShellConstant, Set.mem_ofPred_eq, Set.mem_iInter,
      Subtype.forall]
  rw [heq]
  exact MeasurableSet.iInter fun x => measurableSet_shellConstantBetween B a x.1

/-- A single nested circuit of either orientation gives protection at every
point of the rooted region at once. -/
theorem rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    {ω : Environment} {a : Lattice} {r R q : ℕ}
    (hω : ω ∈ actualTwoOrientationNestedCircuitEvent a r R)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a q) (hqr : q < r)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a R)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1 + 4 * (R : ℝ) ≤ B.scale) :
    RootedShellConstant B a S ω := by
  intro x hx
  exact protective_of_mem_actualTwoOrientationNestedCircuitEvent
    B hω S hinner hqr houter hroot (hroot x hx) hscale

/-- The strict-annulus cut-arm failure estimate controls the complement of
one common protective event for the whole rooted region.  In particular the
bound has no cardinality factor from `S`. -/
theorem measure_rootedShellConstant_compl_le_of_strictJordanCutArmTails
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale) :
    D.π {ω | RootedShellConstant B a S ω}ᶜ ≤
      ENNReal.ofReal (2 * (r / R) ^ E.beta) := by
  have hsub : {ω | RootedShellConstant B a S ω}ᶜ ⊆
      (actualTwoOrientationNestedCircuitEvent a (⌊r⌋₊ + 1) ⌊R⌋₊)ᶜ := by
    intro ω hω hG
    exact hω (rootedShellConstant_of_mem_actualTwoOrientationNestedCircuitEvent
      B hG S hinner (Nat.lt_succ_self _) houter hroot hscale)
  exact (measure_mono hsub).trans
    (measure_twoOrientation_compl_le_of_strictJordanCutArmTails D E hK a hr hrR)

/-- Real-valued form of the whole-region exceptional-probability estimate. -/
theorem measureReal_rootedShellConstant_compl_le_of_strictJordanCutArmTails
    {D : StationaryModel} {ι : Type*} (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale) :
    D.π.real {ω | RootedShellConstant B a S ω}ᶜ ≤ 2 * (r / R) ^ E.beta := by
  have hR : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hq : 0 ≤ 2 * (r / R) ^ E.beta :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (div_nonneg hr0 hR.le) _)
  have hfail := measure_rootedShellConstant_compl_le_of_strictJordanCutArmTails
    B E hK hr hrR S hinner houter hroot hscale
  have hreal := (ENNReal.toReal_le_toReal (measure_ne_top _ _)
    ENNReal.ofReal_ne_top).2 hfail
  change (D.π {ω | RootedShellConstant B a S ω}ᶜ).toReal ≤ _ at hreal
  rw [ENNReal.toReal_ofReal hq] at hreal
  exact hreal

/-- Literal normalized-shell second moment on every anchor-to-region increment.
The exceptional event is the same whole-region event for every `x ∈ S`; hence
its fourth-moment cap is the only quantity depending on the endpoint. -/
theorem integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails
    {D : StationaryModel} {ι : Type*} [Countable ι]
    (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale)
    {M : ℝ} (hM : ∀ x ∈ S,
      (∫ ω, normalizedIncrementBetween B a x ω ^ 4 ∂D.π) ≤ M) :
    ∀ x ∈ S, (∫ ω, normalizedIncrementBetween B a x ω ^ 2 ∂D.π) ≤
      Real.sqrt M * Real.sqrt (2 * (r / R) ^ E.beta) := by
  let G : Set Environment := {ω | RootedShellConstant B a S ω}
  have hG : MeasurableSet G := measurableSet_rootedShellConstant B a S
  have hfail : D.π.real Gᶜ ≤ 2 * (r / R) ^ E.beta :=
    measureReal_rootedShellConstant_compl_le_of_strictJordanCutArmTails
      B E hK hr hrR S hinner houter hroot hscale
  intro x hx
  have hΔ : MemLp (normalizedIncrementBetween B a x) 4 D.π :=
    (memLp_normalizedValue B a 4).sub (memLp_normalizedValue B x 4)
  have hzero : ∀ ω ∈ G, normalizedIncrementBetween B a x ω = 0 := by
    intro ω hω
    exact normalizedIncrementBetween_eq_zero_of_shellConstantBetween B (hω x hx)
  exact (integral_sq_le_sqrt_integral_four_mul_sqrt_measureReal_compl
    hΔ hG hzero).trans (mul_le_mul
      (Real.sqrt_le_sqrt (hM x hx)) (Real.sqrt_le_sqrt hfail)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Explicit scale-exponent form of the same second-moment estimate: the
failure exponent is halved by Cauchy--Schwarz, with no loss from the size of
the observation region. -/
theorem integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails_rpow
    {D : StationaryModel} {ι : Type*} [Countable ι]
    (B : AEActualBandData D ι)
    (E : CrossingArmTails Environment Lattice Lattice D.π)
    (hK : ∀ ω seed R r, E.K ω seed R r = actualStrictJordanCutArmK ω seed R r)
    {a : Lattice} {R r : ℝ} (hr : 4 ≤ r) (hrR : r ≤ R / 2)
    (S : Set Lattice)
    (hinner : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊r⌋₊)
    (houter : ∀ w ∈ S, w ∈ centeredFaceBox a ⌊R⌋₊)
    (hroot : ∀ w ∈ S, Relation.ReflTransGen
      (fun u v : Lattice => Adjacent u v ∧ u ∈ S ∧ v ∈ S) a w)
    (hscale : 1 + 4 * (⌊R⌋₊ : ℝ) ≤ B.scale)
    {M : ℝ} (hM : ∀ x ∈ S,
      (∫ ω, normalizedIncrementBetween B a x ω ^ 4 ∂D.π) ≤ M) :
    ∀ x ∈ S, (∫ ω, normalizedIncrementBetween B a x ω ^ 2 ∂D.π) ≤
      Real.sqrt (2 * M) * (r / R) ^ (E.beta / 2) := by
  have hR : 0 < R := by linarith
  have hr0 : 0 ≤ r := by linarith
  have ht : 0 ≤ r / R := div_nonneg hr0 hR.le
  have hsqrt : Real.sqrt (2 * (r / R) ^ E.beta) =
      Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by
    calc
      Real.sqrt (2 * (r / R) ^ E.beta) =
          Real.sqrt 2 * Real.sqrt ((r / R) ^ E.beta) :=
        Real.sqrt_mul (by norm_num) _
      _ = Real.sqrt 2 * ((r / R) ^ E.beta) ^ (1 / (2 : ℝ)) := by
        congr 1
        exact Real.sqrt_eq_rpow _
      _ = Real.sqrt 2 * (r / R) ^ (E.beta * (1 / (2 : ℝ))) := by
        rw [← Real.rpow_mul ht]
      _ = Real.sqrt 2 * (r / R) ^ (E.beta / 2) := by ring_nf
  have hbound := integral_normalizedIncrementBetween_sq_le_of_strictJordanCutArmTails
    B E hK hr hrR S hinner houter hroot hscale hM
  rw [hsqrt] at hbound
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  intro x hx
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hbound x hx

end
end SquareIce.ComponentBandBridge.ComponentNormalized.ProtectiveTail.EnclosingCircuit
