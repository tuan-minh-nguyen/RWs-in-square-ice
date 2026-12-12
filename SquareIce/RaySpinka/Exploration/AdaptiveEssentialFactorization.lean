import SquareIce.RaySpinka.Exploration.AdaptiveConcrete

/-! # Genuine first essential sign on the concrete adaptive fibre

This module connects the path-sign pairing proved in
`RaySpinkaAdaptiveConcrete` to the actual first `essentialIncrementSign` of
`genuineEssentialTrace`.  The default used by `List.headD` is only auxiliary:
`diamondGenuineHead_trace` proves that the one-step trace is exactly the
singleton containing this child.  No fair-bit or infinite-volume law is used.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel
open SquareIce

noncomputable section

/-- The first child in the genuine one-step trace on the concrete fibre. -/
def diamondGenuineHead (c : DiamondAdaptiveFiber) :
    EssentialLoopDatum (diamondHeight c) 0 :=
  (genuineEssentialTrace 1 (diamondParent c)).headD (diamondParent c)

/-- The genuine trace is nonempty and its head has the anchored essential
height.  This also eliminates the auxiliary `headD` default. -/
lemma genuineEssentialTrace_diamond_singleton (c : DiamondAdaptiveFiber) :
    ∃ child : EssentialLoopDatum (diamondHeight c) 0,
      genuineEssentialTrace 1 (diamondParent c) = [child] ∧
        child.height = diamondAnchor c := by
  obtain ⟨γ, hnext, _hdom⟩ := exists_genuineSelected_singleton c
  let child := EssentialLoopDatum.ofGeometry γ (diamondParent c)
    (genuineOutermostEssentialGeometry?_eligible hnext)
  have ht : genuineEssentialTrace 1 (diamondParent c) = [child] := by
    simpa [child] using genuineEssentialTrace_eq_cons (fuel := 0) hnext
  exact ⟨child, ht, genuineHead_height_anchor c ht⟩

/-- The auxiliary head is the unique entry of the actual genuine trace. -/
lemma diamondGenuineHead_trace (c : DiamondAdaptiveFiber) :
    genuineEssentialTrace 1 (diamondParent c) = [diamondGenuineHead c] := by
  obtain ⟨child, ht, _⟩ := genuineEssentialTrace_diamond_singleton c
  have hhead : diamondGenuineHead c = child := by
    simp [diamondGenuineHead, ht]
  rw [hhead]
  exact ht

@[simp] lemma diamondGenuineHead_height (c : DiamondAdaptiveFiber) :
    (diamondGenuineHead c).height = diamondAnchor c :=
  genuineHead_height_anchor c (diamondGenuineHead_trace c)

@[simp] lemma diamondGenuineHead_enclosed (c : DiamondAdaptiveFiber) :
    (diamondGenuineHead c).certificate.enclosed = {0} := by
  have ht := genuineDomainTrace_diamond_one c
  unfold genuineDomainTrace at ht
  rw [diamondGenuineHead_trace] at ht
  simpa [essentialDomains] using ht

/-- The exposed head is a genuine exact two-unit child of the zero-level
parent, not an arbitrarily defaulted loop. -/
lemma diamondGenuineHead_step (c : DiamondAdaptiveFiber) :
    EssentialLoopStep (diamondParent c) (diamondGenuineHead c) := by
  have hc := genuineEssentialTrace_isChain 1 (diamondParent c)
  rw [diamondGenuineHead_trace] at hc
  exact (List.isChain_cons_cons.mp hc).1

/-- The sign attached to the first genuine essential transition. -/
def diamondGenuineIncrementSign (c : DiamondAdaptiveFiber) : Bool :=
  essentialIncrementSign (diamondParent c) (diamondGenuineHead c)

/-- This genuine sign is the negated centre-to-parent-circuit path sign. -/
lemma diamondGenuineIncrementSign_eq_not_pathSign (c : DiamondAdaptiveFiber) :
    diamondGenuineIncrementSign c =
      !pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1 :=
  genuineHead_essentialSign_eq_not_pathSign c (diamondGenuineHead_trace c)

/-- The Boolean sign recovers the genuine integer increment, including its
exact magnitude two. -/
lemma diamondGenuineIncrementSign_value (c : DiamondAdaptiveFiber) :
    (if diamondGenuineIncrementSign c then
      (diamondGenuineHead c).height - (diamondParent c).height = 2
    else (diamondGenuineHead c).height - (diamondParent c).height = -2) :=
  essentialIncrementSign_value (diamondGenuineHead_step c)

/-- The concrete colour-level reflection reverses the genuine essential sign. -/
lemma diamondGenuineIncrementSign_reflected (c : DiamondAdaptiveFiber) :
    diamondGenuineIncrementSign (diamondFiberReflection c) =
      !diamondGenuineIncrementSign c := by
  calc
    diamondGenuineIncrementSign (diamondFiberReflection c) =
        !pathHeightSign diamondOrigin [diamondEast, diamondOuterEast]
          (diamondFiberReflection c).1 :=
      diamondGenuineIncrementSign_eq_not_pathSign _
    _ = !!pathHeightSign diamondOrigin [diamondEast, diamondOuterEast] c.1 := by
      change (!pathHeightSign diamondOrigin [diamondEast, diamondOuterEast]
        (levelReflectedColoring c.2.1)) = _
      rw [diamondFiber_path_sign_reflected]
    _ = !diamondGenuineIncrementSign c := by
      rw [diamondGenuineIncrementSign_eq_not_pathSign]

/-- Conditional on the literal stopped one-step `EssentialHistory`, the first
actual `essentialIncrementSign` of the domain-complete genuine trace is
independent and fair on the nonempty uniform adaptive fibre. -/
theorem diamondAdaptive_genuine_essential_history_factorization
    (B : Finset (ℤ × ℤ))
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (𝔼 c : DiamondAdaptiveFiber,
      G (diamondGenuineHistory B c) * F (diamondGenuineIncrementSign c)) =
      (𝔼 c : DiamondAdaptiveFiber, G (diamondGenuineHistory B c)) *
        ((F false + F true) / 2) := by
  exact expect_history_mul_sign_of_equiv diamondFiberReflection
    (diamondGenuineHistory B) diamondGenuineIncrementSign
    (diamondGenuineHistory_reflected B) diamondGenuineIncrementSign_reflected G F

/-- The same factorization for the literal normalized PMF on the fibre. -/
theorem diamondAdaptiveUniformLaw_genuine_essential_history_factorization
    (B : Finset (ℤ × ℤ))
    (G : EssentialHistory B → ℝ) (F : Bool → ℝ) :
    (Coupling.expect diamondAdaptiveUniformLaw fun c =>
      G (diamondGenuineHistory B c) * F (diamondGenuineIncrementSign c)) =
      (Coupling.expect diamondAdaptiveUniformLaw fun c =>
        G (diamondGenuineHistory B c)) * ((F false + F true) / 2) := by
  simpa only [diamondAdaptiveUniformLaw, expect_uniformOfFintype] using
    diamondAdaptive_genuine_essential_history_factorization B G F

/-- In particular, the actual first essential increment sign is uniform. -/
theorem diamondAdaptive_genuine_essential_sign_average :
    (𝔼 c : DiamondAdaptiveFiber,
      if diamondGenuineIncrementSign c then (1 : ℝ) else 0) = 1 / 2 := by
  exact fair_sign_average_true diamondGenuineIncrementSign
    diamondFiberReflection diamondGenuineIncrementSign_reflected

end

end SquareIce.RaySpinka
