import SquareIce.Probability.RaySpinkaFinitePlanarBridge

/-!
# The finite anchored height/proper-colouring dictionary

The integrated finite planar curl bridge discharges the only supply-side
hypothesis of the general anchored dictionary.  These declarations expose the
result directly for every finite graph-theoretically simply connected domain.
The false arbitrary-domain assertion is not used.
-/

namespace SquareIce.RaySpinkaGeneralHeight

open SimpleGraph

/-- A proper colouring on a finite simply connected domain has a unique lift
with any compatible value at any chosen vertex. -/
theorem existsUnique_heightOn_of_isFiniteSimplyConnected {D : Set (ℤ × ℤ)}
    (hD : IsFiniteSimplyConnected D) {c : D → ZMod 3}
    (hc : IsProperColoringOn D c) (a : D) (h₀ : ℤ)
    (hanchor : ((h₀ : ℤ) : ZMod 3) = c a) :
    ∃! h : D → ℤ, IsHeightOn D h ∧ h a = h₀ ∧
      ∀ v, ((h v : ℤ) : ZMod 3) = c v :=
  existsUnique_heightOn_of_colorCurlFreeOn hD.2.1.preconnected hc a h₀ hanchor
    (colorCurlFreeOn_of_isFiniteSimplyConnected hD c hc)

/-- Anchored reduction modulo three is bijective on every finite simply
connected domain, with no separate curl hypothesis supplied by the client. -/
theorem heightModThree_bijective_of_isFiniteSimplyConnected {D : Set (ℤ × ℤ)}
    (hD : IsFiniteSimplyConnected D) (a : D) (h₀ : ℤ) :
    Function.Bijective (heightModThree D a h₀) :=
  heightModThree_bijective hD.2.1.preconnected a h₀
    (fun _c hc _hca => colorCurlFreeOn_of_isFiniteSimplyConnected hD _c hc)

/-- The exact anchored height/proper-colouring equivalence on every finite
simply connected domain. -/
noncomputable def anchoredHeightColoringEquiv_of_isFiniteSimplyConnected
    {D : Set (ℤ × ℤ)} (hD : IsFiniteSimplyConnected D) (a : D) (h₀ : ℤ) :
    AnchoredHeight D a h₀ ≃ AnchoredColoringAtCast D a h₀ :=
  anchoredHeightColoringEquiv hD.2.1.preconnected a h₀
    (fun _c hc _hca => colorCurlFreeOn_of_isFiniteSimplyConnected hD _c hc)

end SquareIce.RaySpinkaGeneralHeight
