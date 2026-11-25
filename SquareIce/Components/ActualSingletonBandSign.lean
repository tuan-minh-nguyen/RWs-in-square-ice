import SquareIce.Components.AlmostEverywhereActualBand
import SquareIce.Components.SingletonComponent

/-!
# Exact local sign of a singleton actual band

For a singleton actual complementary component, the normalized primitive is
zero away from the seed and is fixed at the seed by any adjacent even spin.
Choosing the eastern neighbour gives an exact unconditional formula for the
physical signed contribution: it is the nearest-neighbour height increment.
Consequently an almost-everywhere actual band whose active fibre is a
singleton has its seed value observed by just the two incident heights.

No stationarity, reversal invariance, conditional fair-sign law, radius tail,
or finite-component assumption beyond the displayed environment is added.
The formula applies equally to the zero-on-infinite extension and to the
saturated dyadic bands whenever their active fibre satisfies the displayed
singleton hypothesis.
-/

open scoped BigOperators
open Classical

namespace SquareIce.ComponentBandBridge

open Components InfiniteVolume

/-- The eastern neighbour of a lattice face.  It is even for an odd seed. -/
def eastFace (z : Lattice) : Lattice := z + (1, 0)

lemma eastFace_ne (z : Lattice) : eastFace z ≠ z := by
  intro h
  have h1 := congrArg Prod.fst h
  dsimp [eastFace] at h1
  omega

lemma adjacent_eastFace (z : Lattice) : Adjacent (eastFace z) z :=
  Or.inr (Or.inl rfl)

lemma evenFace_eastFace {z : Lattice} (hz : OddFace z) : EvenFace (eastFace z) := by
  rw [OddFace, Int.odd_iff] at hz
  rw [EvenFace, Int.even_iff]
  dsimp [eastFace]
  omega

/-- The singleton primitive vanishes away from its marked seed. -/
lemma componentPotential_eq_zero_of_ne_of_singleton
    {h : Lattice → ℤ} {seed x : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hcomp : complementComponent h seed = {seed}) (hx : x ≠ seed) :
    componentPotential h seed hC x = 0 := by
  by_contra hp
  have hmem := mem_dualFill_of_componentPotential_ne_zero hC hp
  rw [SingletonComponent.dualFill_singleton hseed hcomp hC] at hmem
  exact hx (by simpa using hmem)

/-- The singleton primitive at its seed is the eastern selected spin. -/
lemma componentPotential_seed_eq_evenSpin_eastFace_of_singleton
    {h : Lattice → ℤ} {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hcomp : complementComponent h seed = {seed}) :
    componentPotential h seed hC seed = evenSpin h (eastFace seed) := by
  have hzero : componentPotential h seed hC (eastFace seed) = 0 :=
    componentPotential_eq_zero_of_ne_of_singleton hseed hC hcomp (eastFace_ne seed)
  have he := componentPotential_gradient h seed hC (adjacent_eastFace seed)
  rw [componentForm_even_mem 1 _ (evenFace_eastFace hseed)
    (seed_mem_complementComponent h seed), hzero, sub_zero, one_mul] at he
  exact he

/-- The actual odd spin times the actual primitive is a local height edge. -/
lemma oddSpin_mul_componentPotential_seed_eq_heightEdge_of_singleton
    (h : Lattice → ℤ) (h0 : h 0 = 0) (hh : OneLipschitz h)
    {seed : Lattice} (hseed : OddFace seed)
    (hC : (complementComponent h seed).Finite)
    (hcomp : complementComponent h seed = {seed}) :
    oddSpin h seed * componentPotential h seed hC seed =
      h seed - h (eastFace seed) := by
  rw [componentPotential_seed_eq_evenSpin_eastFace_of_singleton hseed hC hcomp,
    mul_comm]
  exact (spin_height h0 hh (adjacent_eastFace seed)
    (evenFace_eastFace hseed)).symm

namespace AEActualBandData

variable {D : StationaryModel} {ι : Type*}

/-- A singleton active fibre makes the literal AE band value exactly the
physical height edge at the seed. -/
theorem value_eq_heightEdge_of_components_singleton
    (B : AEActualBandData D ι) (i : ι) (ω : Environment)
    (hC : FiniteComponentAt (B.seed i) ω)
    (hcomp : complementComponent (normalizedHeight ω) (B.seed i) = {B.seed i})
    (hcomponents : B.components (B.seed i) ω = {i}) :
    B.value (B.seed i) ω =
      (((normalizedHeight ω (B.seed i) -
        normalizedHeight ω (eastFace (B.seed i))) : ℤ) : ℝ) := by
  rw [value, hcomponents]
  simp only [Finset.sum_singleton]
  rw [componentPotentialOrZero_of_finite hC]
  exact_mod_cast oddSpin_mul_componentPotential_seed_eq_heightEdge_of_singleton
    (normalizedHeight ω) (normalizedHeight_zero ω)
    (normalizedHeight_oneLipschitz ω) (B.oddSeed i) hC hcomp

end AEActualBandData
end SquareIce.ComponentBandBridge
