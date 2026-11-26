import SquareIce.Probability.RaySpinkaFiniteNativeLawBridge
import SquareIce.Probability.RaySpinkaInitialLoopPosteriorClient

/-!
# Non-deterministic client of the finite native-law bridge

The radius-three Manhattan diamond has a nearest-neighbour connected exterior.
The existing `diamondPlus_finite` and alternating colourings are two distinct
members of its actual finite `0/1`-boundary Ray--Spinka configuration space.
We specialize the full native-gauge law equality to this domain and prove that
the one-site cylinder "origin colour = 2" has strictly positive probability.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment

namespace SquareIce.RaySpinka.FiniteNativeLawBridge.Client

open SquareIce.RaySpinka FiniteHeight
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteNativeLawBridge

noncomputable section

/-- The concrete non-singleton source domain. -/
def clientDomain : Finset (ℤ × ℤ) := diamond 3

/-- Its complement is nearest-neighbour connected by the existing generic
boundary-avoiding diamond path construction. -/
theorem clientDomain_exteriorConnected : ExteriorConnected clientDomain := by
  intro a b ha hb
  have h := InitialLoopPosterior.Client.diamond_complement_vertexConnected 3
  exact h.2 a (by simpa only [clientDomain, Set.mem_compl_iff, Finset.mem_coe] using ha)
    b (by simpa only [clientDomain, Set.mem_compl_iff, Finset.mem_coe] using hb)

/-- A convenient exterior anchor for the finite height lift. -/
def clientAnchor : ℤ × ℤ := (4, 4)

theorem clientAnchor_not_mem : clientAnchor ∉ clientDomain := by
  norm_num [clientAnchor, clientDomain, mem_diamond]

/-- The admissible alternating configuration. -/
noncomputable def clientZeroColoring :
    Coloring (squareLatticeModel clientDomain 0 1) :=
  alternatingSquareLatticeColoring clientDomain (by decide)

/-- The existing non-alternating admissible configuration with origin colour 2. -/
noncomputable def clientTwoColoring :
    Coloring (squareLatticeModel clientDomain 0 1) :=
  diamondPlus_finite

@[simp] theorem clientZeroColoring_origin :
    clientZeroColoring.1 diamondOrigin = 0 := by
  simp [clientZeroColoring, alternatingSquareLatticeColoring, alternatingColor,
    EvenVertex, diamondOrigin]

@[simp] theorem clientTwoColoring_origin :
    clientTwoColoring.1 diamondOrigin = 2 := by
  exact diamondPlusColor_zero

/-- The two configurations are genuinely different. -/
theorem clientColorings_ne : clientTwoColoring ≠ clientZeroColoring := by
  intro h
  have h0 := congrArg (fun c : Coloring (squareLatticeModel clientDomain 0 1) =>
    c.1 diamondOrigin) h
  rw [clientTwoColoring_origin, clientZeroColoring_origin] at h0
  exact (by decide : (2 : ZMod 3) ≠ 0) h0

/-- Every finite configuration has positive mass after full-plane extension. -/
theorem client_extended_point_mass_pos
    (c : Coloring (squareLatticeModel clientDomain 0 1)) :
    0 < extendedColoringLaw clientDomain (extendedProperColoring clientDomain c) := by
  rw [extendedColoringLaw_apply_extendedProperColoring, squareLatticeUniformLaw_apply]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

/-- The extended configurations remain distinct and both have positive mass. -/
theorem client_two_positive_configurations :
    extendedProperColoring clientDomain clientTwoColoring ≠
        extendedProperColoring clientDomain clientZeroColoring ∧
      0 < extendedColoringLaw clientDomain
        (extendedProperColoring clientDomain clientTwoColoring) ∧
      0 < extendedColoringLaw clientDomain
        (extendedProperColoring clientDomain clientZeroColoring) := by
  refine ⟨fun h => clientColorings_ne (extendedProperColoring_injective clientDomain h),
    client_extended_point_mass_pos _, client_extended_point_mass_pos _⟩

/-- The concrete one-site finite colour cylinder used for the positivity test. -/
def clientOriginTwoEvent : Set ProperColoring := {c | c.1 0 = 2}

/-- The non-alternating witness belongs to the one-site cylinder. -/
theorem client_extendedTwo_mem_originTwoEvent :
    extendedProperColoring clientDomain clientTwoColoring ∈ clientOriginTwoEvent := by
  change extendColor clientDomain clientTwoColoring 0 = 2
  have hmem : (0 : ℤ × ℤ) ∈ clientDomain := by
    norm_num [clientDomain, mem_diamond]
  rw [extendColor, dif_pos hmem]
  have hv : (⟨(0, 0), hmem⟩ : clientDomain) = diamondOrigin := by
    apply Subtype.ext
    rfl
  exact (congrArg (fun v : clientDomain => clientTwoColoring.1 v) hv).trans
    clientTwoColoring_origin

/-- **Positive actual finite-cylinder probability.**  This uses the existing
uniform finite Ray--Spinka law and its full-plane extension, not a test measure. -/
theorem client_originTwo_probability_pos :
    0 < (extendedColoringLaw clientDomain).toOuterMeasure clientOriginTwoEvent := by
  let target := extendedProperColoring clientDomain clientTwoColoring
  have hpoint : 0 < extendedColoringLaw clientDomain target :=
    client_extended_point_mass_pos _
  have hsingle : extendedColoringLaw clientDomain target =
      (extendedColoringLaw clientDomain).toOuterMeasure {target} :=
    (PMF.toOuterMeasure_apply_singleton _ _).symm
  have hsub : ({target} : Set ProperColoring) ⊆ clientOriginTwoEvent := by
    intro c hc
    rw [Set.mem_singleton_iff] at hc
    subst c
    exact client_extendedTwo_mem_originTwoEvent
  have hle := (extendedColoringLaw clientDomain).toOuterMeasure.mono hsub
  change (extendedColoringLaw clientDomain).toOuterMeasure {target} ≤
    (extendedColoringLaw clientDomain).toOuterMeasure clientOriginTwoEvent at hle
  exact hpoint.trans_le (hsingle.le.trans hle)

/-- The native law with the actual origin fibre really specializes to this
non-singleton domain; this is not merely a conditional interface. -/
theorem client_nativeGaugeLaw_eq :
    (nativeGaugeLaw clientDomain clientDomain_exteriorConnected
      clientAnchor clientAnchor_not_mem).map shiftedIceColoring =
    extendedColoringLaw clientDomain :=
  nativeGaugeLaw_map_shiftedIceColoring clientDomain clientDomain_exteriorConnected
    clientAnchor clientAnchor_not_mem

/-- The corresponding anchored native environment law is also inhabited by the
same concrete hypotheses. -/
theorem client_anchoredEnvironmentLaw_eq :
    anchoredEnvironmentLaw (extendedColoringProbability clientDomain) =
      nativeEnvironmentProbability clientDomain clientDomain_exteriorConnected
        clientAnchor clientAnchor_not_mem :=
  anchoredEnvironmentLaw_extendedColoringProbability clientDomain
    clientDomain_exteriorConnected clientAnchor clientAnchor_not_mem

end

end SquareIce.RaySpinka.FiniteNativeLawBridge.Client
