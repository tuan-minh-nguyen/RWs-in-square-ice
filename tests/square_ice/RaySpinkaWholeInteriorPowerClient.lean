/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaProtectedWholeInteriorLimitClient

/- Client checks for the exact doubled protected tolerance and whole rate. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.WholeInteriorPower.Client

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka.ProperLimitIdentification
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.WholeRegionCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeInteriorPower

noncomputable section
set_option warningAsError true

/-- The whole-support `hrate` needs no separate pointwise estimate. -/
example {μ : ProbabilityMeasure ProperColoring} {S : Set Lattice}
    {K : Finset Lattice} {ε : ℝ} (c : ProperInteriorExteriorCoupling μ S K ε) :
    (c.toUnitNativeColoringExteriorCoupling.law :
      Measure (ProperColoring × ProperColoring)).real
      (finiteColoringDisagreement K) ≤ ε := by
  rw [finiteColoringDisagreement_eq_properInteriorDisagreement]
  exact c.disagreement_le

/-- Exact intended-law covariance after the second-resampling factor two. -/
example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice))
    (hJK : ∀ j ∈ J, j.2 ∈ K ∧ j.2 - arrowPrevious j.1 ∈ K)
    {C ρ α : ℝ}
    (c : ProperInteriorExteriorCoupling μ S K (2 * (C * ρ ^ α)))
    (F G : Environment → ℝ)
    (He : (↥(Set.univ \ arrowUnsupportedBy S) → ℤ) → ℝ) (hHe : Measurable He)
    (hGdef : ∀ ω, G ω = He (fun j : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow j.1.1 ω j.1.2))
    (hFmeas : Measurable F) {q : ℝ} (hq : 2 < q)
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) E.model.π)
    (hGq : MemLp G (ENNReal.ofReal q) E.model.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η) :
    |(∫ ω, F ω * G ω ∂E.model.π) - (∫ ω, F ω ∂E.model.π) *
        (∫ ω, G ω ∂E.model.π)| ≤
      2 * (2 * C) ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) E.model.π *
        lpNorm G (ENNReal.ofReal q) E.model.π * ρ ^ (α * (1 - 2 / q)) := by
  exact abs_covariance_le_of_properInteriorExteriorCoupling_balanced_q_power
    H U E hmax S K J _ hJK c F G He hHe hGdef hFmeas hq
    (by positivity) hρ hFq hGq hlocal (by ring_nf; exact le_rfl)

end

end SquareIce.RaySpinka.WholeInteriorPower.Client
