/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeInteriorLimit

/-!
# Clients for whole-interior full-plane limits

The first client exposes exactly the faithful finite inputs still required from
the two-domain splice.  The second uses the integrated maximal-entropy common
marginal theorem to instantiate the actual balanced native square-ice law.
Neither client supplies the finite splice bound itself.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction ENNReal ProbabilityTheory Topology

namespace SquareIce.RaySpinka.WholeInteriorLimit.Client

open SquareIce Environment InfiniteVolume
open SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.TorusLimit.CommonLimit.Bridge
open SquareIce.TorusLimit.CommonLimitConstruction
open SquareIce.TorusLimit.Entropy
open SquareIce.RaySpinka LimitCoupling NativeColoringCoupling NativeCellCovariance
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.RaySpinka.ProperLimitIdentification

noncomputable section
set_option warningAsError true

/-- Exact finite-to-full-plane client: faithful finite couplings produce a
coupling of two copies of the proper full-plane law with the required exterior
independence and one whole-interior disagreement bound. -/
example
    (Q : ℕ → ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3)))
    (μ : ProbabilityMeasure ProperColoring) (D : ℕ → Set Lattice) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hfst : Tendsto (fun n => (Q n).map measurable_fst.aemeasurable) atTop
      (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hsnd : Tendsto (fun n => (Q n).map measurable_snd.aemeasurable) atTop
      (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ s : Lattice, ∀ᶠ n in atTop, s ∈ D n)
    (hind : ∀ n, IndepFun
      (fun (ω : (Lattice → ZMod 3) × (Lattice → ZMod 3))
        (s : ↥(D n \ C)) => ω.1 s.1)
      Prod.snd (Q n : Measure _))
    (hbound : ∀ᶠ n in atTop,
      (Q n : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real
        (interiorDisagreement I) ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I ε) := by
  exact nonempty_properInteriorExteriorCoupling Q μ D C I ε
    hfst hsnd hD hind hbound

/-- Actual common-law consumer: after the cited maximal-entropy identification,
no additional arrow-marginal hypothesis remains in the native transport. -/
example
    (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy)
    (E : E1.BalancedPlaneLimit) {μ : ProbabilityMeasure ProperColoring}
    (hmax : IsMaxEntropyColoringLaw boxTopologicalEntropy μ)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice)) (ε : ℝ)
    (hJK : ∀ q ∈ J, q.2 ∈ K ∧ q.2 - arrowPrevious q.1 ∈ K)
    (c : ProperInteriorExteriorCoupling μ S K ε) :
    NativeInteriorExteriorCoupling E.model Set.univ (arrowUnsupportedBy S) J ε := by
  exact nativeInteriorExteriorCouplingOfColoring E.model μ
    (map_environmentOfColoring_eq_balancedModel H U E hmax) S K J ε hJK c

/-- Native covariance consumer with the literal whole-event mass, rather than
its cardinality-times-pointwise upper bound. -/
example
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) (hF4 : MemLp F 4 D.π) (hH4 : MemLp H 4 D.π)
    (hlocal : ∀ ω η, (∀ q ∈ J, arrow q.1 ω q.2 = arrow q.1 η q.2) →
      F ω = F η) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * Real.sqrt (Real.sqrt (∫ ω, F ω ^ 4 ∂D.π) *
        Real.sqrt (∫ ω, H ω ^ 4 ∂D.π)) * Real.sqrt ε := by
  exact abs_covariance_le_of_nativeInteriorExteriorCoupling D
    c F H He hHe hHdef hFmeas hF4 hH4 hlocal

/-- The proper event really is disagreement somewhere in the entire finite
interior, not a scalar point-disagreement condition. -/
example (I : Finset Lattice) (z : ProperColoring × ProperColoring) :
    z ∈ properInteriorDisagreement I ↔ ∃ v ∈ I, z.1.1 v ≠ z.2.1 v := by
  exact mem_properInteriorDisagreement_iff

end

end SquareIce.RaySpinka.WholeInteriorLimit.Client
