import SquareIce.TorusLimit.HomogeneousCircuitMarkov
import SquareIce.TorusLimit.PartialCircuitExploredObstruction

/-!
# A hypothesis obstruction for the homogeneous interior-circuit bound

The homogeneous Markov identity does not by itself supply a positive circuit
estimate. In fact, an unqualified lower bound over every `PolarDomain` is
false: the existing positive-mass two-torus boundary has empty interior, so
its actual interior negative-annular-circuit event is empty.

This is only an obstruction to omitting the nondegenerate annular hypotheses
of DKKLM Corollary 16.6/Lemma 19.4. It is not a counterexample to either of
those results, and it proves no positive circuit estimate.
-/

open scoped BigOperators ENNReal NNReal
open SquareIce Environment.Torus MeasureTheory

namespace SquareIce.TorusLimit.DKKLMAuxiliary.HomogeneousCircuitObstruction

open InfiniteVolume DKKLMPolarExplored Homogeneous

noncomputable section

local instance obstructionZeroWindingNonempty : Nonempty (ZeroWindingEnvironment 2) :=
  zeroWindingEnvironment_nonempty 0

/-- The actual event that a negative signed agreement circuit lies in the
prescribed annulus and is read entirely from the polar interior. -/
def interiorNegativeAnnularCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) : Set (ZeroWindingState L) :=
  {a | ∃ γ : List Lattice,
    SignedAgreementCircuit (twoGaugeHeight a.1) (-1) γ ∧
    CircuitInAnnulus seed r R γ ∧ ∀ z ∈ γ, D.Inside z}

/-- This annular circuit event has exactly the interior measurability consumed
by the homogeneous Markov identity; auxiliary open edges are irrelevant. -/
theorem isPolarInteriorEvent_interiorNegativeAnnularCircuitEvent {L : ℕ} [NeZero L]
    (D : PolarDomain L) (seed : Lattice) (r R : ℕ) :
    IsPolarInteriorEvent D (interiorNegativeAnnularCircuitEvent D seed r R) := by
  intro a b hs _he
  constructor
  · rintro ⟨γ, hC, hann, hγ⟩
    refine ⟨γ, ?_, hann, hγ⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hγ z hz) he)).mp hC
  · rintro ⟨γ, hC, hann, hγ⟩
    refine ⟨γ, ?_, hann, hγ⟩
    exact (signedAgreementCircuit_congr_of_evenSpin
      (fun z hz he => hs z (hγ z hz) he)).mpr hC

/-- A signed circuit is nonempty. Consequently no interior negative circuit
can occur when the domain has no interior faces, independently of the
annulus parameters and of the probability law. -/
theorem interiorNegativeAnnularCircuitEvent_eq_empty_of_forall_not_inside
    {L : ℕ} [NeZero L] (D : PolarDomain L) (seed : Lattice) (r R : ℕ)
    (hD : ∀ z, ¬ D.Inside z) :
    interiorNegativeAnnularCircuitEvent D seed r R = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a
  rintro ⟨γ, hC, _hann, hγ⟩
  have hlen : 5 ≤ γ.length := hC.2.2.2
  have hne : γ ≠ [] := by
    intro hnil
    subst γ
    simp at hlen
  exact hD _ (hγ _ (List.head_mem hne))

/-- The normalized conditional ratio on the existing actual two-torus
homogeneous boundary is zero, although that boundary has positive mass. -/
theorem zeroWindingPMF_toyInteriorNegativeAnnularCircuit_ratio
    (seed : Lattice) (r R : ℕ) :
    (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
        ({a | Boundary toyDomain a} ∩
          interiorNegativeAnnularCircuitEvent toyDomain seed r R) /
      (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary toyDomain a} = 0 := by
  rw [interiorNegativeAnnularCircuitEvent_eq_empty_of_forall_not_inside
    toyDomain seed r R (by intro z; simp [PolarDomain.Inside, toyDomain])]
  simp

/-- The conditioning event is genuinely nondegenerate: it has positive mass,
while the associated circuit ratio is exactly zero. -/
theorem zeroWindingPMF_toyBoundary_pos_and_interiorNegativeAnnularCircuit_ratio
    (seed : Lattice) (r R : ℕ) :
    0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary toyDomain a} ∧
      (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
          ({a | Boundary toyDomain a} ∩
            interiorNegativeAnnularCircuitEvent toyDomain seed r R) /
        (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary toyDomain a} = 0 :=
  ⟨zeroWindingPMF_toyBoundary_pos,
    zeroWindingPMF_toyInteriorNegativeAnnularCircuit_ratio seed r R⟩

/-- No positive constant can give a lower bound for every actual two-torus
homogeneous boundary with positive mass, even at the fixed parameter `c = 1`.
Instantiating this universal statement at `toyDomain` gives `δ ≤ 0`. -/
theorem no_positive_uniformTwoTorusHomogeneousCircuitBound :
    ¬ ∃ δ : ℝ≥0∞, 0 < δ ∧
      ∀ D : PolarDomain 2, ∀ seed : Lattice, ∀ r R : ℕ,
        0 < (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary D a} →
          δ ≤ (zeroWindingPMF 2 1 le_rfl).toOuterMeasure
              ({a | Boundary D a} ∩
                interiorNegativeAnnularCircuitEvent D seed r R) /
            (zeroWindingPMF 2 1 le_rfl).toOuterMeasure {a | Boundary D a} := by
  rintro ⟨δ, hδ, hbound⟩
  have hb := hbound toyDomain (0, 0) 4 16 zeroWindingPMF_toyBoundary_pos
  rw [zeroWindingPMF_toyInteriorNegativeAnnularCircuit_ratio (0, 0) 4 16] at hb
  exact (not_le_of_gt hδ) hb

end

end SquareIce.TorusLimit.DKKLMAuxiliary.HomogeneousCircuitObstruction
