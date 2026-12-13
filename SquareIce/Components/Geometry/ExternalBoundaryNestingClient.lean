import SquareIce.Components.Geometry.ExternalBoundaryNesting
import SquareIce.Components.Geometry.NestedTent

/-!
# Nondegenerate nested-tent client of the external-boundary interface

The two explicit diamonds are actual opposite-sign agreement circuits around
the radius-three and radius-five NestedTent components.  Both potentials are
active at `seedInner`.  Consequently the constant-positive `boundarySign`
placeholder used by the older generic `fullGeometry` cannot support the DKKLM
nesting interface on this nondegenerate pair, even though the chosen interiors
are strictly nested and every potential/fill is the actual one.

This is a deterministic full-plane height client and an obstruction test, not
the full-plane square-ice probability law and not a proof of E4.
-/

open scoped BigOperators ENNReal Topology
open Finset MeasureTheory ProbabilityTheory Filter Classical

namespace SquareIce
namespace NestedTent

open Components ComponentBandBridge InfiniteVolume

/-- The selected-face diamond of Manhattan radius four, closed by repeating
its first vertex. -/
def innerExternalCircuit : List Lattice :=
  [(4,0),(3,1),(2,2),(1,3),(0,4),(-1,3),(-2,2),(-3,1),(-4,0),
    (-3,-1),(-2,-2),(-1,-3),(0,-4),(1,-3),(2,-2),(3,-1),(4,0)]

/-- The selected-face diamond of Manhattan radius six. -/
def childExternalCircuit : List Lattice :=
  [(6,0),(5,1),(4,2),(3,3),(2,4),(1,5),(0,6),(-1,5),(-2,4),(-3,3),
    (-4,2),(-5,1),(-6,0),(-5,-1),(-4,-2),(-3,-3),(-2,-4),(-1,-5),
    (0,-6),(1,-5),(2,-4),(3,-3),(4,-2),(5,-1),(6,0)]

/-- The radius-four diamond is an actual selected-spin-positive agreement
circuit of the radial full-plane height. -/
theorem signedCircuit_innerExternalCircuit :
    SignedAgreementCircuit height 1 innerExternalCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, innerExternalCircuit,
    AgreementDiagonal, height, profile, radius, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- The radius-six diamond is an actual selected-spin-negative agreement
circuit of the radial full-plane height. -/
theorem signedCircuit_childExternalCircuit :
    SignedAgreementCircuit height (-1) childExternalCircuit := by
  norm_num [SignedAgreementCircuit, SignedAgreementPath, childExternalCircuit,
    AgreementDiagonal, height, profile, radius, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- Opposite actual selected signs force disjoint circuit vertices. -/
theorem innerExternalCircuit_disjoint_childExternalCircuit :
    innerExternalCircuit.Disjoint childExternalCircuit :=
  disjoint_signedAgreementCircuit_one_neg_one
    signedCircuit_innerExternalCircuit signedCircuit_childExternalCircuit

/-- The radius-three component has nonzero actual potential at its odd seed. -/
theorem inner_active_at_seedInner :
    componentPotential height seedInner finite_inner seedInner ≠ 0 := by
  change componentPotential height seedInner finite_inner (3, 0) ≠ 0
  rw [potential_inner_axis.2.1]
  norm_num

/-- The radius-five component also has nonzero actual potential at the same
radius-three odd face. -/
theorem child_active_at_seedInner :
    componentPotential height seedChild finite_child seedInner ≠ 0 := by
  change componentPotential height seedChild finite_child (3, 0) ≠ 0
  rw [potential_child_axis.2.1]
  norm_num

/-- Indices for the nondegenerate two-component client. -/
def pairSeed : Fin 2 → Lattice := ![seedInner, seedChild]

lemma pairFinite (i : Fin 2) :
    (complementComponent height (pairSeed i)).Finite := by
  fin_cases i
  · exact finite_inner
  · exact finite_child

/-- A deliberately incorrect placeholder geometry: its potentials and dual
fills are actual, its interiors are strictly nested balls, but every boundary
sign is set to `1`, just as in the older generic full-plane carrier. -/
noncomputable def constantSignPairGeometry : Components.Geometry (Fin 2) (ℝ × ℝ) Lattice where
  toAmbient := Components.integerToPlane
  potential i := componentPotential height (pairSeed i) (pairFinite i)
  fill i := planeFill height (pairSeed i) (pairFinite i)
  interior i := Metric.ball 0 (![(4 : ℝ), 6] i)
  boundarySign _ := 1
  boundarySign_values _ := Or.inl rfl
  fill_bounded i := planeFill_bounded height (pairSeed i) (pairFinite i)

lemma constantSignPairGeometry_inner_active :
    constantSignPairGeometry.Active 0 seedInner := inner_active_at_seedInner

lemma constantSignPairGeometry_child_active :
    constantSignPairGeometry.Active 1 seedInner := child_active_at_seedInner

/-- The radius-four ball is strictly contained in the radius-six ball. -/
lemma constantSignPairGeometry_prec :
    constantSignPairGeometry.Prec 0 1 := by
  change Metric.ball (0 : ℝ × ℝ) 4 ⊂ Metric.ball 0 6
  refine ⟨Metric.ball_subset_ball (by norm_num), ?_⟩
  intro hsubset
  have hmem : (5, 0) ∈ Metric.ball (0 : ℝ × ℝ) 6 := by
    norm_num [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
  have hout : (5, 0) ∉ Metric.ball (0 : ℝ × ℝ) 4 := by
    norm_num [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
  exact hout (hsubset hmem)

/-- The two active components are consecutive in this two-element index
family, independently of any probabilistic input. -/
lemma constantSignPairGeometry_consecutive :
    constantSignPairGeometry.ConsecutiveAt seedInner 0 1 := by
  refine ⟨constantSignPairGeometry_inner_active,
    constantSignPairGeometry_child_active, constantSignPairGeometry_prec, ?_⟩
  intro e he hbetween
  fin_cases e
  · exact hbetween.1.2 Set.Subset.rfl
  · exact hbetween.2.2 Set.Subset.rfl

/-- Sharp obstruction: the actual two-component nested client cannot inhabit
`DKKLMInput` with constant exterior sign `1`.  External selected signs and
their alternation are genuinely missing data, not a definitional convenience. -/
theorem not_dkklmInput_constantSignPairGeometry :
    ¬ Components.DKKLMInput constantSignPairGeometry := by
  intro N
  have hs := N.sign_alternation constantSignPairGeometry_consecutive
  norm_num [constantSignPairGeometry] at hs

/-- The corrected signs are read from actual circuit vertices, not assigned
arbitrarily: the first vertices have exactly the two computed spins. -/
theorem externalCircuit_signs :
    evenSpin height (4, 0) = 1 ∧ evenSpin height (6, 0) = -1 :=
  parent_child_exterior_sign_alternation

end NestedTent
end SquareIce
