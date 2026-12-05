import SquareIce.Probability.RaySpinkaFiniteInteriorArrowDLR

set_option warningAsError true
set_option autoImplicit false

/-!
# Nonvacuity and existence clients for the native finite-interior DLR theorem

The two adjacent sites in `twoSiteInterior` rule out a hidden singleton-only
reading of the multi-site theorem.  The existence client uses the already
accepted coherent-phase limit constructor; no new limit is postulated.
-/

open scoped BigOperators ENNReal ProbabilityTheory
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment InfiniteVolume

namespace SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client

open SquareIce.RaySpinka SquareIce.TorusLimit SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.OneSiteConditional
open SquareIce.RaySpinka.FiniteInteriorConditional
open SquareIce.RaySpinka.FiniteInteriorArrowDLR
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

/-- The restriction of every actual proper colouring is locally compatible
with its own full exterior. -/
theorem finiteInteriorCompatible_nativeRestriction (c : ProperColoring)
    (I : Finset Lattice) :
    FiniteInteriorCompatible I c.1 (fun v : I => c.1 v.1) := by
  constructor
  · intro v w hvw
    exact (isProperColoring_iff_adjacent c.1).mp c.2 v.1 w.1 hvw
  · intro v w _hw hvw
    exact (isProperColoring_iff_adjacent c.1).mp c.2 v.1 w hvw

/-- Every proper colouring gives a nonempty compatible finite-interior pattern
and lies in the corresponding joint cylinder. -/
theorem exists_compatible_pattern_of_nativeColoring (c : ProperColoring)
    (I J : Finset Lattice) :
    ∃ α : InteriorPattern I, FiniteInteriorCompatible I c.1 α ∧
      c ∈ finiteInteriorCylinder I J c.1 α := by
  refine ⟨fun v : I => c.1 v.1, finiteInteriorCompatible_nativeRestriction c I,
    (fun w _hw => rfl), ?_⟩
  intro w hwI
  rw [globalizePattern_of_mem _ hwI]

/-- A genuine adjacent two-site interior, rather than a disguised singleton. -/
def twoSiteInterior : Finset Lattice := {0, (1, 0)}

lemma zero_mem_twoSiteInterior : (0 : Lattice) ∈ twoSiteInterior := by
  simp [twoSiteInterior]

lemma eastZero_mem_twoSiteInterior : ((1, 0) : ℤ × ℤ) ∈ twoSiteInterior := by
  simp [twoSiteInterior]

lemma twoSiteInterior_card : twoSiteInterior.card = 2 := by
  decide

/-- The `0/1` alternating proper colouring supplies an explicit compatible
pattern on the adjacent two-site interior. -/
theorem alternating_twoSite_compatible :
    FiniteInteriorCompatible twoSiteInterior (alternatingColor 0 1)
      (fun v : twoSiteInterior => alternatingColor 0 1 v.1) := by
  let c : ProperColoring := ⟨alternatingColor 0 1,
    isProperColoring_alternatingColor (by decide)⟩
  exact finiteInteriorCompatible_nativeRestriction c twoSiteInterior

/-- The accepted coherent-phase constructor gives a limit satisfying both the
multi-site colour and native-arrow finite-interior DLR interfaces. -/
theorem exists_largeDiamondLimit_finiteInteriorArrowDLR
    {ρ : ℕ → ℝ} (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3) :
    ∃ μ : ProbabilityMeasure ProperColoring,
      (Tendsto (fun n => extendedColoringProbability
        (sourceLargeDiamond 0 n).enclosed) atTop (𝓝 μ)) ∧
      HasUniformFiniteInteriorPosterior μ ∧ HasNativeArrowFiniteInteriorDLR μ := by
  obtain ⟨μ, hμ, _hshift, _hdisintegration, _huniform⟩ :=
    ProtectedHistoryPhase.exists_largeDiamondLimit_coherentPhase S a₀
  exact ⟨μ, hμ, largeDiamond_hasUniformFiniteInteriorPosterior hμ,
    largeDiamond_hasNativeArrowFiniteInteriorDLR hμ⟩

end
end SquareIce.RaySpinka.FiniteInteriorArrowDLR.Client
