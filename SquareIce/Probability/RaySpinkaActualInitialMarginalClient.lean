import SquareIce.Probability.RaySpinkaActualInitialDomains
import SquareIce.Probability.RaySpinkaIndependentFiniteHistory

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! The actual initial pair of finite Ray--Spinka laws.  The larger colouring
may be explored first, while the smaller colouring is independently retained.
The product law has exact alternating-boundary uniform marginals and satisfies
the exterior factorization consumed by finite second resampling. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ActualInitialMarginal

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess.IndependentFiniteHistory

noncomputable section

/-- Actual larger and smaller finite colouring carriers. -/
abbrev LargeColoring (t j : ℕ) :=
  Coloring (squareLatticeModel (sourceLargeDiamond t j).enclosed 0 1)
abbrev SmallColoring (t : ℕ) :=
  Coloring (squareLatticeModel (sourceSmallDiamond t).enclosed 0 1)

local instance largeColoringNonempty (t j : ℕ) : Nonempty (LargeColoring t j) :=
  squareLatticeColoringNonempty _ (by decide : (0 : ZMod 3) ≠ 1)
local instance smallColoringNonempty (t : ℕ) : Nonempty (SmallColoring t) :=
  squareLatticeColoringNonempty _ (by decide : (0 : ZMod 3) ≠ 1)

/-- The initial joint law on the actual nested finite colouring carriers.
The first coordinate is the larger-domain sample; the second is the original
smaller-domain sample.  No conditional or truncated surrogate law is used. -/
noncomputable def actualInitialPairLaw (t j : ℕ) : PMF
    (LargeColoring t j ×
      SmallColoring t) :=
  independentColoringCoupling
    (squareLatticeUniformLaw (sourceLargeDiamond t j).enclosed
      (by decide : (0 : ZMod 3) ≠ 1))
    (squareLatticeUniformLaw (sourceSmallDiamond t).enclosed
      (by decide : (0 : ZMod 3) ≠ 1))

/-- Every charged initial pair has exactly the product of its two genuine
uniform finite point masses. -/
theorem actualInitialPairLaw_apply (t j : ℕ)
    (c : LargeColoring t j)
    (d : SmallColoring t) :
    actualInitialPairLaw t j (c, d) =
      squareLatticeUniformLaw (sourceLargeDiamond t j).enclosed
        (by decide : (0 : ZMod 3) ≠ 1) c *
      squareLatticeUniformLaw (sourceSmallDiamond t).enclosed
        (by decide : (0 : ZMod 3) ≠ 1) d := by
  exact independentColoringCoupling_apply _ _ c d

/-- The larger marginal is exactly the uniform alternating-boundary law on
the actual larger diamond. -/
@[simp] theorem actualInitialPairLaw_map_fst (t j : ℕ) :
    (actualInitialPairLaw t j).map Prod.fst =
      squareLatticeUniformLaw (sourceLargeDiamond t j).enclosed
        (by decide : (0 : ZMod 3) ≠ 1) := by
  exact independentColoringCoupling_fst _ _

/-- The smaller marginal is exactly the uniform alternating-boundary law on
the actual non-square diamond, not a marginal read off the larger sample. -/
@[simp] theorem actualInitialPairLaw_map_snd (t j : ℕ) :
    (actualInitialPairLaw t j).map Prod.snd =
      squareLatticeUniformLaw (sourceSmallDiamond t).enclosed
        (by decide : (0 : ZMod 3) ≠ 1) := by
  exact independentColoringCoupling_snd _ _

/-- The actual initial laws factor every larger exterior observable against
the complete smaller sample. -/
theorem actualInitialPairLaw_exteriorFactorization {X : Type*} (t j : ℕ)
    (e : LargeColoring t j → X) :
    ExteriorFactorization (actualInitialPairLaw t j) e := by
  exact independentColoringCoupling_exteriorFactorization _ _ e

/-- Concrete evidence that the smaller source domain is an actual diamond,
not its unexpanded axis-aligned bounding square. -/
theorem sourceSmallDiamond_not_boundingVertexBox :
    (sourceSmallDiamond 16).enclosed ≠ vertexBox 0 4 := by
  intro heq
  have hbox : ((4 : ℤ), (4 : ℤ)) ∈ vertexBox 0 4 := by
    norm_num [vertexBox]
  have hnot : ((4 : ℤ), (4 : ℤ)) ∉ (sourceSmallDiamond 16).enclosed := by
    change ((4 : ℤ), (4 : ℤ)) ∉ diamond 4
    rw [mem_diamond_iff_latticeRadius]
    norm_num [latticeRadius]
  rw [← heq] at hbox
  exact hnot hbox

/-- The independent initial laws instantiate the actual finite-history
consumer.  Convergence and the complete disagreement estimate remain explicit
premises; no source-process probability estimate is hidden in this theorem. -/
theorem nonempty_properInteriorExteriorCoupling_of_actualInitialPairLaws
    (t : ℕ)
    [∀ n, MeasurableSpace (LargeColoring t n)]
    [∀ n, MeasurableSingletonClass (LargeColoring t n)]
    [MeasurableSpace (SmallColoring t)]
    [MeasurableSingletonClass (SmallColoring t)]
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability
      (sourceLargeDiamond t n).enclosed) atTop (𝓝 μ))
    (hbound : ∀ᶠ n in atTop, (actualInitialPairLaw t n).toMeasure.real {ω |
      (extendColor (sourceLargeDiamond t n).enclosed ω.1,
        extendColor (sourceSmallDiamond t).enclosed ω.2) ∈
          interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  apply nonempty_properInteriorExteriorCoupling_of_independentActualFiniteHistory
    (fun n => (sourceLargeDiamond t n).enclosed) (sourceSmallDiamond t).enclosed
    (fun n => (sourceLargeDiamond_admissible t n).2.2.2.2)
    μ C I ε hμ (sourceLargeDiamond_exhausts t)
  simpa only [actualInitialPairLaw] using hbound

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess.ActualInitialMarginal
