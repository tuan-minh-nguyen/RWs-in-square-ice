import SquareIce.Probability.RaySpinkaActualFiniteHistoryLaw
import SquareIce.Probability.RaySpinkaAdaptiveExteriorIndependence

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Independent finite histories on the actual alternating-boundary colouring
carriers.  This instantiates the finite-history consumer with the product law
rather than leaving its joint law and exterior independence as hypotheses. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess.IndependentFiniteHistory

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess

noncomputable section

variable {V W X : Type*} [Fintype V] [Fintype W]

/-- The independent pair has the exact exterior/whole-second factorization
used by second large-domain resampling. -/
theorem independentColoringCoupling_exteriorFactorization
    {M : FiniteColoringModel V} {N : FiniteColoringModel W}
    [Nonempty (Coloring M)]
    (ν₁ : PMF (Coloring M)) (ν₂ : PMF (Coloring N)) (e : Coloring M → X) :
    ExteriorFactorization (independentColoringCoupling ν₁ ν₂) e := by
  intro u w
  rw [independentColoringCoupling_fst, independentColoringCoupling_snd]
  exact independentColoringCoupling_expect_mul ν₁ ν₂ (fun c => u (e c)) w

/-- The initial independent colouring laws instantiate the actual finite-history
consumer.  Only convergence and the disagreement estimate remain as inputs. -/
theorem nonempty_properInteriorExteriorCoupling_of_independentActualFiniteHistory
    (D : ℕ → Finset Lattice) (E : Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel E 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel E 0 1))]
    (hDE : ∀ n, StrictColoringDomainInclusion E (D n))
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hbound : ∀ᶠ n in atTop,
      (independentColoringCoupling
        (squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
        (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1))).toMeasure.real
        {ω | (extendColor (D n) ω.1, extendColor E ω.2) ∈
          interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2 * ε)) := by
  let _ : ∀ n, Nonempty (Coloring (squareLatticeModel (D n) 0 1)) := fun n =>
    squareLatticeColoringNonempty _ (by decide : (0 : ZMod 3) ≠ 1)
  apply nonempty_properInteriorExteriorCoupling_of_actualFiniteHistory
    D E hDE
    (fun n => independentColoringCoupling
      (squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
      (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1)))
    (fun _ => Prod.fst) (fun _ => Prod.snd)
    (fun n => independentColoringCoupling_fst _ _)
    μ C I ε hμ hD
  · intro n u w
    have hfact := independentColoringCoupling_exteriorFactorization
      (squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
      (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1))
      (fun c (z : ↥((D n : Set Lattice) \ C)) => extendColor (D n) c z.1) u w
    rw [expect_map_fintype
        (independentColoringCoupling
          (squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
          (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1))) Prod.fst
        (fun c => u (fun z => extendColor (D n) c z.1)),
      expect_map_fintype
        (independentColoringCoupling
          (squareLatticeUniformLaw (D n) (by decide : (0 : ZMod 3) ≠ 1))
          (squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1))) Prod.snd w] at hfact
    exact hfact
  · filter_upwards [hbound] with n hn
    simpa only [extendColor_embedNestedColoring] using hn

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess.IndependentFiniteHistory
