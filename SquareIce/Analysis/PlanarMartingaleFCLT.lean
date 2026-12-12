import SquareIce.Probability.WhittCorrectedBrownianApplication

/-! # Cited martingale functional central limit theorem

We state the planar square-integrable case of Whitt, *Proofs of the
martingale FCLT*, Theorem 2.1(ii), with continuous predictable covariations.
For the maximal jump condition we take the squared Euclidean norm and
positive integer horizons. These dominate the squared component jumps
on every compact interval. All conclusions concern the Skorokhod topology
on bounded time intervals.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped NNReal Topology
open SquareIce.InfiniteVolume
open SquareIce.FullPlaneWalk QuenchedJ1
open SquareIce.FullPlaneWalk.WhittCorrectedBrownianApplication

namespace SquareIce.FiniteCell.ShortInterval

/-- The external input concerns arbitrary martingales on a probability
space. We state the covariation hypotheses for the same filtration as
the martingales. -/
def WhittPlanarFCLT (M : StandardPlanarBrownianModel) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (N : ℕ → Filtration ℝ≥0 mΩ) (X : ℕ → ℝ → Ω → WithLp 2 (ℝ × ℝ))
    (B : ℕ → Axis → Axis → ℝ≥0 → Ω → ℝ),
    (∀ n z, X n 0 z = 0) →
    (∀ n z, JumpClock.IsCadlagPath (fun t => X n t z)) →
    (∀ n i, Martingale (fun (t : ℝ≥0) z => WhittCoordinateJump.planarCoordinate i (X n t z)) (N n) μ) →
    (∀ n i (t : ℝ≥0), MemLp (fun z => WhittCoordinateJump.planarCoordinate i (X n t z)) 2 μ) →
    (∀ n i j,
      (∀ t, Integrable (B n i j t) μ) ∧
      IsStronglyPredictable (N n) (B n i j) ∧
      (∀ z, LocallyBoundedVariationOn (fun t => B n i j t z) univ) ∧
      (∀ z, Continuous (fun t => B n i j t z)) ∧
      (∀ z, B n i j 0 z = 0) ∧
      Martingale (fun (t : ℝ≥0) z =>
        WhittCoordinateJump.planarCoordinate i (X n t z) * WhittCoordinateJump.planarCoordinate j (X n t z) - B n i j t z) (N n) μ) →
    (∀ n i j T, Integrable (fun z => realPathMaxJump (fun t => B n i j t z) T) μ) →
    (∀ (i j : Axis) (T : ℝ≥0), 0 < T → Tendsto (fun n =>
      ∫ z, realPathMaxJump (fun t => B n i j t z) T ∂μ) atTop (𝓝 0)) →
    (∀ i j (t : ℝ≥0), 0 < t → TendstoInDistribution
      (fun n z => B n i j t z) atTop (fun _ : Unit => if i = j then (t : ℝ) else 0)
      (fun _ => μ) (Measure.dirac ())) →
    (∀ m : ℕ, 0 < m →
      let J (n : ℕ) (z : Ω) := sSup ((fun t : ℝ =>
        ‖X n t z - Function.leftLim (fun u => X n u z) t‖ ^ 2) '' Ioc 0 (m:ℝ))
      (∀ n, Integrable (J n) μ) ∧ Tendsto (fun n => ∫ z, J n z ∂μ) atTop (𝓝 0)) →
    ∀ (H : ℝ≥0) (Y : ℕ → Ω → CadlagInterval H (WithLp 2 (ℝ × ℝ))),
      (∀ n z t, Y n z t = X n t.1 z) → (∀ n, StronglyMeasurable (Y n)) →
      TendstoInDistribution Y atTop (M.path H) (fun _ => μ) M.P

end SquareIce.FiniteCell.ShortInterval
