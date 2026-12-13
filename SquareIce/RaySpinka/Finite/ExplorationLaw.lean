import Mathlib.Probability.Process.Filtration
import SquareIce.RaySpinka.Finite.FiniteHeight
import SquareIce.RaySpinka.Limit.Covariance
import SquareIce.InfiniteVolume.Basic

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory ProbabilityTheory SquareIce InfiniteVolume
namespace SquareIce.RaySpinka
open FiniteHeight

/-- The finite exploration in Ray–Spinka, §4.2. We record the law of the
two colourings, the retained domains and the success events. We impose the
two conditional probability bounds separately. -/
structure ExplorationLaw (D E : Finset Lattice) (N : ℕ) where
  law : PMF (Fin N)
  large : Fin N → Coloring (squareLatticeModel D 0 1)
  small : Fin N → Coloring (squareLatticeModel E 0 1)
  large_marginal : law.map large = squareLatticeUniformLaw D
    (by decide : (0 : ZMod 3) ≠ 1)
  small_marginal : law.map small = squareLatticeUniformLaw E
    (by decide : (0 : ZMod 3) ≠ 1)
  exterior_independence :
    ∀ (f : (↥((↑D : Set Lattice) \
          ↑E) → ZMod 3) → ℝ)
      (g : Coloring (squareLatticeModel E 0 1) → ℝ),
      Coupling.expect law (fun ω => f (fun z =>
        extendColor D (large ω) z.1) * g (small ω)) =
      Coupling.expect law (fun ω => f (fun z =>
        extendColor D (large ω) z.1)) *
      Coupling.expect law (fun ω => g (small ω))
  history : Filtration ℕ (inferInstance : MeasurableSpace (Fin N))
  retained : ℕ → Fin N → Option (Finset Lattice)
  success : ℕ → Fin N → Prop
  initial : ∀ ω, retained 0 ω = some E
  nested : ∀ i ω I, retained (i + 1) ω = some I →
    ∃ J, retained i ω = some J ∧ I ⊆ J
  retained_measurable : ∀ (i : ℕ) (A : Set (Option (Finset Lattice))),
    MeasurableSet[history i] (retained i ⁻¹' A)
  success_measurable : ∀ i, MeasurableSet[history i] {ω | success i ω}
  common_interior : ∀ i ω I, success i ω → retained i ω = some I →
    ∀ z ∈ I, extendColor D (large ω) z =
      extendColor E (small ω) z

end SquareIce.RaySpinka
