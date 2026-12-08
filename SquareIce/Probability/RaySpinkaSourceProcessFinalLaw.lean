import SquareIce.Probability.RaySpinkaSourceProcessScale
import SquareIce.Probability.RaySpinkaSourceProcessPower
import SquareIce.Probability.RaySpinkaSecondLargeDomainResamplingClient

set_option warningAsError true

/-! Development candidate. Pass the final output law from the finite
exploration probability space to the existing second-resampling client.
There is no assumption that the random exploration can be recovered
from the final pair of colorings. -/

open scoped BigOperators ENNReal Topology
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.WholeInteriorLimit

noncomputable section

/-- Forget the auxiliary exploration randomness before resampling.
Only the original finite history space needs to carry the filtration. -/
theorem finalJoint_disagreement_eq
    {Ω X Y : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (law : PMF Ω) (f : Ω → X) (g : Ω → Y)
    (pad : X → Lattice → ZMod 3) (cmp : Y → X) (I : Finset Lattice)
    (hmeas : MeasurableSet {ω | (pad (f ω), pad (cmp (g ω))) ∈ interiorDisagreement I}) :
    Coupling.probability
      ((law.map fun ω => (f ω, g ω)).map fun xy => (xy.1, cmp xy.2))
      ((Prod.map pad pad) ⁻¹' interiorDisagreement I) =
      law.toMeasure.real {ω | (pad (f ω), pad (cmp (g ω))) ∈ interiorDisagreement I} := by
  rw [probability_map_preimage, probability_map_preimage]
  exact probability_eq_toMeasure_real law hmeas

/-- The exterior independence of the original explored pair is
preserved when the auxiliary history is forgotten. -/
theorem finalJoint_exteriorFactorization
    {Ω X Y E : Type*} [Fintype Ω] [Fintype X] [Fintype Y]
    (law : PMF Ω) (f : Ω → X) (g : Ω → Y) (e : X → E)
    (hind : ∀ (u : E → ℝ) (w : Y → ℝ),
      Coupling.expect law (fun ω => u (e (f ω)) * w (g ω)) =
        Coupling.expect law (fun ω => u (e (f ω))) *
        Coupling.expect law (fun ω => w (g ω))) :
    ExteriorFactorization (law.map fun ω => (f ω, g ω)) e := by
  intro u w
  rw [expect_map_fintype, PMF.map_comp, PMF.map_comp,
    expect_map_fintype, expect_map_fintype]
  exact hind u w

/-- The only additional internal step after the source-process
probability proof is a pushforward on the finite history space.
Apply the already checked second-resampling and plane-limit theorem
to that pushforward, preserving the exact first marginal. -/
theorem nonempty_properInteriorExteriorCoupling_of_finalHistoryLaws
    {Ω X Y : ℕ → Type*} [∀ n, Fintype (Ω n)]
    [∀ n, Fintype (X n)] [∀ n, Fintype (Y n)]
    [∀ n, Nonempty (X n)] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSingletonClass (Ω n)]
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSingletonClass (X n)]
    (law : ∀ n, PMF (Ω n))
    (f : ∀ n, Ω n → X n) (g : ∀ n, Ω n → Y n)
    (pad : ∀ n, X n → Lattice → ZMod 3)
    (hpad : ∀ n, Measurable (pad n)) (cmp : ∀ n, Y n → X n)
    (μ : ProbabilityMeasure SquareIce.TorusLimit.M7.ProperColoring)
    (D : ℕ → Set Lattice) (C : Set Lattice) (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n =>
      (pmfProbabilityMeasure ((law n).map (f n))).map (hpad n).aemeasurable)
      atTop (𝓝 (μ.map measurable_subtype_coe.aemeasurable)))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hind : ∀ n (u : (↥(D n \ C) → ZMod 3) → ℝ) (w : Y n → ℝ),
      Coupling.expect (law n) (fun ω => u (fun z => pad n (f n ω) z.1) * w (g n ω)) =
        Coupling.expect (law n) (fun ω => u (fun z => pad n (f n ω) z.1)) *
        Coupling.expect (law n) (fun ω => w (g n ω)))
    (hmeas : ∀ n, MeasurableSet {ω |
      (pad n (f n ω), pad n (cmp n (g n ω))) ∈ interiorDisagreement I})
    (hbound : ∀ᶠ n in atTop, (law n).toMeasure.real {ω |
      (pad n (f n ω), pad n (cmp n (g n ω))) ∈ interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2*ε)) := by
  let p : ∀ n, PMF (X n × Y n) := fun n =>
    (law n).map fun ω => (f n ω, g n ω)
  apply nonempty_properInteriorExteriorCoupling_of_secondResampling
    p pad hpad cmp μ D C I ε
  · simpa only [p, PMF.map_comp, Function.comp_def] using hμ
  · exact hD
  · intro n
    exact finalJoint_exteriorFactorization (law n) (f n) (g n)
      (fun x (z : ↥(D n \ C)) => pad n x z.1) (hind n)
  · filter_upwards [hbound] with n hn
    rw [show p n = (law n).map (fun ω => (f n ω, g n ω)) from rfl]
    rw [finalJoint_disagreement_eq (law n) (f n) (g n) (pad n) (cmp n) I (hmeas n)]
    exact hn

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
