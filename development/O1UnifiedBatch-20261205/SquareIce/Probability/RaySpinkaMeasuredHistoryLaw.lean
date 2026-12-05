import SquareIce.Probability.RaySpinkaActualFiniteHistoryLaw
import Mathlib.Probability.ProbabilityMassFunction.Basic

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! Only the final two configurations need be finite. In particular, an
exploration which uses auxiliary random variables need not be supported on
a finite history space, nor must the filtration be recoverable from its output.
The final-law construction preserves the exact finite marginals, independence,
and the complete interior-disagreement event. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7

noncomputable section

variable {Ω X Y E : Type*}
variable [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
variable [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
variable [Fintype X] [Fintype Y]

/-- Take the joint law of the two output configurations on their actual
finite state space. No finiteness premise on the exploration space. -/
def measuredFinalJoint (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g) : PMF (X × Y) := by
  letI : IsProbabilityMeasure (Measure.map (fun ω => (f ω,g ω)) μ) :=
    Measure.isProbabilityMeasure_map (hf.prodMk hg).aemeasurable
  exact (Measure.map (fun ω => (f ω,g ω)) μ).toPMF

@[simp] theorem measuredFinalJoint_toMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g) :
    (measuredFinalJoint μ f g hf hg).toMeasure =
      Measure.map (fun ω => (f ω,g ω)) μ := by
  unfold measuredFinalJoint
  exact Measure.toPMF_toMeasure _

@[simp] theorem measuredFinalJoint_fst_toMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g) :
    ((measuredFinalJoint μ f g hf hg).map Prod.fst).toMeasure = Measure.map f μ := by
  rw [← PMF.toMeasure_map Prod.fst _ measurable_fst,
    measuredFinalJoint_toMeasure, Measure.map_map measurable_fst (hf.prodMk hg)] <;> rfl

@[simp] theorem measuredFinalJoint_snd_toMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g) :
    ((measuredFinalJoint μ f g hf hg).map Prod.snd).toMeasure = Measure.map g μ := by
  rw [← PMF.toMeasure_map Prod.snd _ measurable_snd,
    measuredFinalJoint_toMeasure, Measure.map_map measurable_snd (hf.prodMk hg)] <;> rfl

/-- An observation of a finite-valued random variable is bounded and
integrable on the original probability space. -/
private theorem integrable_finite_output {A : Type*} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → A) (hf : Measurable f) (u : A → ℝ) :
    Integrable (u ∘ f) μ := by
  classical
  let M : ℝ := ∑ a : A, ‖u a‖
  apply (integrable_const M).mono'
    ((measurable_of_finite u).comp hf).aestronglyMeasurable
  exact ae_of_all _ fun ω => by
    change ‖u (f ω)‖ ≤ M
    exact Finset.single_le_sum (fun a _ => norm_nonneg (u a)) (Finset.mem_univ (f ω))

/-- Independence of the exterior and the complete second sample on the
original probability space is precisely the finite resampling factorization.
No independence of the two complete samples is required. -/
theorem measuredFinalJoint_exteriorFactorization
    [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g)
    (e : X → E) (hind : IndepFun (e ∘ f) g μ) :
    ExteriorFactorization (measuredFinalJoint μ f g hf hg) e := by
  intro u w
  rw [expect_eq_integral, expect_eq_integral, expect_eq_integral,
    measuredFinalJoint_toMeasure, measuredFinalJoint_fst_toMeasure,
    measuredFinalJoint_snd_toMeasure]
  rw [integral_map (hf.prodMk hg).aemeasurable
      (measurable_of_finite (fun xy : X × Y => u (e xy.1) * w xy.2)).aestronglyMeasurable,
    integral_map hf.aemeasurable
      (measurable_of_finite (fun x : X => u (e x))).aestronglyMeasurable,
    integral_map hg.aemeasurable (measurable_of_finite w).aestronglyMeasurable]
  have he : Measurable (e ∘ f) := (measurable_of_finite e).comp hf
  have hprod := (indepFun_iff_integral_comp_mul (hfm := he) (hgm := hg)).mp hind
    (φ := u) (ψ := w) (measurable_of_finite u) (measurable_of_finite w)
    (integrable_finite_output (e ∘ f) he u) (integrable_finite_output g hg w)
  simpa only [Function.comp_def] using hprod

/-- Forgetting the history does not change the probability of disagreement
at any point of the entire finite observation set. -/
theorem measuredFinalJoint_disagreement_eq
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → X) (g : Ω → Y) (hf : Measurable f) (hg : Measurable g)
    (pad : X → Lattice → ZMod 3) (cmp : Y → X) (I : Finset Lattice) :
    Coupling.probability
      ((measuredFinalJoint μ f g hf hg).map fun xy => (xy.1, cmp xy.2))
      ((Prod.map pad pad) ⁻¹' interiorDisagreement I) =
      μ.real {ω | (pad (f ω),pad (cmp (g ω))) ∈ interiorDisagreement I} := by
  let T : Set (X × Y) :=
    (fun xy : X × Y => (xy.1, cmp xy.2)) ⁻¹'
      ((Prod.map pad pad) ⁻¹' interiorDisagreement I)
  have hT : MeasurableSet T := (measurable_of_finite
      (fun xy : X × Y => (pad xy.1, pad (cmp xy.2))))
    (isClopen_interiorDisagreement I).1.measurableSet
  rw [probability_map_preimage, probability_eq_toMeasure_real _ hT,
    measuredFinalJoint_toMeasure]
  simp only [Measure.real, Measure.map_apply (hf.prodMk hg) hT] <;> rfl

/-- Use the actual finite colouring spaces, source law, and larger-domain
convergence. The complete observation failure estimate may be proved on
any original exploration space. All marginal, independence, and failure
transfers needed by the existing second-resampling theorem are internal. -/
theorem nonempty_properInteriorExteriorCoupling_of_measuredActualHistories
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (D : ℕ → Finset Lattice) (B : Finset Lattice)
    [∀ n, MeasurableSpace (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, MeasurableSingletonClass (Coloring (squareLatticeModel (D n) 0 1))]
    [∀ n, Nonempty (Coloring (squareLatticeModel (D n) 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel B 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel B 0 1))]
    (hDB : ∀ n, StrictColoringDomainInclusion B (D n))
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)]
    (f : ∀ n, Ω n → Coloring (squareLatticeModel (D n) 0 1))
    (g : ∀ n, Ω n → Coloring (squareLatticeModel B 0 1))
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfLaw : ∀ n, Measure.map (f n) (ν n) = (squareLatticeUniformLaw (D n)
      (by decide : (0 : ZMod 3) ≠ 1)).toMeasure)
    (μ : ProbabilityMeasure ProperColoring) (C : Set Lattice)
    (I : Finset Lattice) (ε : ℝ)
    (hμ : Tendsto (fun n => extendedColoringProbability (D n)) atTop (𝓝 μ))
    (hD : ∀ z : Lattice, ∀ᶠ n in atTop, z ∈ D n)
    (hind : ∀ n, IndepFun (fun ω (z : ↥((D n : Set Lattice) \ C)) =>
      extendColor (D n) (f n ω) z.1) (g n) (ν n))
    (hbound : ∀ᶠ n in atTop, (ν n).real {ω |
      (extendColor (D n) (f n ω),extendColor B (g n ω)) ∈ interiorDisagreement I} ≤ ε) :
    Nonempty (ProperInteriorExteriorCoupling μ (Set.univ \ C) I (2*ε)) := by
  let p := fun n => measuredFinalJoint (ν n) (f n) (g n) (hf n) (hg n)
  let pad := fun n => extendColor (D n)
  let cmp := fun n => embedNestedColoring (hDB n)
  have hpad : ∀ n, Measurable (pad n) := fun _ => measurable_of_finite _
  apply nonempty_properInteriorExteriorCoupling_of_secondResampling
    p pad hpad cmp μ (fun n => (D n : Set Lattice)) C I ε
  · have hp : ∀ n, (p n).map Prod.fst = squareLatticeUniformLaw (D n)
        (by decide : (0 : ZMod 3) ≠ 1) := by
      intro n
      apply PMF.toMeasure_inj.mp
      rw [p, measuredFinalJoint_fst_toMeasure, hfLaw n]
    have hraw : ∀ n,
        (pmfProbabilityMeasure ((p n).map Prod.fst)).map (hpad n).aemeasurable =
        (extendedColoringProbability (D n)).map measurable_subtype_coe.aemeasurable := by
      intro n
      rw [hp n]
      exact raw_uniformColoringProbability_eq (D n)
    simp_rw [hraw]
    exact (ProbabilityMeasure.continuous_map
      (continuous_subtype_val : Continuous (Subtype.val : ProperColoring →
        Lattice → ZMod 3))).tendsto μ |>.comp hμ
  · exact hD
  · intro n
    classical
    letI : Fintype ↥((D n : Set Lattice) \ C) :=
      ((D n).finite_toSet.subset Set.diff_subset).fintype
    exact measuredFinalJoint_exteriorFactorization (ν n) (f n) (g n)
      (hf n) (hg n) (fun x (z : ↥((D n : Set Lattice) \ C)) => pad n x z.1) (hind n)
  · filter_upwards [hbound] with n hn
    rw [show p n = measuredFinalJoint (ν n) (f n) (g n) (hf n) (hg n) from rfl]
    rw [measuredFinalJoint_disagreement_eq]
    simpa only [pad, cmp, extendColor_embedNestedColoring] using hn

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
