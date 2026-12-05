import SquareIce.Probability.RaySpinkaActualFiniteHistoryLaw

set_option warningAsError true

/-! # Finite retained-history second-resampling client

The exploration history is forgotten only after its two actual finite
source-colouring outputs have been retained.  This module identifies both
history marginals, both visible marginals after the second large-domain
resampling, the independence of the retained first exterior from the whole new
second field, and the complete finite-interior failure bound obtained from the
cited conditional source-process estimates.  It proves no full-plane limit or
infinite-volume coupling statement.
-/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.SecondLargeDomain.Client
open SquareIce.RaySpinka.ProtectedIteration
open SquareIce.RaySpinka.ProtectedIteration.ProcessInputs
open SquareIce.RaySpinka.WholeInteriorLimit
open SquareIce.TorusLimit.M7

noncomputable section

/-- The actual joint law of the two final finite source colourings, retaining
no assumption that the auxiliary exploration history is recoverable from them. -/
def actualFiniteHistoryJoint {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1)) :
    PMF (Coloring (squareLatticeModel D 0 1) ×
      Coloring (squareLatticeModel E 0 1)) :=
  law.map fun ω => (f ω, g ω)

/-- Forgetting history preserves the actual larger-domain marginal. -/
theorem actualFiniteHistoryJoint_map_fst {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hf : law.map f = squareLatticeUniformLaw D
      (by decide : (0 : ZMod 3) ≠ 1)) :
    (actualFiniteHistoryJoint D E law f g).map Prod.fst =
      squareLatticeUniformLaw D (by decide : (0 : ZMod 3) ≠ 1) := by
  simpa only [actualFiniteHistoryJoint, PMF.map_comp, Function.comp_def] using hf

/-- Forgetting history also preserves the actual smaller-domain marginal. -/
theorem actualFiniteHistoryJoint_map_snd {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hg : law.map g = squareLatticeUniformLaw E
      (by decide : (0 : ZMod 3) ≠ 1)) :
    (actualFiniteHistoryJoint D E law f g).map Prod.snd =
      squareLatticeUniformLaw E (by decide : (0 : ZMod 3) ≠ 1) := by
  simpa only [actualFiniteHistoryJoint, PMF.map_comp, Function.comp_def] using hg

/-- The second large-domain resample, padded by the actual alternating
extension of the larger finite source colouring. -/
noncomputable def actualFiniteSecondResampling {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1)) :
    ProbabilityMeasure ((Lattice → ZMod 3) × (Lattice → ZMod 3)) :=
  rawSecondResampling (actualFiniteHistoryJoint D E law f g) (extendColor D)
    (measurable_of_finite _)

/-- The common raw marginal supplied to both visible coordinates after the
second resampling. -/
theorem actualFiniteSecondResampling_raw_marginal {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hf : law.map f = squareLatticeUniformLaw D
      (by decide : (0 : ZMod 3) ≠ 1)) :
    (pmfProbabilityMeasure
      ((actualFiniteHistoryJoint D E law f g).map Prod.fst)).map
        (measurable_of_finite (extendColor D)).aemeasurable =
      (extendedColoringProbability D).map measurable_subtype_coe.aemeasurable := by
  rw [actualFiniteHistoryJoint_map_fst D E law f g hf]
  exact raw_uniformColoringProbability_eq D

/-- The retained first field has exactly the raw alternating extension of the
larger source law, without taking a limit. -/
theorem actualFiniteSecondResampling_map_fst {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hf : law.map f = squareLatticeUniformLaw D
      (by decide : (0 : ZMod 3) ≠ 1)) :
    (actualFiniteSecondResampling D E law f g).map measurable_fst.aemeasurable =
      (extendedColoringProbability D).map measurable_subtype_coe.aemeasurable := by
  rw [actualFiniteSecondResampling, rawSecondResampling_map_fst]
  exact actualFiniteSecondResampling_raw_marginal D E law f g hf

/-- The whole newly resampled second field has the same exact raw large-domain
marginal as the retained first field. -/
theorem actualFiniteSecondResampling_map_snd {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hf : law.map f = squareLatticeUniformLaw D
      (by decide : (0 : ZMod 3) ≠ 1)) :
    (actualFiniteSecondResampling D E law f g).map measurable_snd.aemeasurable =
      (extendedColoringProbability D).map measurable_subtype_coe.aemeasurable := by
  rw [actualFiniteSecondResampling, rawSecondResampling_map_snd]
  exact actualFiniteSecondResampling_raw_marginal D E law f g hf

/-- On the actual finite output law, the first exterior retained by the source
exploration is independent of the complete new second raw field. -/
theorem actualFiniteSecondResampling_indepFun {Ω : Type*} [Fintype Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (C : Set Lattice) (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    (hind : ∀ (u : (↥((D : Set Lattice) \ C) → ZMod 3) → ℝ)
        (w : Coloring (squareLatticeModel E 0 1) → ℝ),
      Coupling.expect law (fun ω =>
        u (fun z => extendColor D (f ω) z.1) * w (g ω)) =
      Coupling.expect law (fun ω => u (fun z => extendColor D (f ω) z.1)) *
      Coupling.expect law (fun ω => w (g ω))) :
    IndepFun
      (fun (xz : (Lattice → ZMod 3) × (Lattice → ZMod 3))
          (z : ↥((D : Set Lattice) \ C)) => xz.1 z.1)
      Prod.snd (actualFiniteSecondResampling D E law f g : Measure
        ((Lattice → ZMod 3) × (Lattice → ZMod 3))) := by
  let p := actualFiniteHistoryJoint D E law f g
  let e := fun (x : Coloring (squareLatticeModel D 0 1))
    (z : ↥((D : Set Lattice) \ C)) => extendColor D x z.1
  have hfactor : ExteriorFactorization p e :=
    finalJoint_exteriorFactorization law f g e hind
  let F := fun (xz : (Lattice → ZMod 3) × (Lattice → ZMod 3))
    (z : ↥((D : Set Lattice) \ C)) => xz.1 z.1
  have hF : Measurable F := measurable_pi_lambda _ fun z =>
    (measurable_pi_apply z.1).comp measurable_fst
  change IndepFun F Prod.snd (rawSecondResampling p (extendColor D)
    (measurable_of_finite _) : Measure ((Lattice → ZMod 3) × (Lattice → ZMod 3)))
  exact rawSecondResampling_indepFun p e hfactor (extendColor D)
    (measurable_of_finite _) F Prod.snd hF measurable_snd
    (fun _ _ => rfl) (fun _ _ => rfl)

/-- The complete finite-observation failure bound after resampling.  Its input
probability estimates are the cited conditional decrement and two-attempt
bounds on the original retained history, not a whole-box probability premise. -/
theorem actualFiniteSecondResampling_real_interiorDisagreement_le
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [StandardBorelSpace Ω]
    (D E : Finset Lattice) [Nonempty (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSpace (Coloring (squareLatticeModel D 0 1))]
    [MeasurableSingletonClass (Coloring (squareLatticeModel D 0 1))]
    (hDE : StrictColoringDomainInclusion E D) (law : PMF Ω)
    (f : Ω → Coloring (squareLatticeModel D 0 1))
    (g : Ω → Coloring (squareLatticeModel E 0 1))
    {v : Lattice} {ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {prime : ℕ → Ω → Option (Finset Lattice)} {success : ℕ → Ω → Prop}
    {I : Finset Lattice} {C₀ r q L rObs t : ℕ}
    {C c theta b epsilon ell K : ℝ}
    (hI : I ⊆ vertexBox v r)
    (hcommon : ∀ i ω F, success i ω → prime i ω = some F → ∀ z ∈ F,
      extendColor D (f ω) z = extendColor E (g ω) z)
    (hmono : ∀ i ω, sourceScale v (prime (i+1) ω) ≤ sourceScale v (prime i ω))
    (hinit : ∀ ω, ∃ F, prime 0 ω = some F ∧ vertexBox v (2 ^ (q+L)) ⊆ F)
    (hq : C₀ * r ≤ 2 ^ q) (hellLoss : ell ≤ (L : ℝ))
    (hΔ : ∀ i, StronglyMeasurable[ℱ (i+1)]
      (fun ω => (sourceLoss v prime i ω : ℝ)))
    (hC : 1 ≤ C) (hc : 0 < c) (hθ : 0 < theta) (hθc : theta < c/4)
    (hsource : ∀ i, ∀ᵐ ω ∂(law.toMeasure.trim (ℱ.le i)), ∀ u : ℕ,
      (condExpKernel (mΩ := inferInstance) law.toMeasure (ℱ i) ω).real
        {ω' | 2*u+1 ≤ sourceLoss v prime i ω'} ≤ C * Real.exp (-c*u))
    (hsuccessMeasurable : ∀ n j, j ≤ n → MeasurableSet[ℱ n] {ω | success j ω})
    (hgateMeasurable : ∀ n j, j ≤ n →
      MeasurableSet[ℱ n] {ω | DyadicScaleGate v C₀ r (prime j ω)})
    (hstop : ∀ j, ∀ᵐ ω ∂(law.toMeasure.restrict
        (protectedNonSuccessEvent v prime success C₀ r (2*j))),
      b ≤ (condExpKernel (mΩ := inferInstance) law.toMeasure (ℱ (2*j)) ω).real
        {ω' | protectedTau success (2*(j+1)) ω' ≤ 2*(j+1)})
    (hC₀ : 1 ≤ C₀) (hrObs : 0 < rObs) (hrt : rObs ≤ t)
    (hb0 : 0 < b) (hb1 : b < 1) (hepsilon : 0 < epsilon)
    (hepsM : epsilon * Real.log (1+(2*C*Real.exp c)*theta/(c/4-theta)) ≤ theta/2)
    (hell : 0 ≤ ell)
    (hscale : -Real.log ((rObs : ℝ)/t)/Real.log 2 ≤ ell+K) :
    (actualFiniteSecondResampling D E law f g : Measure
      ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real (interiorDisagreement I) ≤
      2 * (protectedPowerConstant theta b epsilon K *
        ((rObs : ℝ)/t) ^ protectedPowerAlpha theta b epsilon) := by
  let p := actualFiniteHistoryJoint D E law f g
  let pad := extendColor D
  let cmp := embedNestedColoring hDE
  change (rawSecondResampling p pad (measurable_of_finite _) : Measure
    ((Lattice → ZMod 3) × (Lattice → ZMod 3))).real (interiorDisagreement I) ≤ _
  apply rawSecondResampling_real_interiorDisagreement_le p pad
    (measurable_of_finite _) cmp I
  have hmeas : MeasurableSet {ω |
      (pad (f ω), pad (cmp (g ω))) ∈ interiorDisagreement I} :=
    (measurable_of_finite (fun ω => (pad (f ω), pad (cmp (g ω)))))
      (isClopen_interiorDisagreement I).1.measurableSet
  rw [show p = law.map (fun ω => (f ω, g ω)) from rfl]
  rw [finalJoint_disagreement_eq law f g pad cmp I hmeas]
  simpa only [pad, cmp, extendColor_embedNestedColoring] using
    (measureReal_finalDisagreement_le_power_of_cited_source
      (μ := law.toMeasure) (ℱ := ℱ) (v := v) (prime := prime) (success := success)
      (colors := fun ω => (extendColor D (f ω), extendColor E (g ω)))
      (I := I) (C₀ := C₀) (r := r) (q := q) (L := L) (rObs := rObs) (t := t)
      (C := C) (c := c) (theta := theta) (b := b) (epsilon := epsilon)
      (ell := ell) (K := K)
      hI hcommon hmono hinit hq hellLoss hΔ hC hc hθ hθc hsource
      hsuccessMeasurable hgateMeasurable hstop hC₀ hrObs hrt hb0 hb1 hepsilon
      hepsM hell hscale)

end

end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
