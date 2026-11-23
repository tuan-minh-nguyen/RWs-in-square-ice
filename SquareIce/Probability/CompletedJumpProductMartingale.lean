import SquareIce.Probability.TiledCorrectorIndependentExpDynkin
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Completed-jump product martingale

This file upgrades the raw quenched Dynkin innovations from zero unconditional
mean to a martingale for the product filtration recording both completed clock
and outgoing-choice prefixes.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

namespace SquareIce.FullPlaneWalk

noncomputable section

open InfiniteVolume
open InfiniteVolume.StationaryModel

/-- The measurable four-factor interchange `((a,b),(r,c)) ↦ ((a,r),(b,c))`. -/
def prodProdProdCommMeasurable (A B R C : Type*)
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace R] [MeasurableSpace C] :
    (A × B) × (R × C) ≃ᵐ (A × R) × (B × C) where
  toEquiv := Equiv.prodProdProdComm A B R C
  measurable_toFun := by
    change Measurable (fun p : (A × B) × (R × C) => ((p.1.1, p.2.1), p.1.2, p.2.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p : (A × R) × (B × C) => ((p.1.1, p.2.1), p.1.2, p.2.2))
    fun_prop

/-- Tonelli rearrangement for a pair of independent transition experiments.
The first output is drawn from a constant kernel and the second may depend on
the second input coordinate. -/
lemma compProd_prod_kernel_eq_map_rearrange
    {A B R C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace R] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure R) (κ : Kernel B C)
    [SFinite μ] [SFinite ν] [SFinite ρ] [IsSFiniteKernel κ] :
    (μ.prod ν) ⊗ₘ ((Kernel.const (A × B) ρ) ×ₖ (κ.prodMkLeft A)) =
      ((μ ⊗ₘ Kernel.const A ρ).prod (ν ⊗ₘ κ)).map
        (prodProdProdCommMeasurable A B R C).symm := by
  rw [Measure.ext_iff_lintegral]
  intro f hf
  let g : (A × R) × (B × C) → ℝ≥0∞ :=
    f ∘ (prodProdProdCommMeasurable A B R C).symm
  have hg : Measurable g := hf.comp (prodProdProdCommMeasurable A B R C).symm.measurable
  calc
    (∫⁻ z, f z ∂((μ.prod ν) ⊗ₘ
        ((Kernel.const (A × B) ρ) ×ₖ (κ.prodMkLeft A)))) =
        ∫⁻ x : A × B, ∫⁻ r : R, ∫⁻ c : C,
          f (x, (r, c)) ∂(κ x.2) ∂ρ ∂(μ.prod ν) := by
      rw [Measure.lintegral_compProd hf]
      simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
      apply lintegral_congr
      intro x
      exact lintegral_prod _ (by fun_prop)
    _ = ∫⁻ a : A, ∫⁻ b : B, ∫⁻ r : R, ∫⁻ c : C,
          f ((a, b), (r, c)) ∂(κ b) ∂ρ ∂ν ∂μ := by
      have hinner : Measurable (fun q : (A × B) × R =>
          ∫⁻ c : C, f (q.1, (q.2, c)) ∂(κ q.1.2)) := by
        let κ' : Kernel ((A × B) × R) C :=
          κ.comap (fun q => q.1.2) (by fun_prop)
        change Measurable (fun q => ∫⁻ c : C, f (q.1, (q.2, c)) ∂κ' q)
        exact Measurable.lintegral_kernel_prod_right (hf.comp (by fun_prop))
      exact lintegral_prod _ (Measurable.lintegral_prod_right hinner).aemeasurable
    _ = ∫⁻ a : A, ∫⁻ r : R, ∫⁻ b : B, ∫⁻ c : C,
          f ((a, b), (r, c)) ∂(κ b) ∂ν ∂ρ ∂μ := by
      apply lintegral_congr
      intro a
      have hbr : Measurable (Function.uncurry fun b : B => fun r : R =>
          ∫⁻ c : C, f ((a, b), (r, c)) ∂(κ b)) := by
        let κ' : Kernel (B × R) C := κ.comap (fun q => q.1) (by fun_prop)
        change Measurable (fun q : B × R => ∫⁻ c : C, f ((a, q.1), (q.2, c)) ∂κ' q)
        exact Measurable.lintegral_kernel_prod_right (hf.comp (by fun_prop))
      exact lintegral_lintegral_swap hbr.aemeasurable
    _ = ∫⁻ a : A, ∫⁻ r : R, ∫⁻ y : B × C,
          g ((a, r), y) ∂(ν ⊗ₘ κ) ∂ρ ∂μ := by
      symm
      apply lintegral_congr
      intro a
      apply lintegral_congr
      intro r
      exact Measure.lintegral_compProd (by fun_prop)
    _ = ∫⁻ x : A × R, ∫⁻ y : B × C,
          g (x, y) ∂(ν ⊗ₘ κ) ∂(μ ⊗ₘ Kernel.const A ρ) := by
      symm
      simpa only [Kernel.const_apply] using
        (Measure.lintegral_compProd (μ := μ) (κ := Kernel.const A ρ)
          (hg.lintegral_prod_right'))
    _ = ∫⁻ z, g z ∂((μ ⊗ₘ Kernel.const A ρ).prod (ν ⊗ₘ κ)) :=
      (lintegral_prod _ hg.aemeasurable).symm
    _ = ∫⁻ z, f z ∂(((μ ⊗ₘ Kernel.const A ρ).prod (ν ⊗ₘ κ)).map
        (prodProdProdCommMeasurable A B R C).symm) := by
      exact (lintegral_map hf (prodProdProdCommMeasurable A B R C).symm.measurable).symm


/-- Both completed-jump prefixes on the product clock/skeleton space. -/
def completedJumpPrefix (a : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) :
    ((i : Iic a) → ℝ) × ((i : Iic a) → Choice) :=
  (frestrictLe a z.1, frestrictLe a z.2)

/-- The next holding time and outgoing choice. -/
def completedJumpNext (a : ℕ) (z : (ℕ → ℝ) × (ℕ → Choice)) : ℝ × Choice :=
  (z.1 (a + 1), z.2 (a + 1))

/-- The joint one-step kernel: an independent rate-two holding time together
with the actual history-dependent outgoing-choice kernel. -/
noncomputable def completedJumpNextKernel (ω : Environment) (start : Lattice) (a : ℕ) :
    Kernel (((i : Iic a) → ℝ) × ((i : Iic a) → Choice)) (ℝ × Choice) :=
  (Kernel.const _ (expMeasure (2 : ℝ))) ×ₖ
    (nextChoiceKernel ω start a).prodMkLeft ((i : Iic a) → ℝ)

instance completedJumpNextKernel_isMarkov (ω : Environment) (start : Lattice) (a : ℕ) :
    IsMarkovKernel (completedJumpNextKernel ω start a) := by
  unfold completedJumpNextKernel
  infer_instance

/-- The finite gap prefix and the immediately following gap have the promised
independent exponential joint law under the literal rate-two product measure. -/
lemma map_gapPrefix_next_dynkin (a : ℕ) :
    dynkinRateTwoGapLaw.map (fun T => (frestrictLe a T, T (a + 1))) =
      (dynkinRateTwoGapLaw.map (frestrictLe a)) ⊗ₘ
        Kernel.const ((i : Iic a) → ℝ) (expMeasure (2 : ℝ)) := by
  have hi := iIndepFun_dynkinRateTwoGapLaw_apply.indepFun_finset
    (Iic a) {a + 1} (by simp) (fun i => measurable_pi_apply i)
  have hright : Measurable (fun v : (({a + 1} : Finset ℕ) → ℝ) =>
      v ⟨a + 1, Finset.mem_singleton_self (a + 1)⟩) := by fun_prop
  have hc := hi.comp measurable_id hright
  have hi' : IndepFun (frestrictLe a) (fun T : ℕ → ℝ => T (a + 1))
      dynkinRateTwoGapLaw := by
    change IndepFun (fun T (i : Iic a) => T i) (fun T : ℕ → ℝ => T (a + 1))
      dynkinRateTwoGapLaw
    exact hc
  rw [hi'.map_prod_eq_prod_map_map (measurable_frestrictLe a).aemeasurable
    (measurable_pi_apply (a + 1)).aemeasurable]
  rw [(hasLaw_dynkinRateTwoGapLaw_apply (a + 1)).map_eq]
  exact Measure.compProd_const.symm

/-- Conditional on both finite prefixes, the next gap and next square-ice
choice have the explicit product kernel. The choices remain history-dependent;
only the independent exponential coordinate is split off. -/
theorem condDistrib_completedJumpNext (ω : Environment) (start : Lattice) (a : ℕ) :
    condDistrib (completedJumpNext a) (completedJumpPrefix a)
        (dynkinQuenchedClockSkeletonLaw ω start) =ᵐ[
          (dynkinQuenchedClockSkeletonLaw ω start).map (completedJumpPrefix a)]
      completedJumpNextKernel ω start a := by
  have hnext : Measurable (completedJumpNext a) := by
    unfold completedJumpNext
    fun_prop
  apply condDistrib_ae_eq_of_measure_eq_compProd (completedJumpPrefix a) hnext.aemeasurable
  have hprefix : (dynkinQuenchedClockSkeletonLaw ω start).map (completedJumpPrefix a) =
      (dynkinRateTwoGapLaw.map (frestrictLe a)).prod
        ((skeletonLaw ω start).map (frestrictLe a)) := by
    unfold dynkinQuenchedClockSkeletonLaw completedJumpPrefix
    exact (Measure.map_prod_map dynkinRateTwoGapLaw (skeletonLaw ω start)
      (measurable_frestrictLe a) (measurable_frestrictLe a)).symm
  rw [hprefix]
  unfold completedJumpNextKernel
  rw [compProd_prod_kernel_eq_map_rearrange]
  rw [← map_gapPrefix_next_dynkin]
  have hskel : (skeletonLaw ω start).map (frestrictLe a) ⊗ₘ nextChoiceKernel ω start a =
      (skeletonLaw ω start).map (fun C => (frestrictLe a C, C (a + 1))) := by
    unfold skeletonLaw
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hskel]
  rw [Measure.map_prod_map dynkinRateTwoGapLaw (skeletonLaw ω start)
    (by fun_prop) (by fun_prop)]
  rw [Measure.map_map (prodProdProdCommMeasurable _ _ _ _).symm.measurable
    (by fun_prop : Measurable (Prod.map
      (fun T : ℕ → ℝ => (frestrictLe a T, T (a + 1)))
      (fun C : ℕ → Choice => (frestrictLe a C, C (a + 1)))))]
  unfold completedJumpNext completedJumpPrefix dynkinQuenchedClockSkeletonLaw
  congr 1


/-- The centered rate-two holding value as a complex number. -/
def rateTwoCenteredValue (r : ℝ) : ℂ := (((1 / 2 : ℝ) - r : ℝ) : ℂ)

lemma integrable_rateTwoCenteredValue :
    Integrable rateTwoCenteredValue (expMeasure (2 : ℝ)) := by
  exact ((integrable_const (1 / 2 : ℝ)).sub
    SquareIce.Probability.integrable_id_expMeasure_two).ofReal

lemma integral_rateTwoCenteredValue :
    ∫ r, rateTwoCenteredValue r ∂expMeasure (2 : ℝ) = 0 := by
  unfold rateTwoCenteredValue
  have hid : Integrable (fun r : ℝ => r) (expMeasure (2 : ℝ)) := by
    change Integrable id (expMeasure (2 : ℝ))
    exact SquareIce.Probability.integrable_id_expMeasure_two
  have hmean : ∫ r : ℝ, r ∂expMeasure (2 : ℝ) = (1 / 2 : ℝ) := by
    change (∫ r : ℝ, id r ∂expMeasure (2 : ℝ)) = (1 / 2 : ℝ)
    exact SquareIce.Probability.integral_id_expMeasure_two
  rw [show (∫ r, (((1 / 2 : ℝ) - r : ℝ) : ℂ) ∂expMeasure (2 : ℝ)) =
      ((∫ r, (1 / 2 : ℝ) - r ∂expMeasure (2 : ℝ) : ℝ) : ℂ) from integral_ofReal,
    integral_sub (integrable_const _) hid, integral_const, probReal_univ, one_smul, hmean]
  norm_num

/-- The completed-jump innovation written using only the two finite prefixes
and the next holding/choice pair. -/
def completedJumpNextInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (q : (((i : Iic a) → ℝ) × ((i : Iic a) → Choice)) × (ℝ × Choice)) : ℂ :=
  nextCorrectedIncrement i F ω start q.1.2 q.2.2 +
    rateTwoCenteredValue q.2.1 *
      continuousCorrectedDrift i F ω start (prefixChoices q.1.2) (a + 1)

lemma stronglyMeasurable_completedJumpNextInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ} :
    StronglyMeasurable (completedJumpNextInnovation i F ω start (a := a)) := by
  apply StronglyMeasurable.add
  · exact ((measurable_of_countable (fun q : ((i : Iic a) → Choice) × Choice =>
      nextCorrectedIncrement i F ω start q.1 q.2)).comp
        (by fun_prop : Measurable (fun q :
          (((i : Iic a) → ℝ) × ((i : Iic a) → Choice)) × (ℝ × Choice) =>
            (q.1.2, q.2.2)))).stronglyMeasurable
  · apply StronglyMeasurable.mul
    · exact (Complex.measurable_ofReal.comp
        (measurable_const.sub measurable_snd.fst)).stronglyMeasurable
    · exact ((measurable_of_countable (fun h : (i : Iic a) → Choice =>
        continuousCorrectedDrift i F ω start (prefixChoices h) (a + 1))).comp
          (by fun_prop : Measurable (fun q :
            (((i : Iic a) → ℝ) × ((i : Iic a) → Choice)) × (ℝ × Choice) => q.1.2))
        ).stronglyMeasurable

lemma completedJumpNextInnovation_apply (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (z : (ℕ → ℝ) × (ℕ → Choice)) :
    completedJumpNextInnovation i F ω start
      (completedJumpPrefix a z, completedJumpNext a z) =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) := by
  have hw : walkState start (prefixChoices (frestrictLe a z.2)) (a + 1) =
      walkState start z.2 (a + 1) := by
    apply walkState_congr_of_choice_prefix
    intro j hj
    simp [prefixChoices, frestrictLe_apply, Nat.lt_succ_iff.mp hj]
  unfold completedJumpNextInnovation completedJumpPrefix completedJumpNext
    rawContinuousDynkinInnovation rateTwoCenteredHolding rateTwoCenteredValue
  rw [nextCorrectedIncrement_eq_correctedSkeletonInnovation]
  simp only [continuousCorrectedDrift, environmentSeen, hw]

lemma integral_completedJumpNextInnovation (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) {a : ℕ}
    (p : ((i : Iic a) → ℝ) × ((i : Iic a) → Choice)) :
    ∫ y, completedJumpNextInnovation i F ω start (p, y)
      ∂completedJumpNextKernel ω start a p = 0 := by
  let d : ℂ := continuousCorrectedDrift i F ω start (prefixChoices p.2) (a + 1)
  let J : Choice → ℂ := nextCorrectedIncrement i F ω start p.2
  have hJ : Integrable (fun z : ℝ × Choice => J z.2)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (Integrable.of_finite : Integrable J (nextChoiceKernel ω start a p.2)).comp_snd
      (expMeasure (2 : ℝ))
  have hHd : Integrable (fun z : ℝ × Choice => rateTwoCenteredValue z.1 * d)
      ((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) :=
    (integrable_rateTwoCenteredValue.mul_const d).comp_fst
      (nextChoiceKernel ω start a p.2)
  simp only [completedJumpNextInnovation, completedJumpNextKernel,
    Kernel.prod_apply, Kernel.const_apply, Kernel.prodMkLeft_apply]
  change ∫ y, (J y.2 + rateTwoCenteredValue y.1 * d)
    ∂((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2)) = 0
  rw [integral_add hJ hHd]
  have hfirst : (∫ z : ℝ × Choice, J z.2
      ∂((expMeasure (2 : ℝ)).prod (nextChoiceKernel ω start a p.2))) = 0 := by
    rw [integral_fun_snd, probReal_univ, one_smul]
    exact integral_nextCorrectedIncrement i F ω start p.2
  rw [hfirst, zero_add]
  have hprod := integral_prod_mul
    (μ := expMeasure (2 : ℝ)) (ν := nextChoiceKernel ω start a p.2)
    rateTwoCenteredValue (fun _ => d)
  rw [hprod, integral_rateTwoCenteredValue, zero_mul]


lemma completedJumpPast_eq_comap_prefix (a : ℕ) :
    (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice)) =
      MeasurableSpace.comap (completedJumpPrefix a)
        (inferInstance : MeasurableSpace (((i : Iic a) → ℝ) × ((i : Iic a) → Choice))) := by
  rw [Filtration.piLE_eq_comap_frestrictLe, Filtration.piLE_eq_comap_frestrictLe,
    ← MeasurableSpace.comap_prodMap]
  rfl

/-- The next raw quenched Dynkin innovation has zero conditional expectation
given both completed-jump histories. This is a genuine conditional statement,
not the integral of it. -/
theorem condExp_rawContinuousDynkinInnovation_succ (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (a : ℕ) :
    (dynkinQuenchedClockSkeletonLaw ω start)[
      fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) |
        (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice))] =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start] 0 := by
  let P := dynkinQuenchedClockSkeletonLaw ω start
  let X := completedJumpPrefix a
  let Y := completedJumpNext a
  let H := completedJumpNextInnovation i F ω start (a := a)
  have hXY (z : (ℕ → ℝ) × (ℕ → Choice)) : H (X z, Y z) =
      rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1) :=
    completedJumpNextInnovation_apply i F ω start z
  have hfun : (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) =
      (fun z => H (X z, Y z)) := funext (fun z => (hXY z).symm)
  have hfi : Integrable (fun z => H (X z, Y z)) P := by
    rw [← hfun]
    exact integrable_rawContinuousDynkinInnovation i F ω start (a + 1)
  have hX : Measurable X := by
    unfold X completedJumpPrefix
    fun_prop
  have hY : Measurable Y := by
    unfold Y completedJumpNext
    fun_prop
  have hcond := condExp_prod_ae_eq_integral_condDistrib
    (μ := P) (X := X) (Y := Y) (f := H)
    hX hY.aemeasurable (stronglyMeasurable_completedJumpNextInnovation i F ω start) hfi
  have hdist : condDistrib Y X P =ᵐ[P.map X] completedJumpNextKernel ω start a :=
    condDistrib_completedJumpNext ω start a
  have hdist' : ∀ᵐ z ∂P, condDistrib Y X P (X z) = completedJumpNextKernel ω start a (X z) :=
    ae_of_ae_map hX.aemeasurable hdist
  rw [hfun, completedJumpPast_eq_comap_prefix]
  change P[fun z => H (X z, Y z) | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0
  filter_upwards [hcond, hdist'] with z hz hk
  rw [hz, hk]
  exact integral_completedJumpNextInnovation i F ω start (X z)


lemma completedJumpMeasurableSpace_prod_mono
    {A B : Type*} {m₁ m₂ : MeasurableSpace A} {n₁ n₂ : MeasurableSpace B}
    (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) : m₁.prod n₁ ≤ m₂.prod n₂ := by
  exact sup_le_sup (MeasurableSpace.comap_mono hm) (MeasurableSpace.comap_mono hn)

/-- The filtration recording no coordinate initially, then all clock and
outgoing-choice coordinates through the most recently completed jump. -/
def completedJumpFiltration :
    @Filtration ((ℕ → ℝ) × (ℕ → Choice)) ℕ _
      (inferInstance : MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice))) where
  seq
    | 0 => ⊥
    | a + 1 => (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))
  mono' := by
    apply monotone_nat_of_le_succ
    intro n
    cases n with
    | zero => exact bot_le
    | succ a =>
      change (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice)) ≤
        (Filtration.piLE (a + 1) (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE (a + 1) (X := fun _ : ℕ => Choice))
      exact completedJumpMeasurableSpace_prod_mono
        (Filtration.piLE.mono (Nat.le_succ a)) (Filtration.piLE.mono (Nat.le_succ a))
  le' := by
    intro n
    cases n with
    | zero => exact bot_le
    | succ a =>
      change (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
          (Filtration.piLE a (X := fun _ : ℕ => Choice)) ≤
        (inferInstance : MeasurableSpace ((ℕ → ℝ) × (ℕ → Choice)))
      exact completedJumpMeasurableSpace_prod_mono (Filtration.piLE.le a) (Filtration.piLE.le a)

/-- The cumulative raw continuous Dynkin innovations after `n` completed
jumps. This is not the value at deterministic real time. -/
def completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ)
    (z : (ℕ → ℝ) × (ℕ → Choice)) : ℂ :=
  ∑ k ∈ Finset.range n, rawContinuousDynkinInnovation z.1 i F ω start z.2 k

lemma stronglyMeasurable_rawContinuousDynkinInnovation_product
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (k : ℕ) :
    StronglyMeasurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        rawContinuousDynkinInnovation z.1 i F ω start z.2 k) := by
  have hInnov : StronglyMeasurable[Filtration.piLE k]
      (fun C => correctedSkeletonInnovation i F ω start C k) := by
    rw [show (fun C => correctedSkeletonInnovation i F ω start C k) =
      (fun C => correctedSkeletonMartingale i F ω start C (k + 1) -
        correctedSkeletonMartingale i F ω start C k) by
      funext C
      rw [correctedSkeletonMartingale_succ_eq_add_innovation]
      abel]
    exact (stronglyMeasurable_correctedSkeletonMartingale_succ i F ω start k).sub
      (stronglyMeasurable_correctedSkeletonMartingale_at i F ω start k)
  have hevalT : Measurable[Filtration.piLE k (X := fun _ : ℕ => ℝ)]
      (fun T : ℕ → ℝ => T k) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    have hm : Measurable (fun h : (i : ↥(Finset.Iic k)) → ℝ =>
        h ⟨k, by simp⟩) := measurable_pi_apply _
    exact hm.comp (Measurable.of_comap_le le_rfl)
  have hdrift : StronglyMeasurable[Filtration.piLE k]
      (fun C => continuousCorrectedDrift i F ω start C k) := by
    apply stronglyMeasurable_of_dependsOn_piLE
    intro C D hCD
    have hw : walkState start C k = walkState start D k := by
      apply walkState_congr_of_choice_prefix
      intro j hj
      exact hCD j (Nat.le_of_lt hj)
    simp only [continuousCorrectedDrift, environmentSeen, hw]
  have heval : Measurable[(Filtration.piLE k (X := fun _ : ℕ => ℝ)).prod
      (Filtration.piLE k (X := fun _ : ℕ => Choice))]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) => z.1 k) :=
    hevalT.comp (Measurable.of_comap_le le_sup_left)
  apply StronglyMeasurable.add
  · exact hInnov.comp_measurable (Measurable.of_comap_le le_sup_right)
  · apply StronglyMeasurable.mul
    · exact (Complex.measurable_ofReal.comp (measurable_const.sub heval)).stronglyMeasurable
    · exact hdrift.comp_measurable (Measurable.of_comap_le le_sup_right)

lemma stronglyMeasurable_rawContinuousDynkinInnovation_product_mono
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice)
    {a k : ℕ} (hk : k ≤ a) :
    StronglyMeasurable[(Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        rawContinuousDynkinInnovation z.1 i F ω start z.2 k) :=
  (stronglyMeasurable_rawContinuousDynkinInnovation_product i F ω start k).mono
    (completedJumpMeasurableSpace_prod_mono (Filtration.piLE.mono hk) (Filtration.piLE.mono hk))

lemma adapted_completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    StronglyAdapted completedJumpFiltration (completedJumpRawProcess i F ω start) := by
  intro n
  cases n with
  | zero =>
      change StronglyMeasurable[⊥] (completedJumpRawProcess i F ω start 0)
      have hz : completedJumpRawProcess i F ω start 0 = (fun _ => (0 : ℂ)) := by
        funext z
        rfl
      rw [hz]
      exact stronglyMeasurable_zero
  | succ a =>
      change StronglyMeasurable[(Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
        (Filtration.piLE a (X := fun _ : ℕ => Choice))]
        (completedJumpRawProcess i F ω start (a + 1))
      unfold completedJumpRawProcess
      rw [← Finset.sum_fn]
      exact stronglyMeasurable_sum (Finset.range (a + 1)) (fun k hk =>
        stronglyMeasurable_rawContinuousDynkinInnovation_product_mono i F ω start
          (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

lemma integrable_completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) (n : ℕ) :
    Integrable (completedJumpRawProcess i F ω start n)
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  unfold completedJumpRawProcess
  apply integrable_finsetSum
  intro k _hk
  exact integrable_rawContinuousDynkinInnovation i F ω start k

/-- **Quenched completed-jump martingale.** The filtration contains both the
clock gaps and the outgoing choices already completed. No optional sampling at
a deterministic real time, no independent-increments assumption, and no
annealed probability measure is used. -/
theorem martingale_completedJumpRawProcess (i : Axis) (F : BoundedObservable)
    (ω : Environment) (start : Lattice) :
    Martingale (completedJumpRawProcess i F ω start) completedJumpFiltration
      (dynkinQuenchedClockSkeletonLaw ω start) := by
  apply martingale_nat (adapted_completedJumpRawProcess i F ω start)
    (integrable_completedJumpRawProcess i F ω start)
  intro n
  cases n with
  | zero =>
      change completedJumpRawProcess i F ω start 0 =ᵐ[dynkinQuenchedClockSkeletonLaw ω start]
        (dynkinQuenchedClockSkeletonLaw ω start)[completedJumpRawProcess i F ω start 1 | ⊥]
      rw [condExp_bot]
      simp only [completedJumpRawProcess, Finset.range_one, Finset.sum_singleton,
        integral_rawContinuousDynkinInnovation]
      exact EventuallyEq.rfl
  | succ a =>
      change completedJumpRawProcess i F ω start (a + 1) =ᵐ[
        dynkinQuenchedClockSkeletonLaw ω start]
        (dynkinQuenchedClockSkeletonLaw ω start)[completedJumpRawProcess i F ω start (a + 2) |
          (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE a (X := fun _ : ℕ => Choice))]
      have hdecomp : completedJumpRawProcess i F ω start (a + 2) =
          completedJumpRawProcess i F ω start (a + 1) +
            (fun z => rawContinuousDynkinInnovation z.1 i F ω start z.2 (a + 1)) := by
        funext z
        simp [completedJumpRawProcess, Finset.sum_range_succ]
      rw [hdecomp]
      have hcondM : (dynkinQuenchedClockSkeletonLaw ω start)[
          completedJumpRawProcess i F ω start (a + 1) |
            (Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
              (Filtration.piLE a (X := fun _ : ℕ => Choice))] =
          completedJumpRawProcess i F ω start (a + 1) := by
        exact condExp_of_stronglyMeasurable (completedJumpFiltration.le (a + 1))
          (adapted_completedJumpRawProcess i F ω start (a + 1))
          (integrable_completedJumpRawProcess i F ω start (a + 1))
      filter_upwards [condExp_add (integrable_completedJumpRawProcess i F ω start (a + 1))
          (integrable_rawContinuousDynkinInnovation i F ω start (a + 1))
          ((Filtration.piLE a (X := fun _ : ℕ => ℝ)).prod
            (Filtration.piLE a (X := fun _ : ℕ => Choice))),
        condExp_rawContinuousDynkinInnovation_succ i F ω start a] with z hadd hzero
      rw [hadd, hcondM]
      simp only [Pi.add_apply, Pi.zero_apply] at hzero ⊢
      rw [hzero, add_zero]


/-- Under exactly the existing holding-realization premise, the raw completed
jump sum agrees almost everywhere with the project's actual continuous
corrected process at a completed-arrival endpoint. The index shift `n+1`
reflects the root convention `count_jumpTime = n + 1`. -/
theorem completedJumpRawProcess_succ_ae_eq_realized
    (clock : (ℕ → ℝ) → JumpClock)
    (hclock : ∀ᵐ T ∂dynkinRateTwoGapLaw, ∀ k, (clock T).holdingTime k = T k)
    (i : Axis) (F : BoundedObservable) (ω : Environment) (start : Lattice) (n : ℕ) :
    completedJumpRawProcess i F ω start (n + 1) =ᵐ[
      dynkinQuenchedClockSkeletonLaw ω start]
      (fun z : (ℕ → ℝ) × (ℕ → Choice) =>
        continuousCorrectedProcess (clock z.1) i F ω start z.2 ((clock z.1).jumpTime n)) := by
  have hz : ∀ᵐ z ∂dynkinQuenchedClockSkeletonLaw ω start,
      ∀ k, (clock z.1).holdingTime k = z.1 k :=
    Measure.quasiMeasurePreserving_fst.ae hclock
  filter_upwards [hz] with z hz
  rw [continuousCorrectedProcess_jumpTime_eq_sum]
  unfold completedJumpRawProcess
  apply Finset.sum_congr rfl
  intro k _hk
  exact (continuousDynkinInnovation_eq_raw_of_holdingTime
    (clock z.1) z.1 hz i F ω start z.2 k).symm

end

end SquareIce.FullPlaneWalk
