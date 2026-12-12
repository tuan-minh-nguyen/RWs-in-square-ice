import SquareIce.RaySpinka.Coupling.AdaptiveExteriorIndependence
import SquareIce.RaySpinka.Limit.Covariance
import SquareIce.RaySpinka.Finite.Reflection

/-!
# Conditional laws for an adaptively revealed exterior

The product formula for `adaptiveExteriorIndependentCoupling` also has an exact
fibre form. On the realized summary of a fixed colouring `c₀`, the first
colouring is uniform on the literal extension fibre of `c₀`, while the second
colouring retains its original law. The factor `E / N` is exact: `E` is the
extension cardinality and `N` the total number of colourings.

This is a finite conditional disintegration, not independence of two regions
of one colouring, spatial mixing, or an infinite-volume Gibbs property.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel

noncomputable section

local instance adaptiveExteriorConditionalPropDecidable1 (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {V W H K : Type*} [Fintype V] [Fintype W] [Fintype K]

omit [Fintype K] in
/-- Stopping compatibility identifies a realized adaptive-summary event with
its literal observed-pattern extension fibre. -/
theorem adaptiveExteriorSummary_eq_observedPattern_iff
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    (hτ : AdaptiveObservationRule ι τ) (c c₀ : Coloring M) :
    adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀ ↔
      observedPattern M (ι (τ c₀)) c = observedPattern M (ι (τ c₀)) c₀ := by
  constructor
  · intro h
    obtain ⟨hbranch, hp⟩ := Sigma.ext_iff.mp h
    change τ c = τ c₀ at hbranch
    change observedPattern M (ι (τ c)) c ≍
      observedPattern M (ι (τ c₀)) c₀ at hp
    generalize τ c = h at hbranch hp
    subst h
    exact eq_of_heq hp
  · intro hp
    have hrestrict : restrict (ι (τ c₀)) c₀.1 = restrict (ι (τ c₀)) c.1 :=
      congrArg Subtype.val hp.symm
    have hbranch : τ c = τ c₀ := (hτ c₀ c hrestrict).symm
    apply Sigma.ext hbranch
    change observedPattern M (ι (τ c)) c ≍
      observedPattern M (ι (τ c₀)) c₀
    generalize τ c = h at hbranch ⊢
    subst h
    exact heq_of_eq hp

/-- Expectation under a fibre-resampling law is the uniform average over its
literal extension subtype. -/
private lemma expect_fiberResamplingLaw
    (M : FiniteColoringModel V) (ι : K → V) (f : FeasiblePattern M ι)
    (F : Coloring M → ℝ) :
    Coupling.expect (fiberResamplingLaw M ι f) F =
      𝔼 e : Extension M ι f.1, F e.1 := by
  let _ : Nonempty (Extension M ι f.1) := f.2
  calc
    Coupling.expect (fiberResamplingLaw M ι f) F =
        Coupling.expect (PMF.uniformOfFintype (Extension M ι f.1))
          (fun e => F e.1) :=
      (Coupling.expect_comp_of_map
        (PMF.uniformOfFintype (Extension M ι f.1))
        (fiberResamplingLaw M ι f)
        (fun e : Extension M ι f.1 => (e.1 : Coloring M)) (by rfl) F).symm
    _ = 𝔼 e : Extension M ι f.1, F e.1 := expect_uniformOfFintype _

/-- Uniform expectation on one observed-pattern fibre, with its exact
`E / N` mass retained. -/
private lemma uniform_expect_observedPattern
    (M : FiniteColoringModel V) (ι : K → V) [Nonempty (Coloring M)]
    (c₀ : Coloring M) (F : Coloring M → ℝ) :
    Coupling.expect (PMF.uniformOfFintype (Coloring M))
        (fun c => if observedPattern M ι c = observedPattern M ι c₀ then F c else 0) =
      ((Fintype.card (Extension M ι (restrict ι c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) *
        Coupling.expect (fiberResamplingLaw M ι (observedPattern M ι c₀)) F := by
  classical
  let f := observedPattern M ι c₀
  let _ : Nonempty (Extension M ι f.1) := f.2
  let e : Extension M ι f.1 ≃ {c : Coloring M // observedPattern M ι c = f} :=
    Equiv.subtypeEquivRight fun c =>
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  let S : Finset (Coloring M) := Finset.univ.filter fun c => observedPattern M ι c = f
  have hmem (c : Coloring M) : c ∈ S ↔ observedPattern M ι c = f := by
    simp [S]
  have hsum : (∑ c : Coloring M,
      if observedPattern M ι c = f then F c else 0) =
      ∑ a : Extension M ι f.1, F a.1 := by
    calc
      (∑ c : Coloring M, if observedPattern M ι c = f then F c else 0) =
          ∑ c ∈ S, F c := by simp [S, Finset.sum_filter]
      _ = ∑ c : {c : Coloring M // observedPattern M ι c = f}, F c.1 :=
        Finset.sum_subtype S hmem F
      _ = ∑ a : Extension M ι f.1, F a.1 :=
        (Fintype.sum_equiv e (fun a => F a.1) (fun c => F c.1) (fun _ => rfl)).symm
  have hE : (Fintype.card (Extension M ι f.1) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Extension M ι f.1) ≠ 0)
  have hN : (Fintype.card (Coloring M) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Coloring M) ≠ 0)
  rw [expect_uniformOfFintype, Fintype.expect_eq_sum_div_card]
  change (∑ c : Coloring M, if observedPattern M ι c = f then F c else 0) /
      (Fintype.card (Coloring M) : ℝ) = _
  rw [hsum, expect_fiberResamplingLaw, Fintype.expect_eq_sum_div_card]
  change (∑ a : Extension M ι f.1, F a.1) / (Fintype.card (Coloring M) : ℝ) =
    ((Fintype.card (Extension M ι f.1) : ℝ) / (Fintype.card (Coloring M) : ℝ)) *
      ((∑ a : Extension M ι f.1, F a.1) / (Fintype.card (Extension M ι f.1) : ℝ))
  field_simp

/-- Uniform expectation on a realized adaptive summary has the exact fibre
normalization. -/
theorem uniform_expect_adaptiveExteriorSummary
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ)
    (c₀ : Coloring M) (F : Coloring M → ℝ) :
    Coupling.expect (PMF.uniformOfFintype (Coloring M))
        (fun c => if adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀
          then F c else 0) =
      ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) *
        Coupling.expect
          (fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀)) F := by
  classical
  simp_rw [adaptiveExteriorSummary_eq_observedPattern_iff ι τ hτ]
  exact uniform_expect_observedPattern M (ι (τ c₀)) c₀ F

/-- The real probability of a realized summary is its extension cardinality
divided by the total configuration cardinality. -/
theorem adaptiveExteriorSummary_probability
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (hτ : AdaptiveObservationRule ι τ)
    (c₀ : Coloring M) :
    Coupling.probability (PMF.uniformOfFintype (Coloring M))
        {c | adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀} =
      (Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ) := by
  classical
  rw [Coupling.probability_eq_toOuterMeasure_toReal]
  have hset : {c : Coloring M |
      adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀} =
      (fun c : Coloring M => restrict (ι (τ c₀)) c.1) ⁻¹'
        {restrict (ι (τ c₀)) c₀.1} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [adaptiveExteriorSummary_eq_observedPattern_iff ι τ hτ]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [hset, uniform_fiber_outerMeasure]
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]

/-- Every realized adaptive summary has strictly positive mass. -/
theorem adaptiveExteriorSummary_mass_pos
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    [Nonempty (Coloring M)] (c₀ : Coloring M) :
    0 < (Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
      (Fintype.card (Coloring M) : ℝ) := by
  have hE : 0 < Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) := by
    exact Fintype.card_pos_iff.mpr ⟨⟨c₀, rfl⟩⟩
  have hN : 0 < Fintype.card (Coloring M) := Fintype.card_pos
  exact div_pos (by exact_mod_cast hE) (by exact_mod_cast hN)

/-- **Conditional exterior disintegration.** Restricting the explored pair to
any realized adaptive summary makes the first observable uniform on that
summary's literal extension fibre and leaves the second observable under `ν`. -/
theorem adaptiveExteriorIndependentCoupling_conditional_expect
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (c₀ : Coloring M) (F : Coloring M → ℝ) (G : Coloring N → ℝ) :
    Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun z => if adaptiveExteriorSummary ι τ z.1 = adaptiveExteriorSummary ι τ c₀
          then F z.1 * G z.2 else 0) =
      (((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) *
        Coupling.expect
          (fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀)) F) *
        Coupling.expect ν G := by
  classical
  calc
    Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun z => if adaptiveExteriorSummary ι τ z.1 = adaptiveExteriorSummary ι τ c₀
          then F z.1 * G z.2 else 0) =
        Coupling.expect (independentColoringCoupling
          (PMF.uniformOfFintype (Coloring M)) ν)
          (fun z => (if adaptiveExteriorSummary ι τ z.1 =
            adaptiveExteriorSummary ι τ c₀ then F z.1 else 0) * G z.2) := by
      rw [adaptiveExteriorIndependentCoupling_eq_independent M N ι τ hτ]
      apply congrArg
      funext z
      by_cases hz : adaptiveExteriorSummary ι τ z.1 = adaptiveExteriorSummary ι τ c₀ <;>
        simp [hz]
    _ = Coupling.expect (PMF.uniformOfFintype (Coloring M))
          (fun c => if adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀
            then F c else 0) * Coupling.expect ν G := by
      simpa only using (independentColoringCoupling_expect_mul
        (PMF.uniformOfFintype (Coloring M)) ν
        (fun c => if adaptiveExteriorSummary ι τ c = adaptiveExteriorSummary ι τ c₀
          then F c else 0) G)
    _ = _ := by rw [uniform_expect_adaptiveExteriorSummary ι τ hτ]

/-- Normalized conditional expectation on a realized summary. -/
theorem adaptiveExteriorIndependentCoupling_normalized_conditional_expect
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (c₀ : Coloring M) (F : Coloring M → ℝ) (G : Coloring N → ℝ) :
    (Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun z => if adaptiveExteriorSummary ι τ z.1 = adaptiveExteriorSummary ι τ c₀
          then F z.1 * G z.2 else 0)) /
      ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) =
      Coupling.expect
          (fiberResamplingLaw M (ι (τ c₀)) (observedPattern M (ι (τ c₀)) c₀)) F *
        Coupling.expect ν G := by
  rw [adaptiveExteriorIndependentCoupling_conditional_expect M N ι τ hτ]
  have hm := (adaptiveExteriorSummary_mass_pos ι τ c₀).ne'
  have hE : (Fintype.card (Extension M (ι (τ c₀))
      (restrict (ι (τ c₀)) c₀.1)) : ℝ) ≠ 0 := by
    have hcard : 0 < Fintype.card (Extension M (ι (τ c₀))
        (restrict (ι (τ c₀)) c₀.1)) := Fintype.card_pos_iff.mpr ⟨⟨c₀, rfl⟩⟩
    exact_mod_cast hcard.ne'
  field_simp

private lemma expect_one {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    Coupling.expect μ (fun _ => (1 : ℝ)) = 1 := by
  simpa [Coupling.expect, Coupling.probability] using Coupling.probability_univ μ

/-- The second colouring has exactly its original conditional expectation on
every realized adaptive exterior summary. -/
theorem adaptiveExteriorIndependentCoupling_normalized_conditional_second_expect
    (M : FiniteColoringModel V) (N : FiniteColoringModel W)
    (ι : H → K → V) (τ : Coloring M → H) [Nonempty (Coloring M)]
    (hτ : AdaptiveObservationRule ι τ) (ν : PMF (Coloring N))
    (c₀ : Coloring M) (G : Coloring N → ℝ) :
    (Coupling.expect (adaptiveExteriorIndependentCoupling M N ι τ ν)
        (fun z => if adaptiveExteriorSummary ι τ z.1 = adaptiveExteriorSummary ι τ c₀
          then G z.2 else 0)) /
      ((Fintype.card (Extension M (ι (τ c₀)) (restrict (ι (τ c₀)) c₀.1)) : ℝ) /
        (Fintype.card (Coloring M) : ℝ)) = Coupling.expect ν G := by
  simpa only [one_mul, expect_one] using
    (adaptiveExteriorIndependentCoupling_normalized_conditional_expect
      M N ι τ hτ ν c₀ (fun _ => (1 : ℝ)) G)

end

end SquareIce.RaySpinka
