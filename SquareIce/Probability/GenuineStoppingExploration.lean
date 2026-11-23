import SquareIce.Probability.AdaptiveDomainMarkov
import SquareIce.Probability.RaySpinkaTwoStep

set_option maxHeartbeats 800000

/-!
# A genuine stopped exploration with its compatibility history

The one-site genuine child does not contain the whole compatibility
certificate read by `LevelReflectionCompatible`.  We repair the observation
history by revealing `diamondRegion` on the genuine branch; this region
contains both the genuine singleton child and the complete certificate.  The zero-centre fallback reveals
the whole finite domain.  The resulting stopping rule is nonconstant.

Both exact resampling statements below concern actual square-lattice
colourings.  The scale statement is deliberately only the true exponent-zero
computation: this example supplies no strict scale loss or mixing estimate.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka

open FiniteColoringModel
open SquareIce

noncomputable section

local instance genuineStoppingPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

local instance diamondModelNonempty : Nonempty (Coloring diamondModel) :=
  squareLatticeColoringNonempty (diamond 3) (by decide)

local instance diamondAdaptiveEventFintype :
    Fintype {c : Coloring diamondModel //
      LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
        c.1 diamondOrigin ≠ 0} := diamondAdaptiveFiberFintype

local instance diamondAdaptiveEventNonempty :
    Nonempty {c : Coloring diamondModel //
      LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
        c.1 diamondOrigin ≠ 0} := diamondAdaptiveFiberNonempty

/-- `true` is the zero-centre fallback; `false` is the genuine nonzero
fibre branch. -/
def diamondStoppingBranch (c : Coloring diamondModel) : Bool :=
  decide (c.1 diamondOrigin = 0)

/-- On the fallback this is the identity, so the whole colouring is revealed.
On the genuine branch it reveals exactly `diamondRegion`; outside that region
it repeats the already revealed origin. -/
def diamondObservationEmbedding (b : Bool) (v : DiamondDomain) : DiamondDomain :=
  if b then v else if v ∈ diamondRegion then v else diamondOrigin

lemma diamondObservationEmbedding_of_mem {v : DiamondDomain}
    (hv : v ∈ diamondRegion) :
    diamondObservationEmbedding false v = v := by
  simp [diamondObservationEmbedding, hv]

lemma diamondObservationEmbedding_origin (b : Bool) :
    diamondObservationEmbedding b diamondOrigin = diamondOrigin := by
  cases b <;> simp [diamondObservationEmbedding]

/-- The zero/nonzero branch is genuinely stopping-compatible with its own
observation region. -/
theorem diamondStoppingBranch_adaptive :
    AdaptiveObservationRule diamondObservationEmbedding diamondStoppingBranch := by
  intro c d hcd
  by_cases hc : c.1 diamondOrigin = 0
  · have hfull : c.1 = d.1 := by
      funext v
      have hv := congrFun hcd v
      simpa [diamondStoppingBranch, hc, restrict,
        diamondObservationEmbedding, Function.comp_def] using hv
    have h : c = d := Subtype.ext hfull
    rw [h]
  · have hv := congrFun hcd diamondOrigin
    have horigin : c.1 diamondOrigin = d.1 diamondOrigin := by
      simpa [diamondStoppingBranch, hc, restrict,
        diamondObservationEmbedding, diamondOrigin_mem, Function.comp_def] using hv
    have hd : d.1 diamondOrigin ≠ 0 := by
      rw [← horigin]
      exact hc
    simp [diamondStoppingBranch, hc, hd]

/-- The stopping rule really takes both values on actual square-lattice
colourings; it is not a formally adaptive constant rule. -/
theorem diamondStoppingBranch_nonconstant :
    ∃ c d : Coloring diamondModel,
      diamondStoppingBranch c ≠ diamondStoppingBranch d := by
  let zero := alternatingSquareLatticeColoring (diamond 3) (by decide : (0 : ZMod 3) ≠ 1)
  refine ⟨zero, diamondPlus_finite, ?_⟩
  have hz : zero.1 diamondOrigin = 0 := by
    simp [zero, alternatingSquareLatticeColoring, alternatingColor,
      diamondOrigin, EvenVertex, parity_simps]
  have hpval : diamondPlus_finite.1 diamondOrigin = 2 := by
    norm_num [diamondPlus_finite_apply, diamondPlusColor, diamondOrigin]
  have hp : diamondPlus_finite.1 diamondOrigin ≠ 0 := by
    rw [hpval]
    decide
  have hzb : diamondStoppingBranch zero = true := by simp [diamondStoppingBranch, hz]
  have hpb : diamondStoppingBranch diamondPlus_finite = false := by
    simp only [diamondStoppingBranch, decide_eq_false_iff_not]
    exact hp
  rw [hzb, hpb]
  decide

/-- Exact unconditional preservation for the nonconstant repaired stop on the
literal finite square-lattice model. -/
theorem diamondStoppedResampling_unconditional :
    adaptiveExplorationResamplingLaw diamondModel diamondObservationEmbedding
        diamondStoppingBranch = PMF.uniformOfFintype (Coloring diamondModel) := by
  exact adaptiveExplorationResamplingLaw_eq_uniform diamondModel
    diamondObservationEmbedding diamondStoppingBranch diamondStoppingBranch_adaptive

/-- Equality of the revealed patterns on the genuine branch gives equality at
every vertex of the compatibility region. -/
lemma eq_on_diamondRegion_of_observed_eq {c d : Coloring diamondModel}
    (hc : c.1 diamondOrigin ≠ 0)
    (hcd : restrict (diamondObservationEmbedding (diamondStoppingBranch c)) c.1 =
      restrict (diamondObservationEmbedding (diamondStoppingBranch c)) d.1)
    {v : DiamondDomain} (hv : v ∈ diamondRegion) : c.1 v = d.1 v := by
  have h := congrFun hcd v
  simpa [diamondStoppingBranch, hc, restrict,
    diamondObservationEmbedding, hv, Function.comp_def] using h

/-- The repaired history is saturated for the literal compatibility event:
uniformly resampling its extension fibre cannot leave that event. -/
theorem diamondCompatible_of_observed_eq {c d : Coloring diamondModel}
    (hc : LevelReflectionCompatible diamondModel diamondRegion 0 c)
    (hn : c.1 diamondOrigin ≠ 0)
    (hcd : restrict (diamondObservationEmbedding (diamondStoppingBranch c)) c.1 =
      restrict (diamondObservationEmbedding (diamondStoppingBranch c)) d.1) :
    LevelReflectionCompatible diamondModel diamondRegion 0 d := by
  refine ⟨hc.1, ?_, ?_⟩
  · intro v w hvw hv hw
    rw [← eq_on_diamondRegion_of_observed_eq hn hcd hv]
    exact hc.2.1 v w hvw hv hw
  · intro v w hvw hv hw
    rw [← eq_on_diamondRegion_of_observed_eq hn hcd hw]
    exact hc.2.2 v w hvw hv hw

/-- An event stable under every extension fibre selected from inside it. -/ 
def SaturatedAdaptiveEvent {V H K : Type*} [Fintype V] [Fintype K]
    {M : FiniteColoringModel V} (ι : H → K → V) (τ : Coloring M → H)
    (S : Coloring M → Prop) : Prop :=
  ∀ c, S c → ∀ d,
    restrict (ι (τ c)) c.1 = restrict (ι (τ c)) d.1 → S d

/-- Adaptive reveal-and-resample starting from the uniform law on a finite
saturated event, with the output kept as a full model colouring. -/
noncomputable def saturatedAdaptiveResamplingLaw {V H K : Type*}
    [Fintype V] [Fintype K] {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (S : Coloring M → Prop)
    [Fintype {c // S c}] [Nonempty {c // S c}] : PMF (Coloring M) :=
  (PMF.uniformOfFintype {c // S c}).bind fun c =>
    fiberResamplingLaw M (ι (τ c.1)) (observedPattern M (ι (τ c.1)) c.1)

/-- Exact conditional disintegration.  Saturation is precisely what lets the
selected extension count, rather than an unrelated full-model fibre count,
cancel against the number of event members with the target pattern. -/
theorem saturatedAdaptiveResamplingLaw_eq_map {V H K : Type*}
    [Fintype V] [Fintype K] {M : FiniteColoringModel V}
    (ι : H → K → V) (τ : Coloring M → H) (S : Coloring M → Prop)
    [Fintype {c // S c}] [Nonempty {c // S c}]
    (hτ : AdaptiveObservationRule ι τ) (hS : SaturatedAdaptiveEvent ι τ S) :
    saturatedAdaptiveResamplingLaw ι τ S =
      (PMF.uniformOfFintype {c // S c}).map (fun c => c.1) := by
  classical
  apply PMF.ext
  intro d
  by_cases hd : S d
  · let dd : {c // S c} := ⟨d, hd⟩
    rw [saturatedAdaptiveResamplingLaw, PMF.bind_apply, tsum_fintype]
    simp_rw [adaptiveExplorationResamplingLaw_summand M ι τ hτ]
    simp_rw [PMF.uniformOfFintype_apply]
    let E := Fintype.card (Extension M (ι (τ d)) (restrict (ι (τ d)) d.1))
    let U := {c : {c // S c} //
      restrict (ι (τ d)) c.1.1 = restrict (ι (τ d)) d.1}
    let e : U ≃ Extension M (ι (τ d)) (restrict (ι (τ d)) d.1) :=
      { toFun := fun c => ⟨c.1.1, c.2⟩
        invFun := fun c => ⟨⟨c.1, hS d hd c.1 c.2.symm⟩, c.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
    have hcard : (Finset.univ.filter fun c : {c // S c} =>
          restrict (ι (τ d)) c.1.1 = restrict (ι (τ d)) d.1).card = E := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr e
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      hcard]
    have hEpos : 0 < E := by
      dsimp [E]
      exact Fintype.card_pos_iff.mpr ⟨⟨d, rfl⟩⟩
    have hE0 : (E : ℝ≥0∞) ≠ 0 := by exact_mod_cast hEpos.ne'
    have hEtop : (E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top E
    rw [PMF.map_apply, tsum_eq_single dd]
    · rw [if_pos rfl, PMF.uniformOfFintype_apply]
      calc
        (E : ℝ≥0∞) * ((Fintype.card {c // S c} : ℝ≥0∞)⁻¹ * (E : ℝ≥0∞)⁻¹) =
            (Fintype.card {c // S c} : ℝ≥0∞)⁻¹ * ((E : ℝ≥0∞) * (E : ℝ≥0∞)⁻¹) := by
          ac_rfl
        _ = (Fintype.card {c // S c} : ℝ≥0∞)⁻¹ := by
          rw [ENNReal.mul_inv_cancel hE0 hEtop, mul_one]
    · intro c hc
      have hne : d ≠ c.1 := by
        intro h
        apply hc
        apply Subtype.ext
        exact h.symm
      simp [hne]
  · have hleft : saturatedAdaptiveResamplingLaw ι τ S d = 0 := by
      rw [saturatedAdaptiveResamplingLaw, PMF.bind_apply]
      rw [ENNReal.tsum_eq_zero]
      intro c
      have hz : fiberResamplingLaw M (ι (τ c.1))
          (observedPattern M (ι (τ c.1)) c.1) d = 0 := by
        by_contra hn
        have hs : d ∈ (fiberResamplingLaw M (ι (τ c.1))
            (observedPattern M (ι (τ c.1)) c.1)).support := hn
        have hp := observedPattern_eq_of_mem_support_fiberResamplingLaw M
          (ι (τ c.1)) (observedPattern M (ι (τ c.1)) c.1) hs
        have hreg : restrict (ι (τ c.1)) c.1.1 = restrict (ι (τ c.1)) d.1 :=
          congrArg Subtype.val hp.symm
        exact hd (hS c.1 c.2 d hreg)
      rw [hz, mul_zero]
    rw [hleft, PMF.map_apply]
    symm
    rw [ENNReal.tsum_eq_zero]
    intro c
    have hne : d ≠ c.1 := by
      intro h
      apply hd
      rw [h]
      exact c.2
    simp [hne]

/-- The literal diamond adaptive event is saturated by the repaired stop. -/ 
theorem diamondAdaptiveEvent_saturated :
    SaturatedAdaptiveEvent diamondObservationEmbedding diamondStoppingBranch
      (fun c => LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
        c.1 diamondOrigin ≠ 0) := by
  intro c hc d hcd
  have hcompat := diamondCompatible_of_observed_eq hc.1 hc.2 hcd
  refine ⟨hcompat, ?_⟩
  have horigin := eq_on_diamondRegion_of_observed_eq hc.2 hcd diamondOrigin_mem
  rw [← horigin]
  exact hc.2

/-- **Conditional adaptive domain-Markov law on the genuine fibre.**
Revealing the repaired compatibility history and uniformly resampling its
extension preserves the actual normalized `diamondAdaptiveUniformLaw`, viewed
as a law on full finite colourings. -/
theorem diamondStoppedResampling_conditional :
    saturatedAdaptiveResamplingLaw diamondObservationEmbedding diamondStoppingBranch
        (fun c => LevelReflectionCompatible diamondModel diamondRegion 0 c ∧
          c.1 diamondOrigin ≠ 0) =
      diamondAdaptiveUniformLaw.map (fun c : DiamondAdaptiveFiber => c.1) := by
  exact saturatedAdaptiveResamplingLaw_eq_map diamondObservationEmbedding
    diamondStoppingBranch _ diamondStoppingBranch_adaptive diamondAdaptiveEvent_saturated

/-- On the genuine fibre, the observable lattice domain is exactly the
radius-two compatibility region. -/
def diamondStoppedDomain (c : Coloring diamondModel) : Finset (ℤ × ℤ) :=
  if diamondStoppingBranch c then diamond 3 else diamond 2

@[simp] theorem diamondStoppedDomain_of_fiber (c : DiamondAdaptiveFiber) :
    diamondStoppedDomain c.1 = diamond 2 := by
  simp [diamondStoppedDomain, diamondStoppingBranch, c.2.2]

/-- The repaired observation contains the literal domain selected by the
one-step `genuineEssentialTrace`. -/
theorem genuine_child_subset_repaired_observation (c : DiamondAdaptiveFiber) :
    ({0} : Finset (ℤ × ℤ)) ⊆ diamondStoppedDomain c.1 ∧
      genuineDomainTrace 1 (diamondParent c) = [{0}] := by
  rw [diamondStoppedDomain_of_fiber, genuineDomainTrace_diamond_one]
  constructor
  · intro z hz
    simp only [Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]
  · rfl

/-- The compatibility observation followed by the genuine one-step trace is
itself a nested `EssentialHistory`; the repaired history is an actual prefix
extension, not a replacement of the genuine child. -/
def repairedDiamondEssentialHistory (B : Finset (ℤ × ℤ))
    (c : DiamondAdaptiveFiber) : EssentialHistory B where
  domains := diamondStoppedDomain c.1 :: genuineDomainTrace 1 (diamondParent c)
  nested := by
    rw [diamondStoppedDomain_of_fiber, genuineDomainTrace_diamond_one]
    apply nestedDomainChain_pair
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst z
    norm_num [mem_diamond]

@[simp] theorem repairedDiamondEssentialHistory_domains (B : Finset (ℤ × ℤ))
    (c : DiamondAdaptiveFiber) :
    (repairedDiamondEssentialHistory B c).domains = [diamond 2, {0}] := by
  change diamondStoppedDomain c.1 :: genuineDomainTrace 1 (diamondParent c) = _
  rw [diamondStoppedDomain_of_fiber, genuineDomainTrace_diamond_one]

@[simp] theorem repairedDiamondEssentialHistory_tail (B : Finset (ℤ × ℤ))
    (c : DiamondAdaptiveFiber) :
    (repairedDiamondEssentialHistory B c).domains.tail =
      genuineDomainTrace 1 (diamondParent c) := rfl

/-- The repaired observation is exactly the old parent domain on this fibre. -/
@[simp] theorem repaired_observation_eq_parent (c : DiamondAdaptiveFiber) :
    diamondStoppedDomain c.1 = (diamondParent c).certificate.enclosed := by
  rw [diamondStoppedDomain_of_fiber, diamondParent_enclosed]

/-- Exact scale of both the repaired observation and the genuine child.  This
is a non-improvement statement, not a hidden strict dyadic-loss estimate. -/
theorem repaired_observation_scale (c : DiamondAdaptiveFiber) :
    enclosedDyadicExponent (diamondStoppedDomain c.1) 0 = 0 ∧
      enclosedDyadicExponent ((genuineDomainTrace 1 (diamondParent c)).head!) 0 = 0 := by
  rw [diamondStoppedDomain_of_fiber, genuineDomainTrace_diamond_one]
  exact ⟨enclosedDyadicExponent_diamond_two,
    enclosedDyadicExponent_singleton_zero⟩

/-- Both the compatibility-reveal stage and the following singleton-child
stage have exact zero dyadic decrement in this concrete example. -/
theorem repaired_observation_dyadic_decrement (c : DiamondAdaptiveFiber) :
    dyadicRadiusDecrement (diamondParent c).certificate.enclosed
        (diamondStoppedDomain c.1) 0 = 0 ∧
      dyadicRadiusDecrement (diamondStoppedDomain c.1)
        ((genuineDomainTrace 1 (diamondParent c)).head!) 0 = 0 := by
  rw [← repaired_observation_eq_parent]
  simp [dyadicRadiusDecrement, diamondStoppedDomain_of_fiber,
    genuineDomainTrace_diamond_one, enclosedDyadicExponent_diamond_two,
    enclosedDyadicExponent_singleton_zero]

end

end SquareIce.RaySpinka
