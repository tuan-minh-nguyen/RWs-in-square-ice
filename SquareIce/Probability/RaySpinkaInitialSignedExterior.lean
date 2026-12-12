import SquareIce.Probability.RaySpinkaSecondLargeDomainResampling
import SquareIce.Probability.RaySpinkaExactObservationRecursion

set_option warningAsError true
set_option maxHeartbeats 1600000

/-! First reveal the signed exterior, before the ordered absolute-height
exploration. Mixing continuations that each retain the original second
marginal then proves the required exterior factorization. -/
open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
namespace SquareIce.RaySpinka.InitialSignedExterior
open SquareIce.RaySpinka.SecondLargeDomain
open SquareIce.RaySpinka.ExactAbsoluteObservation
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {X Y R : Type*}

/-- Retain the first configuration and its actual signed exterior data. -/
def exteriorJoint (μ : PMF X) (e : X → R) : PMF (X × R) :=
  μ.map fun x => (x,e x)

lemma exteriorJoint_fst (μ : PMF X) (e : X → R) :
    (exteriorJoint μ e).map Prod.fst = μ := by
  rw [exteriorJoint, PMF.map_comp]
  exact PMF.map_id μ

lemma exteriorJoint_snd (μ : PMF X) (e : X → R) :
    (exteriorJoint μ e).map Prod.snd = μ.map e := by
  rw [exteriorJoint,PMF.map_comp]
  rfl

variable [Fintype X] [Fintype R] [Nonempty X]

/-- A sample from a charged conditional first law retains exactly the
signed data that were revealed before coupling. -/
lemma conditionalFirst_retains (μ : PMF X) (e : X → R) {r : R}
    (hr : r ∈ (μ.map e).support) {x : X}
    (hx : x ∈ (conditionalFirst (exteriorJoint μ e) r).support) : e x = r := by
  have hf : secondFibreMass (exteriorJoint μ e) r ≠ 0 := by
    rw [secondFibreMass_eq_map_snd,exteriorJoint_snd]
    exact ((μ.map e).mem_support_iff r).mp hr
  have hp : (exteriorJoint μ e) (x,r) ≠ 0 := by
    intro hz
    apply ((conditionalFirst (exteriorJoint μ e) r).mem_support_iff x).mp hx
    rw [conditionalFirst_apply_of_ne_zero _ hf, hz,zero_mul]
  obtain ⟨w,_,hw⟩ := (PMF.mem_support_map_iff _ _ _).mp
    (((exteriorJoint μ e).mem_support_iff (x,r)).mpr hp)
  have hwx : w = x := congrArg Prod.fst hw
  have hwr : e w = r := congrArg Prod.snd hw
  simpa [hwx] using hwr

/-- The joint law assembled after the initial signed revelation. -/
def initialCoupling (μ : PMF X) (e : X → R) (q : R → PMF (X × Y)) : PMF (X × Y) :=
  (μ.map e).bind q

/-- Both original marginals are preserved, even when the continuation is
chosen separately for every value of the initial signed exterior. -/
theorem initialCoupling_marginals (μ : PMF X) (ν : PMF Y) (e : X → R)
    (q : R → PMF (X × Y))
    (hf : ∀ r ∈ (μ.map e).support,
      (q r).map Prod.fst = conditionalFirst (exteriorJoint μ e) r)
    (hs : ∀ r ∈ (μ.map e).support,(q r).map Prod.snd = ν) :
    (initialCoupling μ e q).map Prod.fst = μ ∧
      (initialCoupling μ e q).map Prod.snd = ν := by
  constructor
  · rw [initialCoupling,PMF.map_bind]
    calc
      _ = (μ.map e).bind (conditionalFirst (exteriorJoint μ e)) := by
        exact bind_congr_support _ _ _ hf
      _ = (exteriorJoint μ e).map Prod.fst := by
        rw [← exteriorJoint_snd]
        exact bind_secondMarginal_conditionalFirst _
      _ = μ := exteriorJoint_fst μ e
  · rw [initialCoupling,PMF.map_bind]
    calc
      _ = (μ.map e).bind (fun _ => ν) := bind_congr_support _ _ _ hs
      _ = ν := PMF.bind_const _ _

/-- The original first exterior is a pointwise constant on every charged
continuation. This follows from its conditional first marginal. -/
lemma charged_continuation_retains (μ : PMF X) (e : X → R)
    (q : R → PMF (X × Y))
    (hf : ∀ r ∈ (μ.map e).support,
      (q r).map Prod.fst = conditionalFirst (exteriorJoint μ e) r)
    {r : R} (hr : r ∈ (μ.map e).support) {z : X × Y} (hz : z ∈ (q r).support) :
    e z.1 = r := by
  apply conditionalFirst_retains μ e hr
  rw [← hf r hr]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨z,hz,rfl⟩

variable [Fintype Y]

/-- The entire first exterior is independent of the entire second sample,
not just its restrictions to a finite observation set. -/
theorem initialCoupling_factorization (μ : PMF X) (ν : PMF Y) (e : X → R)
    (q : R → PMF (X × Y))
    (hf : ∀ r ∈ (μ.map e).support,
      (q r).map Prod.fst = conditionalFirst (exteriorJoint μ e) r)
    (hs : ∀ r ∈ (μ.map e).support,(q r).map Prod.snd = ν) :
    ExteriorFactorization (initialCoupling μ e q) e := by
  intro f g
  have hm := initialCoupling_marginals μ ν e q hf hs
  have hi (r : R) (hr : r ∈ (μ.map e).support) :
      Coupling.expect (q r) (fun z => f (e z.1) * g z.2) = f r * Coupling.expect ν g := by
    calc
      _ = Coupling.expect (q r) (fun z => f r * g z.2) := by
        unfold Coupling.expect
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z ∈ (q r).support
        · simp only [charged_continuation_retains μ e q hf hr hz]
        · simp [((q r).apply_eq_zero_iff z).mpr hz]
      _ = f r * Coupling.expect (q r) (fun z => g z.2) := by
        unfold Coupling.expect
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = f r * Coupling.expect ν g := by
        rw [← expect_map_fintype (q r) Prod.snd g,hs r hr]
  have hq : Coupling.expect (μ.map e) f = Coupling.expect μ (fun x => f (e x)) :=
    expect_map_fintype μ e f
  rw [hm.1,hm.2,← hq]
  change Coupling.expect ((μ.map e).bind q) _ = _
  rw [expect_bind_fintype]
  calc
    _ = ∑ r, ((μ.map e) r).toReal * (f r * Coupling.expect ν g) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r ∈ (μ.map e).support
      · rw [hi r hr]
      · simp [((μ.map e).apply_eq_zero_iff r).mpr hr]
    _ = Coupling.expect (μ.map e) f * Coupling.expect ν g := by
      unfold Coupling.expect
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      ring

end
end SquareIce.RaySpinka.InitialSignedExterior
