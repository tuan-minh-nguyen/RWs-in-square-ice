import SquareIce.RaySpinka.Exploration.GenuineExplorationHistory

/-!
# Joint cylinder laws for genuine essential signs

The principal module proves factorization for all finite products.  This
independent client converts that statement to the exact finite probability of
an arbitrary prescribed length-`n` sign sequence.  It also checks the
length-one instantiation against the integrated one-step geometric interface.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.GenuineExplorationHistory.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

private lemma probability_eq_expect_ite {α : Type*} [Fintype α]
    (μ : PMF α) (S : Set α) :
    Coupling.probability μ S = Coupling.expect μ (fun x => if x ∈ S then 1 else 0) := by
  classical
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ S <;> simp [hx]

private lemma survivingUniformLaw_expect_one (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)] :
    Coupling.expect (survivingUniformLaw γ a H hH n) (fun _ => (1 : ℝ)) = 1 := by
  rw [survivingUniformLaw, expect_uniformOfFintype]
  simp

/-- **Exact joint cylinder law.**  Conditional on the existence of `n`
 genuine transitions, every prescribed sequence of their Boolean `+2` signs
 has real probability `(1/2)^n` under the normalized initial-domain law. -/
theorem survivingUniformLaw_sign_cylinder (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (SurvivingExtension γ a H hH n)]
    [Nonempty (SurvivingExtension γ a H hH n)] (t : ℕ → Bool) :
    Coupling.probability (survivingUniformLaw γ a H hH n)
      {h | ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i = t i} = (1 / 2 : ℝ) ^ n := by
  classical
  let μ := survivingUniformLaw γ a H hH n
  let S : Set (SurvivingExtension γ a H hH n) :=
    {h | ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i = t i}
  let F : ℕ → Bool → ℝ := fun i b => if b = t i then 1 else 0
  have hfactor := survivingUniformLaw_expect_history_signProducts ∅ γ a ha H hH n hgeom
    (fun _ => (1 : ℝ)) F
  have hleft : Coupling.probability μ S =
      Coupling.expect μ (fun h => 1 * rangeSignProduct γ a H hH n n F h) := by
    rw [probability_eq_expect_ite]
    apply congrArg (Coupling.expect μ)
    funext h
    by_cases hh : h ∈ S
    · have hp : ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i = t i := hh
      simp [S, rangeSignProduct, F, Finset.prod_boole]
    · have hp : ¬ ∀ i ∈ Finset.range n, stageSignAt γ a H hH n h i = t i := by
        simpa [S] using hh
      simp [S, rangeSignProduct, F, Finset.prod_boole]
  have hone : Coupling.expect μ (fun _ => (1 : ℝ)) = 1 :=
    survivingUniformLaw_expect_one γ a H hH n
  have havg (i : ℕ) : boolFairAverage (F i) = (1 / 2 : ℝ) := by
    cases ht : t i <;> simp [boolFairAverage, F, ht]
  have hright : Coupling.expect μ (fun _ => (1 : ℝ)) *
      ∏ i ∈ Finset.range n, boolFairAverage (F i) = (1 / 2 : ℝ) ^ n := by
    rw [hone, one_mul]
    simp_rw [havg]
    simp
  exact hleft.trans (hfactor.trans hright)

/-- The length-one case follows from exactly the integrated one-step envelope
 and height-uniqueness hypotheses; no new stopped-sign premise is supplied. -/
theorem survivingUniformLaw_one_sign_cylinder (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0)
    (hgeom : InteriorTraceGeometry γ a H hH)
    [Fintype (SurvivingExtension γ a H hH 1)]
    [Nonempty (SurvivingExtension γ a H hH 1)] (t : ℕ → Bool) :
    Coupling.probability (survivingUniformLaw γ a H hH 1)
      {h | ∀ i ∈ Finset.range 1, stageSignAt γ a H hH 1 h i = t i} = 1 / 2 := by
  simpa using survivingUniformLaw_sign_cylinder γ a ha H hH 1
    (stoppedHistoryGeometry_one γ a ha H hH hgeom) t

end
end SquareIce.RaySpinka.GenuineExplorationHistory.Client
