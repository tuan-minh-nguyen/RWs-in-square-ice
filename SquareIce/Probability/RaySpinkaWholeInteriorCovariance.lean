/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.RaySpinkaWholeInteriorLimit
import SquareIce.Probability.RaySpinkaWholeArrowCovariance

/-! Covariance of `L^q` arrow observables from a whole-interior coupling. -/

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace

namespace SquareIce.RaySpinka.WholeInteriorPower

open SquareIce Environment InfiniteVolume TorusLimit TorusLimit.M7
open NativeCellCovariance NativeColoringCoupling WholeInteriorLimit WholeRegionCovariance

noncomputable section
set_option warningAsError true
set_option autoImplicit false

/-- General-`q` native covariance from a single whole-arrow failure event.
The exponent is exactly `1 - 2/q`, with no observation-cardinality factor. -/
theorem abs_covariance_le_of_nativeInteriorExteriorCoupling_q
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) {q : ℝ} (hq : 2 < q)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * lpNorm F (ENNReal.ofReal q) D.π * lpNorm H (ENNReal.ofReal q) D.π *
        ε ^ (1 - 2 / q) := by
  let A : Set (Environment × Environment) := finiteArrowDisagreement J
  have hA : MeasurableSet A := measurableSet_finiteArrowDisagreement J
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro j hj
    by_contra hne
    apply hz
    change z ∈ ⋃ j ∈ J, arrowDisagreementAt j
    simp only [Set.mem_iUnion]
    exact ⟨j, ⟨hj, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure (Environment × Environment)) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (j : ↥(E \ C)) =>
        arrow j.1.1 z.1 j.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  have hmain := abs_covariance_le_of_whole_failure F H A hA
    c.map_fst c.map_snd hq hFq hHq hind hagree
  have he : 0 ≤ 1 - 2 / q := by
    have hq0 : 0 < q := by linarith
    exact sub_nonneg.mpr ((div_le_one hq0).2 (by linarith))
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow measureReal_nonneg c.disagreement_le he)
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) lpNorm_nonneg)
      lpNorm_nonneg))

/-- Power-law form of the general-`q` native whole-interior estimate. -/
theorem abs_covariance_le_of_nativeInteriorExteriorCoupling_q_power
    (D : StationaryModel) {E C : Set (Axis × Lattice)}
    {J : Finset (Axis × Lattice)} {ε : ℝ}
    (c : NativeInteriorExteriorCoupling D E C J ε)
    (F H : Environment → ℝ)
    (He : (↥(E \ C) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun q : ↥(E \ C) => arrow q.1.1 ω q.1.2))
    (hFmeas : Measurable F) {q C₀ ρ α : ℝ} (hq : 2 < q)
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η)
    (hrate : ε ≤ C₀ * ρ ^ α) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * C₀ ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) D.π *
        lpNorm H (ENNReal.ofReal q) D.π * ρ ^ (α * (1 - 2 / q)) := by
  let A : Set (Environment × Environment) := finiteArrowDisagreement J
  have hA : MeasurableSet A := measurableSet_finiteArrowDisagreement J
  have hagree : ∀ z ∉ A, F z.1 = F z.2 := by
    intro z hz
    apply hlocal
    intro j hj
    by_contra hne
    apply hz
    change z ∈ ⋃ j ∈ J, arrowDisagreementAt j
    simp only [Set.mem_iUnion]
    exact ⟨j, ⟨hj, hne⟩⟩
  have hind : IndepFun (fun z : Environment × Environment => H z.1)
      (fun z => F z.2) (c.law : Measure (Environment × Environment)) := by
    have hi := c.independent.comp hHe hFmeas
    change IndepFun
      (He ∘ (fun (z : Environment × Environment) (j : ↥(E \ C)) =>
        arrow j.1.1 z.1 j.1.2)) (F ∘ Prod.snd)
      (c.law : Measure (Environment × Environment)) at hi
    apply hi.congr
    · exact ae_of_all _ fun z => by
        simp only [Function.comp_apply]
        exact (hHdef z.1).symm
    · exact ae_of_all _ fun _ => rfl
  exact abs_covariance_le_of_whole_failure_power F H A hA
    c.map_fst c.map_snd hq hC₀ hρ hFq hHq hind hagree
      (c.disagreement_le.trans hrate)

/-- Transport the general-`q` estimate through the existing proper-colouring
to native-colouring map. -/
theorem abs_covariance_le_of_properInteriorExteriorCoupling_q_power
    (D : StationaryModel) (μ : ProbabilityMeasure ProperColoring)
    (hμ : Measure.map environmentOfColoring (μ : Measure ProperColoring) = D.π)
    (S : Set Lattice) (K : Finset Lattice) (J : Finset (Axis × Lattice)) (ε : ℝ)
    (hJK : ∀ j ∈ J, j.2 ∈ K ∧ j.2 - arrowPrevious j.1 ∈ K)
    (c : ProperInteriorExteriorCoupling μ S K ε)
    (F H : Environment → ℝ)
    (He : (↥(Set.univ \ arrowUnsupportedBy S) → ℤ) → ℝ) (hHe : Measurable He)
    (hHdef : ∀ ω, H ω = He (fun j : ↥(Set.univ \ arrowUnsupportedBy S) =>
      arrow j.1.1 ω j.1.2))
    (hFmeas : Measurable F) {q C₀ ρ α : ℝ} (hq : 2 < q)
    (hC₀ : 0 ≤ C₀) (hρ : 0 ≤ ρ)
    (hFq : MemLp F (ENNReal.ofReal q) D.π)
    (hHq : MemLp H (ENNReal.ofReal q) D.π)
    (hlocal : ∀ ω η, (∀ j ∈ J, arrow j.1 ω j.2 = arrow j.1 η j.2) →
      F ω = F η)
    (hrate : ε ≤ C₀ * ρ ^ α) :
    |(∫ ω, F ω * H ω ∂D.π) - (∫ ω, F ω ∂D.π) *
        (∫ ω, H ω ∂D.π)| ≤
      2 * C₀ ^ (1 - 2 / q) * lpNorm F (ENNReal.ofReal q) D.π *
        lpNorm H (ENNReal.ofReal q) D.π * ρ ^ (α * (1 - 2 / q)) := by
  exact abs_covariance_le_of_nativeInteriorExteriorCoupling_q_power D
    (nativeInteriorExteriorCouplingOfColoring D μ hμ S K J ε hJK c)
    F H He hHe hHdef hFmeas hq hC₀ hρ hFq hHq hlocal hrate

end
end SquareIce.RaySpinka.WholeInteriorPower
