import SquareIce.Probability.Whitt.Scalar.Endpoint
import SquareIce.Probability.Whitt.Scalar.Approximation
import SquareIce.Probability.Whitt.FunctionalCLT
import SquareIce.Probability.Whitt.Brownian.Existence
import SquareIce.Probability.QuenchedJ1BoundedLaw
import SquareIce.Probability.QuenchedJ1StrongCorrectorRemoval

/-! # The real martingale functional central limit theorem

We prove the scalar case of Whitt, Theorem 2.1(ii), on the unit interval
for square-integrable martingales with continuous nondecreasing brackets.
We work in the same Skorokhod space as in the planar theorem.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open SquareIce.FullPlaneWalk.QuenchedJ1

namespace SquareIce.Whitt.Scalar

noncomputable section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Convergence of the original càdlàg martingales in the bounded Skorokhod
topology. We require convergence in probability of the bracket only at fixed
times. We construct the Brownian motion and its law as part of the conclusion. -/
theorem martingale_fclt
    {M B : ℕ → ℝ≥0 → Ω → ℝ} {F : ℕ → Filtration ℝ≥0 mΩ}
    (hzero : ∀ n, M n 0 =ᵐ[P] 0)
    (hM : ∀ n, Martingale (M n) (F n) P) (h2 : ∀ n s, MemLp (M n s) 2 P)
    (hr : ∀ n, ∀ᵐ ω ∂P, ∀ s, ContinuousWithinAt (fun u => M n u ω) (Ioi s) s)
    (hl : ∀ n, ∀ᵐ ω ∂P, ∀ s, ∃ l, Tendsto (fun u => M n u ω) (𝓝[<] s) (𝓝 l))
    {J : ℕ → Ω → ℝ}
    (hJ : ∀ n, Integrable (J n) P) (hJ0 : ∀ n, 0 ≤ᵐ[P] J n)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ≥0) 1,
      (M n s ω - Function.leftLim (fun u => M n u ω) s) ^ 2 ≤ J n ω)
    (hlim : Tendsto (fun n => ∫ ω, J n ω ∂P) atTop (𝓝 0))
    (hB : ∀ n, Martingale (fun s ω => M n s ω ^ 2 - B n s ω) (F n) P)
    (hc : ∀ n, ∀ᵐ ω ∂P, Continuous (fun u => B n u ω))
    (hm : ∀ n, ∀ᵐ ω ∂P, Monotone (fun u => B n u ω))
    (h0 : ∀ n, B n 0 =ᵐ[P] 0)
    (hV : ∀ t : ℝ≥0, t ≤ 1 → TendstoInMeasure P (fun n => B n t) atTop (fun _ => (t : ℝ)))
    (Y : ℕ → Ω → CadlagInterval 1 ℝ)
    (he : ∀ n ω t, Y n ω t = M n ⟨t.val, t.property.1⟩ ω)
    (hY : ∀ n, StronglyMeasurable (Y n)) :
    ∃ Q : ProbabilityMeasure (ℝ≥0 → ℝ), ∃ W : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsBrownianReal W Q ∧ ∃ Z : (ℝ≥0 → ℝ) → CadlagInterval 1 ℝ,
        (∀ ω t, Z ω t = W ⟨t.val, t.property.1⟩ ω) ∧
        TendstoInDistribution Y atTop Z (fun _ => P) Q := by
  let X n k ω := ContinuousHorizonPath.toCadlag (U := 1) (gridPolygon (M n) k ω)
  have hX n k : StronglyMeasurable (X n k) := by
    have hmeas : Measurable (gridPolygon (M n) k) := by
      apply measurable_arrayPolygon
      intro i
      have hm' (t) := ((hM n).stronglyMeasurable t).measurable.mono ((F n).le t) le_rfl
      exact (hm' _).sub (hm' _)
    exact continuous_toCadlag.comp_stronglyMeasurable hmeas.stronglyMeasurable
  let D n k ω := j1Dist (Y n ω) (X n k ω)
  have hDm n k : Measurable (D n k) :=
    ((hY n).edist (hX n k)).measurable.ennreal_toReal
  have hD n k ω : D n k ω ∈ Icc (0 : ℝ) 1 := ⟨j1Dist_nonneg _ _, j1Dist_le_one _ _⟩
  have hbound n k ω c (hc' : 0 ≤ c)
      (h : ∀ t : Set.Icc (0 : ℝ) 1,
        |M n ⟨t.val, t.property.1⟩ ω - gridPolygon (M n) k ω t| ≤ c) :
      D n k ω ≤ c := by
    refine (j1Dist_le_identityPathDist _ _).trans ?_
    apply ENNReal.toReal_le_of_le_ofReal hc'
    refine iSup_le fun t => (min_le_right _ _).trans ?_
    rw [edist_dist, Real.dist_eq, he]
    exact ENNReal.ofReal_le_ofReal (h t)
  obtain ⟨R, hR⟩ := exists_grid_approximation hzero hr hl hJ hJ0 hj hlim D hDm hD hbound
  obtain ⟨L, hL⟩ := exists_regularGrid_lindeberg (T := 1) hM h2 hr hl hJ hJ0 hj hlim
  obtain ⟨V, hV'⟩ := exists_regularGrid_condVar M F P hM h2 hB hc hm h0 hV
  let r (n : ℕ) := R n + L n + V n + n
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n _) tendsto_id
  let A := MartDiffArray.ofGrid M F P hM h2 (fun n => regularGrid 1 (r n))
    (fun n => regularGrid_mono 1 (r n)) r
  obtain ⟨Q, W, hW, hWm, hWc⟩ := Brownian.exists_isBrownianReal
  let _ : IsProbabilityMeasure Q := hW.isGaussianProcess.isProbabilityMeasure
  let Z (ω : ℝ≥0 → ℝ) : ContinuousHorizonPath 1 ℝ :=
    ⟨fun t => W ⟨t.val, t.property.1⟩ ω,
      (hWc ω).comp (continuous_subtype_val.subtype_mk fun t => t.property.1)⟩
  refine ⟨⟨Q, inferInstance⟩, W, hW, fun ω => (Z ω).toCadlag, fun _ _ => rfl, ?_⟩
  change TendstoInDistribution Y atTop (fun ω => (Z ω).toCadlag) (fun _ => P) Q
  have hconv := tendstoInDistribution_brownian A hr'
    (hV' r (fun n => by unfold r; omega) hr') (hL r (fun n => by unfold r; omega))
    hW.toIsPreBrownianReal hWm hWc
  have hmap : Continuous (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      ContinuousHorizonPath.toCadlag (U := 1) f) := continuous_toCadlag (U := 1) (E := ℝ)
  have ht := hconv.continuous_comp hmap
  exact tendstoInDistribution_j1_of_tendstoDistInMeasure_of_aestronglyMeasurable
    (X := fun n => X n (r n)) Y _ ht
    (hR r (fun n => by unfold r; omega)) (fun n => (hX n _).aestronglyMeasurable)
    (fun n => (hY n).aestronglyMeasurable)

end
end SquareIce.Whitt.Scalar
