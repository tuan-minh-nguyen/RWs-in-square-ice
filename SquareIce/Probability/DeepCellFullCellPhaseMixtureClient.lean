import SquareIce.Probability.DeepCellFullCellPhaseMixture

set_option warningAsError true
set_option autoImplicit false

/-!
# Actual scalable client of the full-cell phase mixture

The full law used here contains every residual in `Fin M × Fin M`, not just
its deep image. The proof uses both terms of the full-cell estimate: the
weighted good-phase error and the excluded mass.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Client

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy
open SquareIce.RaySpinka.TranslatedLocalMixing
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase
open SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell

noncomputable section

/-- The full cell residual carrier has exactly `M²` phases. -/
theorem fullCellResidual_card (M : ℕ) :
    Fintype.card (FullCellResidual M) = M ^ 2 := by
  simp [FullCellResidual, pow_two]

/-- The deep residual carrier has exactly `(M-2*n-1)²` phases. -/
theorem fixedCellResidual_card (M n : ℕ) :
    Fintype.card (FixedCellResidual M n) = (M - 2 * n - 1) ^ 2 := by
  simp [FixedCellResidual, pow_two]

/-- The full normalized law at the established explicit wide-cell scales. -/
noncomputable def scaledFullCellPhaseMixture (N k : ℕ) (i j : Fin 2) :
    ProbabilityMeasure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3) :=
  fullCellPhaseMixture (phaseMixtureScale k) N (2 * k) (phaseMixtureScale_deep k) i j

lemma scaledFullCellPhaseMixture_def (N k : ℕ) (i j : Fin 2) :
    scaledFullCellPhaseMixture N k i j =
      fullCellPhaseMixture (phaseMixtureScale k) N (2 * k)
        (phaseMixtureScale_deep k) i j := rfl

/-- Along the explicit scales, the width ratio really diverges, while the
local-mixing separation is `2*k-k=k`. -/
theorem tendsto_phaseMixtureScale_widthRatio :
    Tendsto (fun k : ℕ => (phaseMixtureScale k : ℝ) / ((2 * k : ℕ) : ℝ))
      atTop atTop := by
  apply Filter.tendsto_atTop_mono' atTop _ <|
    Filter.Tendsto.atTop_div_const (r := (2 : ℝ)) (by norm_num)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hkpos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 2 * k by omega)
  apply (div_le_div_iff₀ (by norm_num) hkpos).2
  dsimp [phaseMixtureScale]
  push_cast
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]

/-- The excluded-mass correction tends to zero along the same scales. -/
theorem tendsto_one_sub_fixedCellResidualDensity_scalable :
    Tendsto (fun k : ℕ => 1 - fixedCellResidualDensity (phaseMixtureScale k) (2 * k))
      atTop (𝓝 0) := by
  have hone : Tendsto (fun _k : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using hone.sub tendsto_fixedCellResidualDensity_scalable

/-- The scaled full-cell law converges eventwise to the corresponding marginal
of an actual supplied large-diamond limit. -/
theorem tendsto_scaledFullCellPhaseMixture_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (N : ℕ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    Tendsto (fun k : ℕ => (scaledFullCellPhaseMixture N k i j : Measure
      (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
      atTop (𝓝 ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun k => dist_nonneg))
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N] with k hk hNk
    have h := fullCellPhaseMixture_dist_largeDiamondLimit_real S
      (M := phaseMixtureScale k) (N := N) (n := 2 * k) (k := k)
      (by omega) hNk (by omega) (phaseMixtureScale_deep k) a₀ hπ i j E hE
    simpa only [scaledFullCellPhaseMixture_def, show 2 * k - k = k by omega] using h
  · have hdensity := tendsto_fixedCellResidualDensity_scalable
    have hrate : Tendsto (fun k : ℕ => (((N + 1) ^ 2 : ℕ) : ℝ) * ρ k)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        S.rate.tendsto_zero.const_mul (((N + 1) ^ 2 : ℕ) : ℝ)
    have hweighted : Tendsto (fun k : ℕ =>
        fixedCellResidualDensity (phaseMixtureScale k) (2 * k) *
          ((((N + 1) ^ 2 : ℕ) : ℝ) * ρ k)) atTop (𝓝 0) := by
      simpa only [one_mul, zero_mul] using hdensity.mul hrate
    simpa only [add_zero] using
      hweighted.add tendsto_one_sub_fixedCellResidualDensity_scalable

/-- Finite local mixing supplies both the common target and convergence of the
actual scaled full-residual phase law on every fixed signed event. -/
theorem exists_scaledFullCellPhaseMixture_tendsto {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (N : ℕ) (a₀ : ZMod 3) (i j : Fin 2)
    (E : Set (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    ∃ π : ProbabilityMeasure (Lattice → ZMod 3),
      Tendsto (fun k : ℕ => (scaledFullCellPhaseMixture N k i j : Measure
        (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ)) → ZMod 3)).real E)
        atTop (𝓝 ((π : Measure (Lattice → ZMod 3)).real
          (cylinder (signedBox N (cellSign (i.val : ℤ)) (cellSign (j.val : ℤ))) E))) := by
  obtain ⟨π, hπ⟩ := exists_largeDiamond_paddedLimit S a₀
  exact ⟨π, tendsto_scaledFullCellPhaseMixture_real S N a₀ hπ i j E hE⟩

/-- A concrete full-cell comparison on the actual `(1,1)` reflected cell.
Exactly `169/676=1/4` of its `26²` residual phases are deep; the remaining
mass is retained as the explicit `3/4` correction rather than discarded. -/
theorem oddCell_full_comparison_26_6 {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) (a₀ : ZMod 3)
    {π : ProbabilityMeasure (Lattice → ZMod 3)}
    (hπ : Tendsto (fun L => (largeDiamondField L).paddedLaw a₀) atTop (𝓝 π))
    (E : Set (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ))
      (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((fullCellPhaseMixture 26 2 6 (by norm_num) 1 1 : Measure
      (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ))
        (cellSign ((1 : Fin 2).val : ℤ)) → ZMod 3)).real E)
      ((π : Measure (Lattice → ZMod 3)).real
        (cylinder (signedBox 2 (cellSign ((1 : Fin 2).val : ℤ))
          (cellSign ((1 : Fin 2).val : ℤ))) E)) ≤
      (1 / 4 : ℝ) * (9 * ρ 3) + (1 - (1 / 4 : ℝ)) := by
  have h := fullCellPhaseMixture_dist_largeDiamondLimit_real S
    (M := 26) (N := 2) (n := 6) (k := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) a₀ hπ 1 1 E hE
  norm_num [fixedCellResidualDensity] at h ⊢
  exact h

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Client
