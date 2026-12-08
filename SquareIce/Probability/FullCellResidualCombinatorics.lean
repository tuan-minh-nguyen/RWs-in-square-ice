import SquareIce.Probability.DeepCellFullCellPhaseMixture

set_option warningAsError true
set_option autoImplicit false

/-!
# Exact finite geometry of the full-cell residual carrier

These lemmas independently identify the good image with the central square in
`Fin M × Fin M`, count its complement, and identify the residual density and
excluded total mass as exact finite-cardinal ratios.  They use no mixing input.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics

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

/-- Explicit enumeration of the selected-cell residual carrier by `Fin (M²)`. -/
def fullCellResidualEquiv (M : ℕ) : FullCellResidual M ≃ Fin (M ^ 2) := by
  simpa [FullCellResidual, pow_two] using (finProdFinEquiv (m := M) (n := M))

lemma fullCellResidual_card_geometry (M : ℕ) :
    Fintype.card (FullCellResidual M) = M ^ 2 := by
  simp [FullCellResidual, pow_two]

lemma fixedCellResidual_card_geometry (M n : ℕ) :
    Fintype.card (FixedCellResidual M n) = (M - 2 * n - 1) ^ 2 := by
  simp [FixedCellResidual, pow_two]

/-- The good phases are precisely the central square of side `M-2*n-1`.
The two discarded intervals on each axis therefore have total width `2*n+1`. -/
lemma mem_goodFullCellResidualFinset_iff (M n : ℕ) (hM : 2 * n + 2 ≤ M)
    (a : FullCellResidual M) :
    a ∈ goodFullCellResidualFinset M n hM ↔
      n + 1 ≤ a.1.val ∧ a.1.val < M - n ∧
        n + 1 ≤ a.2.val ∧ a.2.val < M - n := by
  classical
  constructor
  · intro ha
    rw [goodFullCellResidualFinset, Finset.mem_image] at ha
    obtain ⟨b, _hb, rfl⟩ := ha
    have h₁ := b.1.isLt
    have h₂ := b.2.isLt
    dsimp [deepResidualEmbedding]
    omega
  · rintro ⟨h₁lo, h₁hi, h₂lo, h₂hi⟩
    let b : FixedCellResidual M n :=
      (⟨a.1.val - (n + 1), by omega⟩,
        ⟨a.2.val - (n + 1), by omega⟩)
    rw [goodFullCellResidualFinset, Finset.mem_image]
    refine ⟨b, Finset.mem_univ _, ?_⟩
    apply Prod.ext <;> apply Fin.ext <;>
      dsimp [b, deepResidualEmbedding] <;> omega

lemma goodFullCellResidualFinset_card (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    (goodFullCellResidualFinset M n hM).card = (M - 2 * n - 1) ^ 2 := by
  classical
  rw [goodFullCellResidualFinset, Finset.card_image_of_injective _
    (deepResidualEmbedding_injective M n hM)]
  exact fixedCellResidual_card_geometry M n

/-- The literal finite complement of the deep residual image. -/
def excludedFullCellResidualFinset (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    Finset (FullCellResidual M) :=
  Finset.univ \ goodFullCellResidualFinset M n hM

lemma mem_excludedFullCellResidualFinset_iff (M n : ℕ) (hM : 2 * n + 2 ≤ M)
    (a : FullCellResidual M) :
    a ∈ excludedFullCellResidualFinset M n hM ↔
      a ∉ goodFullCellResidualFinset M n hM := by
  classical
  simp [excludedFullCellResidualFinset]

lemma excludedFullCellResidualFinset_card (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    (excludedFullCellResidualFinset M n hM).card =
      M ^ 2 - (M - 2 * n - 1) ^ 2 := by
  classical
  rw [excludedFullCellResidualFinset, Finset.card_univ_sdiff,
    goodFullCellResidualFinset_card, fullCellResidual_card_geometry]

/-- The existing real-valued density is exactly the good-image card ratio. -/
lemma fixedCellResidualDensity_eq_good_card_div (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    fixedCellResidualDensity M n =
      ((goodFullCellResidualFinset M n hM).card : ℝ) / ((M ^ 2 : ℕ) : ℝ) := by
  rw [goodFullCellResidualFinset_card, fixedCellResidualDensity]

/-- Hence the excluded mass is exactly the complement-cardinal ratio. -/
lemma one_sub_fixedCellResidualDensity_eq_excluded_card_div
    (M n : ℕ) (hM : 2 * n + 2 ≤ M) :
    1 - fixedCellResidualDensity M n =
      ((excludedFullCellResidualFinset M n hM).card : ℝ) / ((M ^ 2 : ℕ) : ℝ) := by
  have hle : (M - 2 * n - 1) ^ 2 ≤ M ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hden : ((M ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have hMpos : 0 < M := by omega
    exact_mod_cast (show M ^ 2 ≠ 0 by positivity)
  rw [fixedCellResidualDensity, excludedFullCellResidualFinset_card,
    Nat.cast_sub hle]
  field_simp

/-- Direct finite-sum computation of the total excluded contribution: every
excluded normalized phase law contributes exactly one to the `univ` sum. -/
theorem excludedCellPhaseContribution_univ_eq_excluded_card_div
    (M N n : ℕ) (hM : 2 * n + 2 ≤ M) (i j : Fin 2) :
    excludedCellPhaseContribution M N n hM i j Set.univ =
      ((excludedFullCellResidualFinset M n hM).card : ℝ) / ((M ^ 2 : ℕ) : ℝ) := by
  classical
  have hfilter : excludedFullCellResidualFinset M n hM =
      Finset.univ.filter (fun a : FullCellResidual M =>
        a ∉ goodFullCellResidualFinset M n hM) := by
    ext a
    simp [excludedFullCellResidualFinset]
  have hsum : (∑ a : FullCellResidual M,
      if a ∉ goodFullCellResidualFinset M n hM then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun a : FullCellResidual M =>
        a ∉ goodFullCellResidualFinset M n hM)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [hfilter]
  simp [excludedCellPhaseContribution, Measure.real_def, div_eq_mul_inv, mul_comm,
    show M ≠ 0 by omega]
  simpa only [ite_not] using hsum

/-- Each axis phase retains its integer code in `ZMod (2*M)`, so residuals do
not collapse to duplicate vertices. -/
lemma fullCellAxisPhase_val (M : ℕ) (i : Fin 2) (a : Fin M) :
    (fullCellAxisPhase M i a).val = i.val * M + a.val := by
  unfold fullCellAxisPhase
  simp only [← Nat.cast_mul, ← Nat.cast_add]
  apply ZMod.val_natCast_of_lt
  have hi : i.val * M ≤ M := by
    calc
      i.val * M ≤ 1 * M := Nat.mul_le_mul_right M (by omega)
      _ = M := one_mul M
  have ha := a.isLt
  omega

lemma fullCellPhaseCandidate_injective (M : ℕ) (i j : Fin 2) :
    Function.Injective (fullCellPhaseCandidate M i j) := by
  intro a b hab
  have hx := congrArg (fun p : Vertex (2 * M) => p.1.val) hab
  have hy := congrArg (fun p : Vertex (2 * M) => p.2.val) hab
  change (fullCellAxisPhase M i a.1).val = (fullCellAxisPhase M i b.1).val at hx
  change (fullCellAxisPhase M j a.2).val = (fullCellAxisPhase M j b.2).val at hy
  rw [fullCellAxisPhase_val M, fullCellAxisPhase_val M] at hx
  rw [fullCellAxisPhase_val M, fullCellAxisPhase_val M] at hy
  exact Prod.ext (Fin.ext (Nat.add_left_cancel hx)) (Fin.ext (Nat.add_left_cancel hy))

end

end SquareIce.RaySpinka.TranslatedLocalMixing.DeepPhase.FullCell.Combinatorics
