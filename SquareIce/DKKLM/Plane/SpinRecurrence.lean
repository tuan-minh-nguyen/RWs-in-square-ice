import SquareIce.Probability.Estimates.EventRecurrence
import SquareIce.TorusLimit.CheckerboardDualOverwrite
import SquareIce.DKKLM.Plane.EvenSpinFiniteEnergy

set_option warningAsError true
set_option autoImplicit false

namespace SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior

open Filter MeasureTheory Set
open scoped Topology
open InfiniteVolume Client

/-- Any sequence of disjoint even-face sets of uniformly bounded size contains
arbitrarily late all-plus sets almost surely under the plane limit. -/
theorem ae_forall_exists_ge_planeAllPlus_of_tendsto_e8Sequence
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure PlaneSpinState}
    (hπ : Tendsto (e8Sequence ∘ φ) atTop (𝓝 π))
    (S : ℕ → Finset Lattice) (hS : ∀ n z, z ∈ S n → EvenFace z)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    {M : ℕ} (hcard : ∀ n, (S n).card ≤ M) :
    ∀ᵐ s ∂(π : Measure PlaneSpinState), ∀ start, ∃ n ≥ start, s ∈ planeAllPlusEvent (S n) := by
  let δ : ℝ := ((32 : ℝ) ^ M)⁻¹
  have hbase : (1 : ℝ) ≤ 32 := by norm_num
  have hδ : 0 < δ := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hbase) _)
  have hδ₁ : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hbase)
  change ∀ᵐ s ∂(π : Measure PlaneSpinState), ∀ start, ∃ n ≥ start,
    ∀ z ∈ S n, planeSpin s z = true
  refine SquareIce.EventRecurrence.ae_forall_exists_ge_spinPattern_of_disjoint_support
    planeSpin S (fun _ _ => true) hdis (fun n => (isClopen_planeAllPlusEvent (S n)).1.measurableSet)
    hδ hδ₁ ?_
  intro n J hJ disjoint F
  have hevenJ (z : Lattice) (hz : z ∈ J) : EvenFace z := by
    obtain ⟨i, _, hi⟩ := hJ z hz
    exact hS i z hi
  change δ * (π : Measure PlaneSpinState).real (planePatternEvent J F) ≤
    (π : Measure PlaneSpinState).real (planePatternEvent J F ∩ planeAllPlusEvent (S n))
  rw [planeAllPlusEvent_eq_cell]
  have hpow : δ ≤ ((32 : ℝ) ^ (S n).card)⁻¹ := by
    simpa only [δ, one_div] using one_div_le_one_div_of_le
      (pow_pos (zero_lt_one.trans_le hbase) _) (pow_le_pow_right₀ hbase (hcard n))
  exact (mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans
    (inv_pow_mul_le_planePatternCell_of_tendsto_e8Sequence
      hφ hπ J (S n) hevenJ (hS n) disjoint F (fun _ => true))

/-- Arbitrarily large centred squares have positive even spins around all four
omitted dual corner cells. -/
theorem ae_forall_exists_ge_planeAllPlus_centeredCorners_of_tendsto_e8Sequence
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {π : ProbabilityMeasure PlaneSpinState}
    (hπ : Tendsto (e8Sequence ∘ φ) atTop (𝓝 π)) :
    ∀ᵐ s ∂(π : Measure PlaneSpinState), ∀ start : ℕ, ∃ n ≥ start,
      s ∈ planeAllPlusEvent (checkerboardCenteredCornerSupport (2 * ((n : ℤ) + 1))) := by
  refine ae_forall_exists_ge_planeAllPlus_of_tendsto_e8Sequence hφ hπ
    (fun n => checkerboardCenteredCornerSupport (2 * ((n : ℤ) + 1)))
    (fun _ _ hp => evenFace_of_mem_checkerboardCenteredCornerSupport hp) ?_
    (fun _ => card_checkerboardCenteredCornerSupport_le _)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_checkerboardCenteredCornerSupport_of_lt
      (r := 2 * ((i : ℤ) + 1)) (s := 2 * ((j : ℤ) + 1)) (by omega) (by omega)
  · exact (disjoint_checkerboardCenteredCornerSupport_of_lt
      (r := 2 * ((j : ℤ) + 1)) (s := 2 * ((i : ℤ) + 1)) (by omega) (by omega)).symm

end SquareIce.TorusLimit.DKKLMAuxiliary.PlaneExterior
