import SquareIce.BetheAnsatz.RealBetheRoots
import SquareIce.SixVertex.Bethe.FiniteRoots

set_option autoImplicit false
set_option warningAsError true

/-!
We identify the real momentum in the finite Bethe-vector construction with
the normalized square-ice phase. The variables differ by a factor of two.
Source: arXiv:2012.11675v2, Appendix A.1, and evgobmm/asm-limit-shape,
commit f21b45c8cce49f0710ca18be35f2a0efac2f9320.
-/

open Real Set
open scoped BigOperators

namespace SquareIce.SixVertexBethe
noncomputable section

theorem realMomentum_eq_iceBethePhase (x : ℝ) :
    ASM.Paper.Bethe.realMomentum (π / 3) (2 * x) = 2 * π * iceBethePhase x := by
  let f := fun y : ℝ => ASM.Paper.Bethe.realMomentum (π / 3) (2 * y) -
    2 * π * iceBethePhase y
  have hd (y : ℝ) : HasDerivAt f 0 y := by
    have h₁ := (ASM.Paper.Bethe.realMomentum_derivative
      (by rw [abs_of_pos (by positivity : (0 : ℝ) < π / 3)]; linarith [pi_pos])
      (2 * y)).comp y ((hasDerivAt_id y).const_mul 2)
    have h₂ := (hasDerivAt_iceBethePhase y).const_mul (2 * π)
    convert! h₁.sub h₂ using 1
    rw [sin_pi_div_three,cos_pi_div_three,iceBetheWeight]
    field_simp
    ring
  have he := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  exact sub_eq_zero.mp (by
    simpa [f,ASM.Paper.Bethe.realMomentum_zero,iceBethePhase_zero] using he)

theorem iceBetheRoots_realEquations {N n : ℕ} (hN : 0 < N) {x : Fin n → ℝ}
    (hx : IceBetheRoots N n x) :
    ASM.Paper.Bethe.RealEquations (π / 3) (N : ℝ) (fun i => 2 * x i) := by
  intro i
  simp only [ASM.Paper.Bethe.realCount,show π - 2 * (π / 3) = π / 3 by ring,
    show ∀ j, 2 * x i - 2 * x j = 2 * (x i - x j) by intro j; ring,
    realMomentum_eq_iceBethePhase]
  have hn : (N : ℝ) ≠ 0 := by positivity
  have hh := hx i
  unfold ASM.Paper.Bethe.centered
  rw [← Finset.mul_sum]
  field_simp at hh ⊢
  nlinarith [hh]

end
end SquareIce.SixVertexBethe
