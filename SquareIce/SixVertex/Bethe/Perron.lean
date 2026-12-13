import SquareIce.SixVertex.Bethe.FiniteRoots
import SquareIce.BetheAnsatz.BetheFamily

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

/-!
We prove the existence of a positive eigenvector for the periodic square-ice
row matrix using the actual finite Bethe roots. We include half filling.
The algebraic Bethe-vector and analytic continuation proofs are adapted in
`SquareIce.BetheAnsatz` from evgobmm/asm-limit-shape at immutable commit
f21b45c8cce49f0710ca18be35f2a0efac2f9320 (Apache-2.0).
We identify its real equations with our constructed roots above. We compare the two row matrices
in `SquareIce.SixVertex.Bethe.TransferBridge`.
-/

open Real Set ASM.Paper.Bethe ASM.Paper.Ice
open scoped BigOperators Topology

def iceBetheEigenvalue {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (eigenvalue (π/3) 1 (fun i => ((2*x i : ℝ) : ℂ))).re

theorem iceBetheRoots_positive {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    ASM.Paper.Perron.Positive (sectorMatrix 1 1 N n) (iceBetheEigenvalue x) := by
  let ys := List.replicate N (1 : ℂ)
  have hy : ∀ y∈ys,y=1 := by simp [ys]
  have hl : ys.length=N := by simp [ys]
  let U := Set.range (fun t : ℝ => ((t,0) : ℝ × ℝ))
  have hU : IsPreconnected U := isPreconnected_range (by fun_prop)
  have had (p : ℝ × ℝ) (hp : p∈U) : inDomain n N p := by
    obtain ⟨t,rfl⟩ := hp
    exact real_admissible (angle_bounds t).1 (angle_bounds t).2 hN hnN
  have h := perron_connected ys hy heven (hl ▸ hN) (hl ▸ hnN) hU
    (show (0,0)∈U from ⟨0,rfl⟩) (by simpa only [hl] using had)
    (π,0) (show (π,0)∈U from ⟨π,rfl⟩)
  have heq : roots n N (π/3) 0 = fun i => ((2*x i : ℝ) : ℂ) :=
    roots_eq le_rfl (by linarith [pi_pos]) hN (by simp [tube,pi_pos])
      (real_additive hN (iceBetheRoots_realEquations hN hx))
  dsimp only [familyMatrix,familyValue,family] at h
  simp only [hl,angle_pi,ASM.Paper.alpha,heq,turn,cos_pi_div_three,
    twistValue,mul_zero,Real.exp_zero,Complex.ofReal_one] at h
  norm_num only at h
  rw [hl] at h
  exact h

theorem exists_iceBetheRoots_positive {N n : ℕ} (hN : 0<N) (hnN : 2*n≤N)
    (heven : Even n) : ∃ x : Fin n → ℝ, IceBetheRoots N n x ∧
      ASM.Paper.Perron.Positive (sectorMatrix 1 1 N n) (iceBetheEigenvalue x) := by
  obtain ⟨x,hx⟩ := exists_iceBetheRoots hN hnN
  exact ⟨x,hx,iceBetheRoots_positive hN hnN heven hx⟩

end
end SquareIce.SixVertexBethe
