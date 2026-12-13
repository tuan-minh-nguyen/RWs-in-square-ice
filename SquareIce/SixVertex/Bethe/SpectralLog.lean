import SquareIce.SixVertex.Bethe.Spectral
import SquareIce.SixVertex.Bethe.LogIntegral

set_option autoImplicit false
set_option warningAsError true

/-!
# Exact logarithmic spectral formula at square ice

For even sectors, we prove the exact logarithmic formula for the dominant
eigenvalue of the existing row transfer matrix. We then compare this
spectral expression with the constructed continuum integral.
Source: arXiv:2012.11675v2, (14), (22), and Appendix A.1.
-/

open MeasureTheory Real Set ASM.Paper.Bethe ASM.Paper.Ice
open SquareIce.Environment.Torus.SixVertexRowTrace
open scoped BigOperators ComplexConjugate

namespace SquareIce.SixVertexBethe
noncomputable section

private theorem anisotropy_ice : anisotropy (π/3) = (1/2 : ℂ) + (Real.sqrt 3/2 : ℝ)*Complex.I := by
  rw [anisotropy,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    cos_pi_div_three,sin_pi_div_three]
  push_cast
  rfl

private theorem scatter_ice {x : ℝ} (hx : x≠0) :
    scatter (anisotropy (π/3)) false (rapidity (π/3) (2*x)) (spectral (π/3)) =
      (1/2 : ℂ)+(Real.sqrt 3/2*(Real.cosh x/Real.sinh x) : ℝ)*Complex.I := by
  have hs : Real.sinh x≠0 := by simpa using hx
  have he : Real.exp (2*x)-1≠0 := sub_ne_zero.mpr (by
    intro h
    have hh : 2*x=0 := Real.exp_injective (h.trans Real.exp_zero.symm)
    exact hx (by linarith))
  have hq := anisotropy_conj (π/3)
  have hr : (Real.exp (2*x)+1)/(Real.exp (2*x)-1) = Real.cosh x/Real.sinh x := by
    rw [Real.cosh_eq,Real.sinh_eq,Real.exp_neg,show 2*x=x+x by ring,Real.exp_add]
    field_simp
  have hec : Complex.exp (2*(x:ℂ)) = (Real.exp (2*x):ℂ) := by
    rw [show (2:ℂ)*(x:ℂ)=((2*x:ℝ):ℂ) by push_cast; rfl,Complex.ofReal_exp]
  rw [scatter_form]
  simp only [Bool.false_eq_true,ite_false]
  rw [←hq]
  simp only [anisotropy_ice,hec,map_add,map_mul,map_div₀,map_one,map_ofNat,
    Complex.conj_ofReal,Complex.conj_I]
  rw [←hr]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  have he' : (Real.exp (2*x):ℂ)-1≠0 := by exact_mod_cast he
  field_simp [he']
  ring

private theorem scatter_ice_log {x : ℝ} (hx : x≠0) :
    Real.log ‖scatter (anisotropy (π/3)) false (rapidity (π/3) (2*x)) (spectral (π/3))‖ =
      iceBetheLogWeight x := by
  have hs : Real.sinh x≠0 := by simpa using hx
  have he : ‖scatter (anisotropy (π/3)) false (rapidity (π/3) (2*x)) (spectral (π/3))‖^2 =
      1+(3/4)/Real.sinh x^2 := by
    rw [scatter_ice hx,Complex.sq_norm]
    rw [show (1/2 : ℂ)=((1/2 : ℝ):ℂ) by norm_num,Complex.normSq_add_mul_I]
    have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    field_simp [hs]
    nlinarith [Real.cosh_sq_sub_sinh_sq x,
      congrArg (fun t : ℝ => t*Real.cosh x^2) hsq]
  rw [iceBetheLogWeight,←he,Real.log_pow]
  ring

private theorem scatter_conj_real (γ x : ℝ) :
    conj (scatter (anisotropy γ) false (rapidity γ (x : ℂ)) (spectral γ)) =
      scatter (anisotropy γ) true (rapidity γ (x : ℂ)) (spectral γ) := by
  simp [scatter_form,←Complex.exp_conj,anisotropy_conj]

private theorem scatter_ice_ne_zero {x : ℝ} (hx : x ≠ 0) :
    scatter (anisotropy (π/3)) false (rapidity (π/3) (2*x)) (spectral (π/3)) ≠ 0 := by
  intro hh
  rw [scatter_ice hx] at hh
  have hre : ((1/2 : ℂ)+(Real.sqrt 3/2*(Real.cosh x/Real.sinh x) : ℝ)*Complex.I).re = (1/2:ℝ) := by
    rw [show (1/2 : ℂ)=((1/2 : ℝ):ℂ) by norm_num]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  have h := (congrArg Complex.re hh)
  rw [hre,Complex.zero_re] at h
  norm_num at h

private theorem iceBetheRoots_eigenvalue_norm {N n : ℕ} (hN : 0 < N) (hnN : 2*n ≤ N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    iceBetheEigenvalue x = 2*∏ i, ‖scatter (anisotropy (π/3)) false
      (rapidity (π/3) ((2*x i : ℝ):ℂ)) (spectral (π/3))‖ := by
  let z (i : Fin n) : ℂ := ((2*x i : ℝ) : ℂ)
  let P := ∏ i, scatter (anisotropy (π/3)) false (rapidity (π/3) (z i)) (spectral (π/3))
  have hsym (i : Fin n) : z i.rev = -conj (z i) := by
    simp [z,iceBetheRoots_symmetric hN hx i,map_ofNat]
  have hP : conj P = P := by
    dsimp only [P]
    simp only [map_prod,←scatter_mirror,←hsym]
    exact Equiv.prod_comp Fin.revPerm (fun i : Fin n =>
      scatter (anisotropy (π/3)) false (rapidity (π/3) (z i)) (spectral (π/3)))
  have htrue : (∏ i, scatter (anisotropy (π/3)) true (rapidity (π/3) (z i)) (spectral (π/3))) = P := by
    simp_rw [z,←scatter_conj_real]
    rw [←map_prod]
    exact hP
  have he : (iceBetheEigenvalue x : ℂ) = 2*P := by
    change ((eigenvalue (π/3) 1 z).re : ℂ) = _
    have hh : ((eigenvalue (π/3) 1 z).re : ℂ)=eigenvalue (π/3) 1 z := by
      simpa only [Complex.ofReal_one] using eigenvalue_real (π/3) 1 hsym
    rw [hh]
    rw [eigenvalue,htrue,one_mul]
    change P+P = 2*P
    ring
  have hpos : 0 ≤ iceBetheEigenvalue x := (by norm_num : (0:ℝ)≤2).trans
    (iceBetheEigenvalue_ge_two hN hnN heven hx)
  have hn : iceBetheEigenvalue x = 2*∏ i, ‖scatter (anisotropy (π/3)) false
      (rapidity (π/3) (z i)) (spectral (π/3))‖ := by
    have hh := congrArg norm he
    simpa [Complex.norm_real,Real.norm_of_nonneg hpos,norm_mul,P,Complex.norm_prod] using hh
  exact hn

theorem iceBetheRoots_log_eigenvalue {N n : ℕ} (hN : 0 < N) (hnN : 2*n ≤ N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x) :
    Real.log (iceBetheEigenvalue x) = Real.log 2 + ∑ i, iceBetheLogWeight (x i) := by
  have hne (i : Fin n) : ‖scatter (anisotropy (π/3)) false
      (rapidity (π/3) ((2*x i : ℝ):ℂ)) (spectral (π/3))‖ ≠ 0 := by
    apply norm_ne_zero_iff.mpr
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
      scatter_ice_ne_zero (iceBetheRoots_ne_zero_of_even hN hx heven i)
  rw [iceBetheRoots_eigenvalue_norm hN hnN heven hx,
    Real.log_mul (by norm_num) (Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)),
    Real.log_prod (fun i _ => hne i)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using
    scatter_ice_log (iceBetheRoots_ne_zero_of_even hN hx heven i)

theorem iceBetheRoots_log_spectralRadius {N n : ℕ} (hN : 0 < N) (hnN : 2*n ≤ N)
    (heven : Even n) {x : Fin n → ℝ} (hx : IceBetheRoots N n x)
    [Nonempty (RowSector N n)] :
    Real.log (sectorSpectralRadius N n 1) = Real.log 2 + ∑ i, iceBetheLogWeight (x i) := by
  rw [iceBetheRoots_spectralRadius hN hnN heven hx]
  exact iceBetheRoots_log_eigenvalue hN hnN heven hx

theorem exists_iceBetheRoots_spectral_logIntegral {N n : ℕ}
    (hN : 0 < N) (hnN : 2*n ≤ N) (heven : Even n) :
    letI : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
    ∃ (x : Fin n → ℝ) (s : Set ℝ), IceBetheRoots N n x ∧
      (s = univ ∨ ∃ q : ℝ, 0 ≤ q ∧ s = Icc (-q) q) ∧
      iceBetheMass s = (n : ℝ)/N ∧
      |Real.log (sectorSpectralRadius N n 1)/(N : ℝ) - Real.log 2/(N : ℝ) -
        (∫ y in s, (iceBetheDensity s y).toReal * iceBetheLogWeight y)| ≤
          iceBetheLogIntegralError N := by
  let : Nonempty (RowSector N n) := rowSector_nonempty (by omega)
  obtain ⟨x,s,hx,hshape,hm,hbound⟩ := exists_iceBetheRoots_log_integral hN hnN
  refine ⟨x,s,hx,hshape,hm,?_⟩
  rw [iceBetheRoots_log_spectralRadius hN hnN heven hx]
  convert! hbound using 1
  congr 1
  ring

end
end SquareIce.SixVertexBethe
