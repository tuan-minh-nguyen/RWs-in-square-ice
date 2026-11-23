/-
Small-mass interpolation for the actual square-ice massive response.

This formalizes the deterministic paragraph following `celmass2` in
`attachments/autoformalise-the-lean-code-rnuv/main.tex`.  The remaining cell
input is kept explicitly as two-sided logarithmic bounds at the ladder masses.
No shell-law independence, Gaussian model, or probabilistic recurrence is
assumed.  The proof uses the already verified genuine Schur/mass comparison of
`StationaryModel.massiveResponse`; the source paper's mass is `2 * lambda` in
this normalization.

Source correspondence and inspection notes (not imported code):
* main.tex, proof of thm:main immediately after Proposition celmass2:
  "choose the first k with m_k <= m" and compare both responses.
* SuperdiffusionCLT, commit 86a3370af08834e804bbb307b6f10e9157036dbe,
  Section5/Thresholds/IterationTelescope.lean (first-crossing/telescoping
  technique), Section5/Root/SharpFromRecurrence.lean (recurrence gate), and
  Section5/Response/EnergyComparison.lean with
  Section3/Setup/WholeSpaceEnergy.lean (energy-comparison inputs).  Those
  response files are pinned to Lean 4.35 and their ShellSeq/J1--J5 laws are not
  applicable to square ice, so no declaration from them is ported or claimed.
  The proof below is an original Lean 4.33.1 formalization of the square-ice
  interpolation step, not an adaptation of upstream proof text.
-/
import SquareIce.Probability.FullPlaneTauberianAssembly

open scoped BigOperators Topology
open Filter Set

namespace SquareIce.FullPlaneWalk

open InfiniteVolume
open InfiniteVolume.StationaryModel

noncomputable section

/-- The actual trace whose small-mass bounds are the remaining response gate. -/
def massiveResponseTrace (D : StationaryModel) {lambda : ℝ}
    (hlambda : 0 < lambda) : ℝ :=
  2 + ∑ i : Axis, D.massiveResponse hlambda (D.phi i)

/-- First-crossing bracket used in the proof following `celmass2`.

Only positivity, convergence to zero, and a uniform lower bound on successive
ratios are needed.  In particular, monotonicity is not an extra hypothesis:
minimality of the first crossing supplies the reverse inequality. -/
theorem exists_mass_ladder_bracket {m : ℕ → ℝ} (N : ℕ) {rho lambda : ℝ}
    (hm : ∀ n, 0 < m n) (hrho1 : rho ≤ 1)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0)) (hlambda : 0 < lambda)
    (hlambdaN : lambda ≤ m N) :
    ∃ a b : ℕ, N ≤ a ∧ N ≤ b ∧ lambda ≤ m a ∧ m b ≤ lambda ∧
      rho * m a ≤ m b := by
  classical
  have hev : ∀ᶠ n in atTop, m n < lambda :=
    hzero.eventually_lt_const hlambda
  obtain ⟨n, hnN, hnl⟩ := ((eventually_ge_atTop N).and hev).exists
  have hex : ∃ j, m (N + j) ≤ lambda := by
    refine ⟨n - N, ?_⟩
    rw [Nat.add_sub_of_le hnN]
    exact hnl.le
  by_cases hk0 : Nat.find hex = 0
  · have hspec := Nat.find_spec hex
    rw [hk0] at hspec
    simp only [Nat.add_zero] at hspec
    have heq : lambda = m N := le_antisymm hlambdaN hspec
    subst lambda
    refine ⟨N, N, le_rfl, le_rfl, le_rfl, hspec, ?_⟩
    calc
      rho * m N ≤ 1 * m N := mul_le_mul_of_nonneg_right hrho1 (hm N).le
      _ = m N := one_mul _
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hspec := Nat.find_spec hex
    rw [hj] at hspec
    have hmin : ¬m (N + j) ≤ lambda := by
      apply Nat.find_min hex
      omega
    refine ⟨N + j, N + (j + 1), by omega, by omega,
      (lt_of_not_ge hmin).le, hspec, ?_⟩
    have hr := hratio (N + j)
    simpa only [Nat.add_assoc] using hr

/-- All four scalar comparisons between the traces at two masses with bounded
ratio.  This is the trace form of the nonreversible Schur-energy comparison;
no monotonicity in mass is asserted. -/
theorem massiveResponseTrace_mass_sandwich (D : StationaryModel)
    {rho lambda mu : ℝ} (hlambda : 0 < lambda) (hrho : 0 < rho)
    (hrho1 : rho ≤ 1) (hmass_lower : rho * lambda ≤ mu)
    (hmass_upper : mu ≤ lambda) :
    let hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
    rho * massiveResponseTrace D hmu ≤ massiveResponseTrace D hlambda ∧
      massiveResponseTrace D hlambda ≤
        rho⁻¹ * massiveResponseTrace D hmu ∧
      rho * massiveResponseTrace D hlambda ≤ massiveResponseTrace D hmu ∧
      massiveResponseTrace D hmu ≤
        rho⁻¹ * massiveResponseTrace D hlambda := by
  have hmu : 0 < mu := lt_of_lt_of_le (mul_pos hrho hlambda) hmass_lower
  dsimp only
  let Rlambda : Axis → ℝ := fun i => D.massiveResponse hlambda (D.phi i)
  let Rmu : Axis → ℝ := fun i => D.massiveResponse hmu (D.phi i)
  have hcmp (i : Axis) :
      Rmu i ≤ rho⁻¹ * Rlambda i ∧ Rlambda i ≤ rho⁻¹ * Rmu i := by
    exact D.massiveResponse_mass_comparison hlambda hrho hrho1
      hmass_lower hmass_upper (D.phi i)
  have hmul_mu (i : Axis) : rho * Rmu i ≤ Rlambda i := by
    calc
      rho * Rmu i ≤ rho * (rho⁻¹ * Rlambda i) :=
        mul_le_mul_of_nonneg_left (hcmp i).1 hrho.le
      _ = Rlambda i := by field_simp [ne_of_gt hrho]
  have hmul_lambda (i : Axis) : rho * Rlambda i ≤ Rmu i := by
    calc
      rho * Rlambda i ≤ rho * (rho⁻¹ * Rmu i) :=
        mul_le_mul_of_nonneg_left (hcmp i).2 hrho.le
      _ = Rmu i := by field_simp [ne_of_gt hrho]
  have hs1 : rho * ∑ i, Rmu i ≤ ∑ i, Rlambda i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hmul_mu i
  have hs2 : (∑ i, Rlambda i) ≤ rho⁻¹ * ∑ i, Rmu i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcmp i).2
  have hs3 : rho * ∑ i, Rlambda i ≤ ∑ i, Rmu i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hmul_lambda i
  have hs4 : (∑ i, Rmu i) ≤ rho⁻¹ * ∑ i, Rlambda i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (hcmp i).1
  have hrhoinv : 1 ≤ rho⁻¹ := (one_le_inv₀ hrho).2 hrho1
  change rho * (2 + ∑ i, Rmu i) ≤ 2 + ∑ i, Rlambda i ∧
    2 + ∑ i, Rlambda i ≤ rho⁻¹ * (2 + ∑ i, Rmu i) ∧
    rho * (2 + ∑ i, Rlambda i) ≤ 2 + ∑ i, Rmu i ∧
    2 + ∑ i, Rmu i ≤ rho⁻¹ * (2 + ∑ i, Rlambda i)
  constructor <;> [skip; skip]
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- The lower logarithm uses the smaller bracketing mass and the upper one the
larger mass.  Consequently no additive logarithmic loss has to be absorbed. -/
theorem mass_ladder_log_bounds {m : ℕ → ℝ} {a b : ℕ} {lambda : ℝ}
    (hm : ∀ n, 0 < m n) (hlambda : 0 < lambda)
    (hlambdaa : lambda ≤ m a) (hblambda : m b ≤ lambda) :
    Real.sqrt (Real.log lambda⁻¹) ≤
        Real.sqrt (Real.log (m b)⁻¹) ∧
      Real.sqrt (Real.log (m a)⁻¹) ≤
        Real.sqrt (Real.log lambda⁻¹) := by
  have hinv_b : lambda⁻¹ ≤ (m b)⁻¹ := inv_anti₀ (hm b) hblambda
  have hinv_a : (m a)⁻¹ ≤ lambda⁻¹ := inv_anti₀ hlambda hlambdaa
  constructor
  · exact Real.sqrt_le_sqrt
      (Real.log_le_log (inv_pos.mpr hlambda) hinv_b)
  · exact Real.sqrt_le_sqrt
      (Real.log_le_log (inv_pos.mpr (hm a)) hinv_a)

/-- **Small-mass sequence gate.**  Two-sided logarithmic trace bounds at a
positive null ladder with bounded successive ratios imply the literal
`SmallMassMassiveResponseLogBounds` at every sufficiently small mass.

The hypotheses `hdisc` are exactly the remaining triadic-cell/celres input,
already summed over the two axes.  Nothing about DKKLM, independent shells, or
Gaussian randomness is assumed here. -/
theorem smallMassMassiveResponseLogBounds_of_sequence
    (D : StationaryModel) (m : ℕ → ℝ) (N : ℕ) {c C rho : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hrho : 0 < rho) (hrho1 : rho ≤ 1)
    (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0))
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤
          massiveResponseTrace D (hm n) ∧
        massiveResponseTrace D (hm n) ≤
          C * Real.sqrt (Real.log (m n)⁻¹)) :
    ∃ K lambda0 : ℝ, 1 < K ∧ 0 < lambda0 ∧
      SmallMassMassiveResponseLogBounds D K lambda0 := by
  let K : ℝ := max 2 (max (rho * c)⁻¹ (rho⁻¹ * C))
  have hrhoc : 0 < rho * c := mul_pos hrho hc
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hKlow_inv : K⁻¹ ≤ rho * c := by
    have hle : (rho * c)⁻¹ ≤ K :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hi := (inv_le_inv₀ hK0 (inv_pos.mpr hrhoc)).2 hle
    simpa only [inv_inv] using hi
  have hKhigh : rho⁻¹ * C ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, m N, hK1, hm N, ?_⟩
  intro lambda hlambda hlambdaN
  obtain ⟨a, b, haN, hbN, hlambdaa, hblambda, hrhoab⟩ :=
    exists_mass_ladder_bracket N hm hrho1 hratio hzero hlambda hlambdaN
  have hrholambda_b : rho * lambda ≤ m b :=
    (mul_le_mul_of_nonneg_left hlambdaa hrho.le).trans hrhoab
  have hrhoa_lambda : rho * m a ≤ lambda := hrhoab.trans hblambda
  have hsmall := massiveResponseTrace_mass_sandwich D hlambda hrho hrho1
    hrholambda_b hblambda
  have hbig := massiveResponseTrace_mass_sandwich D (hm a) hrho hrho1
    hrhoa_lambda hlambdaa
  have hlog := mass_ladder_log_bounds hm hlambda hlambdaa hblambda
  have hdisc_a := hdisc a haN
  have hdisc_b := hdisc b hbN
  change K⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
      massiveResponseTrace D hlambda ∧
    massiveResponseTrace D hlambda ≤
      K * Real.sqrt (Real.log lambda⁻¹)
  constructor
  · calc
      K⁻¹ * Real.sqrt (Real.log lambda⁻¹) ≤
          (rho * c) * Real.sqrt (Real.log lambda⁻¹) :=
        mul_le_mul_of_nonneg_right hKlow_inv (Real.sqrt_nonneg _)
      _ ≤ (rho * c) * Real.sqrt (Real.log (m b)⁻¹) :=
        mul_le_mul_of_nonneg_left hlog.1 (mul_nonneg hrho.le hc.le)
      _ = rho * (c * Real.sqrt (Real.log (m b)⁻¹)) := by ring
      _ ≤ rho * massiveResponseTrace D (hm b) :=
        mul_le_mul_of_nonneg_left hdisc_b.1 hrho.le
      _ ≤ massiveResponseTrace D hlambda := hsmall.1
  · calc
      massiveResponseTrace D hlambda ≤
          rho⁻¹ * massiveResponseTrace D (hm a) := hbig.2.2.2
      _ ≤ rho⁻¹ * (C * Real.sqrt (Real.log (m a)⁻¹)) :=
        mul_le_mul_of_nonneg_left hdisc_a.2 (inv_nonneg.mpr hrho.le)
      _ = (rho⁻¹ * C) * Real.sqrt (Real.log (m a)⁻¹) := by ring
      _ ≤ (rho⁻¹ * C) * Real.sqrt (Real.log lambda⁻¹) :=
        mul_le_mul_of_nonneg_left hlog.2
          (mul_nonneg (inv_nonneg.mpr hrho.le) hC.le)
      _ ≤ K * Real.sqrt (Real.log lambda⁻¹) :=
        mul_le_mul_of_nonneg_right hKhigh (Real.sqrt_nonneg _)

/-- Assembled consequence with the actual full-plane moment.  This is still
conditional: `hbridge` is the named open path/Green--Kubo input and `hdisc` is
the open triadic-cell response estimate.  The interpolation itself introduces
no additional probabilistic assumption. -/
theorem mainMomentStatement_fullPlane_of_responseSequence
    (D : StationaryModel) (start : Lattice) (m : ℕ → ℝ) (N : ℕ)
    {c C rho : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hrho : 0 < rho) (hrho1 : rho ≤ 1) (hm : ∀ n, 0 < m n)
    (hratio : ∀ n, rho * m n ≤ m (n + 1))
    (hzero : Tendsto m atTop (𝓝 0))
    (hbridge : FullPlaneLaplaceGreenKuboIdentity D start)
    (hdisc : ∀ n, N ≤ n →
      c * Real.sqrt (Real.log (m n)⁻¹) ≤
          massiveResponseTrace D (hm n) ∧
        massiveResponseTrace D (hm n) ≤
          C * Real.sqrt (Real.log (m n)⁻¹)) :
    MainMomentStatement (fullPlaneAnnealedSecondMoment D start) := by
  obtain ⟨K, lambda0, hK, hlambda0, hresponse⟩ :=
    smallMassMassiveResponseLogBounds_of_sequence D m N hc hC hrho hrho1
      hm hratio hzero hdisc
  let lambda1 : ℝ := min lambda0 (1 / 2 : ℝ)
  have hlambda1 : 0 < lambda1 := lt_min hlambda0 (by norm_num)
  have hlambda1_half : lambda1 ≤ (1 / 2 : ℝ) := min_le_right _ _
  have hresponse1 : SmallMassMassiveResponseLogBounds D K lambda1 := by
    intro lambda hlambda hsmall
    exact hresponse lambda hlambda (hsmall.trans (min_le_left _ _))
  exact mainMomentStatement_fullPlane_of_massiveResponse D start hK
    hlambda1 hlambda1_half hbridge hresponse1

#print axioms exists_mass_ladder_bracket
#print axioms massiveResponseTrace_mass_sandwich
#print axioms mass_ladder_log_bounds
#print axioms smallMassMassiveResponseLogBounds_of_sequence
#print axioms mainMomentStatement_fullPlane_of_responseSequence

end
end SquareIce.FullPlaneWalk
