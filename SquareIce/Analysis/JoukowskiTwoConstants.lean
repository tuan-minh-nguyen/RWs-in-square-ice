/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# An elementary two-constants estimate through the Joukowski map

For `J(w) = c + L * (w + w⁻¹)`, the unit circle maps into the real slit
`[c - 2L, c + 2L]`.  Composing with `Complex.exp` turns a radial layer into a
vertical strip.  Mathlib's Hadamard three-lines theorem therefore gives a
two-constants estimate on the corresponding ellipse with its focal slit.

This is the concrete analytic mechanism used to return from a real positive
symmetric coefficient to a coefficient outside the estimated slit.  No general
subharmonic functions or slit Dirichlet problem are postulated here.
-/

open Set Function Metric Complex
open scoped Topology

namespace SquareIce.Analysis.JoukowskiTwoConstants

noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

/-- The real-centred Joukowski map. -/
def joukowski (c L : ℝ) (w : ℂ) : ℂ := (c : ℂ) + (L : ℂ) * (w + w⁻¹)

/-- The closed radial layer between the unit circle and radius `Q`. -/
def radialLayer (Q : ℝ) : Set ℂ := {w | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ Q}

/-- The image of `radialLayer Q` under the Joukowski map. -/
def joukowskiLayer (c L Q : ℝ) : Set ℂ := joukowski c L '' radialLayer Q

/-- The closed real focal slit of the unnormalised Joukowski map. -/
def focalSlit (c L : ℝ) : Set ℝ := Set.Icc (c - 2 * L) (c + 2 * L)

/-- Exponential sends the vertical strip to the corresponding radial layer. -/
lemma exp_mem_radialLayer {Q : ℝ} (hQ : 0 < Q) {z : ℂ}
    (hz : z.re ∈ Set.Icc 0 (Real.log Q)) : Complex.exp z ∈ radialLayer Q := by
  rw [radialLayer, Set.mem_ofPred_eq, Complex.norm_exp]
  exact ⟨by simpa using Real.exp_le_exp.mpr hz.1,
    (Real.exp_le_exp.mpr hz.2).trans_eq (Real.exp_log hQ)⟩

/-- The Joukowski map composed with exponentiation is entire. -/
lemma differentiable_joukowski_comp_exp (c L : ℝ) : Differentiable ℂ
    (fun z : ℂ => joukowski c L (Complex.exp z)) := by
  unfold joukowski
  fun_prop (disch := intro z; exact Complex.exp_ne_zero z)

/-- On the unit circle, `joukowski` is real and has the expected abscissa. -/
lemma joukowski_of_norm_one (c L : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    joukowski c L w = ((c + 2 * L * w.re : ℝ) : ℂ) := by
  rw [joukowski, Complex.inv_eq_conj hw]
  apply Complex.ext
  · simp
    ring
  · simp

/-- The unit-circle image is contained in the focal slit. -/
lemma joukowski_of_norm_one_mem_focalSlit (c L : ℝ) (hL : 0 ≤ L) {w : ℂ}
    (hw : ‖w‖ = 1) : c + 2 * L * w.re ∈ focalSlit c L := by
  have hr : |w.re| ≤ 1 := by simpa [hw] using Complex.abs_re_le_norm w
  have hr₁ : -1 ≤ w.re := (abs_le.mp hr).1
  have hr₂ : w.re ≤ 1 := (abs_le.mp hr).2
  have htwo : 0 ≤ 2 * L := by positivity
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hr₁ htwo],
    by nlinarith [mul_le_mul_of_nonneg_left hr₂ htwo]⟩

/-- Every point of the focal slit is attained on the unit circle. -/
lemma exists_norm_one_joukowski_eq_ofReal (c L : ℝ) (hL : 0 ≤ L)
    {y : ℝ} (hy : y ∈ focalSlit c L) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ joukowski c L w = (y : ℂ) := by
  rcases hL.eq_or_lt with rfl | hL
  · have hyc : y = c := by simpa [focalSlit] using hy
    subst y
    exact ⟨1, by simp, by simp [joukowski]⟩
  let u : ℝ := (y - c) / (2 * L)
  have htwo : 0 < 2 * L := by positivity
  have hu : u ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [focalSlit, Set.mem_Icc] at hy
    exact ⟨(le_div_iff₀ htwo).mpr (by linarith [hy.1]),
      (div_le_iff₀ htwo).mpr (by linarith [hy.2])⟩
  let θ : ℝ := Real.arccos u
  let w : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hw : ‖w‖ = 1 := by simp [w, Complex.norm_exp]
  have hwre : w.re = u := by
    dsimp only [w]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [θ, Real.cos_arccos hu.1 hu.2]
  refine ⟨w, hw, ?_⟩
  rw [joukowski_of_norm_one c L hw, hwre]
  congr 1
  dsimp only [u]
  field_simp
  ring

/-- The real slit lies in every Joukowski layer with outer radius at least one. -/
lemma ofReal_mem_joukowskiLayer {c L Q y : ℝ} (hL : 0 ≤ L) (hQ : 1 ≤ Q)
    (hy : y ∈ focalSlit c L) : (y : ℂ) ∈ joukowskiLayer c L Q := by
  obtain ⟨w, hw, hEq⟩ := exists_norm_one_joukowski_eq_ofReal c L hL hy
  exact ⟨w, ⟨hw.ge, hw.le.trans hQ⟩, hEq⟩

/-- Bound on the entire unit-circle image from a bound on the real slit. -/
lemma norm_joukowski_of_norm_one_le {f : ℂ → E} {c L ε : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ focalSlit c L, ‖f (x : ℂ)‖ ≤ ε) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖f (joukowski c L w)‖ ≤ ε := by
  rw [joukowski_of_norm_one c L hw]
  exact hf _ (joukowski_of_norm_one_mem_focalSlit c L hL hw)

variable [NormedSpace ℂ E]

/-- **Two-constants theorem on a Joukowski ellipse.**  The exponent is the
logarithmic radial coordinate; the first boundary carries `ε` and the outer
boundary carries `M`. -/
theorem norm_joukowski_exp_le {f : ℂ → E} {c L ε M Q : ℝ} (hQ : 1 < Q)
    (hL : 0 ≤ L) (hf : DiffContOnCl ℂ f (joukowskiLayer c L Q))
    (hM : ∀ w ∈ radialLayer Q, ‖f (joukowski c L w)‖ ≤ M)
    (hε : ∀ x ∈ focalSlit c L, ‖f (x : ℂ)‖ ≤ ε)
    {z : ℂ} (hz : z.re ∈ Set.Icc 0 (Real.log Q)) :
    ‖f (joukowski c L (Complex.exp z))‖ ≤
      ε ^ (1 - z.re / Real.log Q) * M ^ (z.re / Real.log Q) := by
  let G : ℂ → E := fun z => f (joukowski c L (Complex.exp z))
  have hQ0 : 0 < Q := zero_lt_one.trans hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hmaps : MapsTo (fun z : ℂ => joukowski c L (Complex.exp z))
      (Complex.HadamardThreeLines.verticalStrip 0 (Real.log Q))
      (joukowskiLayer c L Q) := by
    intro w hw
    exact ⟨Complex.exp w, exp_mem_radialLayer hQ0 (Set.Ioo_subset_Icc_self hw), rfl⟩
  have hG : DiffContOnCl ℂ G
      (Complex.HadamardThreeLines.verticalStrip 0 (Real.log Q)) :=
    hf.comp (differentiable_joukowski_comp_exp c L).diffContOnCl hmaps
  have hB : BddAbove ((norm ∘ G) ''
      Complex.HadamardThreeLines.verticalClosedStrip 0 (Real.log Q)) := by
    refine ⟨M, ?_⟩
    rintro y ⟨w, hw, rfl⟩
    exact hM (Complex.exp w) (exp_mem_radialLayer hQ0 hw)
  have ha : ∀ w ∈ Complex.re ⁻¹' ({0} : Set ℝ), ‖G w‖ ≤ ε := by
    intro w hw
    apply norm_joukowski_of_norm_one_le hL hε
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    simp [Complex.norm_exp, hw]
  have hb : ∀ w ∈ Complex.re ⁻¹' ({Real.log Q} : Set ℝ), ‖G w‖ ≤ M := by
    intro w hw
    apply hM
    apply exp_mem_radialLayer hQ0
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hw
    exact ⟨hlog.le.trans_eq hw.symm, hw.le⟩
  simpa only [G, sub_zero] using
    Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
      hlog hz hG hB ha hb

/-- Differentiability on any neighbourhood of the whole Joukowski layer
supplies the regularity needed by the two-constants theorem. -/
lemma diffContOnCl_joukowskiLayer_of_differentiableOn {f : ℂ → E} {U : Set ℂ}
    {c L Q : ℝ} (hf : DifferentiableOn ℂ f U)
    (hsub : closure (joukowskiLayer c L Q) ⊆ U) :
    DiffContOnCl ℂ f (joukowskiLayer c L Q) := by
  exact ⟨hf.mono (subset_closure.trans hsub), hf.continuousOn.mono hsub⟩

/-- The radius in `(1, ∞)` solving `q + q⁻¹ = t` for `t > 2`. -/
def joukowskiRadius (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 - 4)) / 2

lemma one_lt_joukowskiRadius {t : ℝ} (ht : 2 < t) : 1 < joukowskiRadius t := by
  have hs := Real.sqrt_nonneg (t ^ 2 - 4)
  unfold joukowskiRadius
  linarith

lemma joukowskiRadius_spec {t : ℝ} (ht : 2 < t) :
    joukowskiRadius t + (joukowskiRadius t)⁻¹ = t := by
  let s := Real.sqrt (t ^ 2 - 4)
  let q := (t + s) / 2
  let q' := (t - s) / 2
  have hs : s ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  have hprod : q * q' = 1 := by
    dsimp [q, q']
    calc
      (t + s) / 2 * ((t - s) / 2) = (t ^ 2 - s ^ 2) / 4 := by ring
      _ = 1 := by rw [hs]; ring
  have hinv : q' = q⁻¹ := eq_inv_of_mul_eq_one_right hprod
  change q + q⁻¹ = t
  rw [← hinv]
  dsimp [q, q']
  ring

lemma joukowski_ofReal (c L q : ℝ) :
    joukowski c L (q : ℂ) = ((c + L * (q + q⁻¹) : ℝ) : ℂ) := by
  unfold joukowski
  norm_cast

lemma joukowski_neg_ofReal (c L q : ℝ) :
    joukowski c L (-(q : ℂ)) = ((c - L * (q + q⁻¹) : ℝ) : ℂ) := by
  unfold joukowski
  norm_cast
  ring

lemma joukowski_joukowskiRadius (c L : ℝ) {t : ℝ} (ht : 2 < t) :
    joukowski c L (joukowskiRadius t : ℂ) = ((c + L * t : ℝ) : ℂ) := by
  rw [joukowski_ofReal, joukowskiRadius_spec ht]

lemma joukowski_neg_joukowskiRadius (c L : ℝ) {t : ℝ} (ht : 2 < t) :
    joukowski c L (-(joukowskiRadius t : ℂ)) = ((c - L * t : ℝ) : ℂ) := by
  rw [joukowski_neg_ofReal, joukowskiRadius_spec ht]

/-- The slit weight is strictly positive whenever the target radius lies
strictly inside the outer radius. -/
lemma slitWeight_pos {q Q : ℝ} (hq : 1 < q) (hQ : q < Q) :
    0 < 1 - Real.log q / Real.log Q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hQ1 : 1 < Q := hq.trans hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ1
  have hlt : Real.log q < Real.log Q := Real.log_lt_log hq0 hQ
  have : Real.log q / Real.log Q < 1 := (div_lt_one hlog).mpr hlt
  linarith

/-- Right-hand real target, at the radius explicitly given by the quadratic
Joukowski equation. -/
theorem norm_joukowskiRadius_le {f : ℂ → E} {c L ε M Q t : ℝ} (hL : 0 ≤ L)
    (ht : 2 < t) (hQ : joukowskiRadius t < Q)
    (hf : DiffContOnCl ℂ f (joukowskiLayer c L Q))
    (hM : ∀ w ∈ radialLayer Q, ‖f (joukowski c L w)‖ ≤ M)
    (hε : ∀ x ∈ focalSlit c L, ‖f (x : ℂ)‖ ≤ ε) :
    ‖f ((c + L * t : ℝ) : ℂ)‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius t) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius t) / Real.log Q) := by
  let q := joukowskiRadius t
  have hq : 1 < q := one_lt_joukowskiRadius ht
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hQ1 : 1 < Q := hq.trans hQ
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hbound := norm_joukowski_exp_le hQ1 hL hf hM hε
    (z := (Real.log q : ℂ)) (by simp [hlogq.le, Real.log_le_log hq0 hQ.le])
  rw [← Complex.ofReal_exp, Real.exp_log hq0] at hbound
  simpa only [Complex.ofReal_re, q, joukowski_joukowskiRadius c L ht] using hbound

/-- Left-hand real target.  The half-turn of the exponential coordinate is
what covers coefficients to the left of the estimated positive-rate slit. -/
theorem norm_neg_joukowskiRadius_le {f : ℂ → E} {c L ε M Q t : ℝ} (hL : 0 ≤ L)
    (ht : 2 < t) (hQ : joukowskiRadius t < Q)
    (hf : DiffContOnCl ℂ f (joukowskiLayer c L Q))
    (hM : ∀ w ∈ radialLayer Q, ‖f (joukowski c L w)‖ ≤ M)
    (hε : ∀ x ∈ focalSlit c L, ‖f (x : ℂ)‖ ≤ ε) :
    ‖f ((c - L * t : ℝ) : ℂ)‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius t) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius t) / Real.log Q) := by
  let q := joukowskiRadius t
  have hq : 1 < q := one_lt_joukowskiRadius ht
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hQ1 : 1 < Q := hq.trans hQ
  have hlogq : 0 < Real.log q := Real.log_pos hq
  let z : ℂ := (Real.log q : ℂ) + (Real.pi : ℂ) * Complex.I
  have hz : z.re ∈ Set.Icc 0 (Real.log Q) := by
    simp only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨hlogq.le, Real.log_le_log hq0 hQ.le⟩
  have hbound := norm_joukowski_exp_le hQ1 hL hf hM hε hz
  have hexp : Complex.exp z = -(q : ℂ) := by
    dsimp only [z]
    rw [Complex.exp_add_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log hq0]
  rw [hexp] at hbound
  simpa only [z, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, q,
    joukowski_neg_joukowskiRadius c L ht] using hbound

/-- **Two-constants return to a real point left of the slit.**  The only
geometric range premise is that the explicitly computed target radius is below
the outer ellipse radius. -/
theorem norm_ofReal_left_le {f : ℂ → E} {c L ε M Q x : ℝ} (hL : 0 < L)
    (hx : x < c - 2 * L) (hQ : joukowskiRadius ((c - x) / L) < Q)
    (hf : DiffContOnCl ℂ f (joukowskiLayer c L Q))
    (hM : ∀ w ∈ radialLayer Q, ‖f (joukowski c L w)‖ ≤ M)
    (hε : ∀ y ∈ focalSlit c L, ‖f (y : ℂ)‖ ≤ ε) :
    ‖f (x : ℂ)‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) := by
  have ht : 2 < (c - x) / L := (lt_div_iff₀ hL).mpr (by linarith)
  have h := norm_neg_joukowskiRadius_le hL.le ht hQ hf hM hε
  have hcx : c - L * ((c - x) / L) = x := by
    field_simp
    ring
  rwa [hcx] at h

/-- Right-hand version of `norm_ofReal_left_le`. -/
theorem norm_ofReal_right_le {f : ℂ → E} {c L ε M Q x : ℝ} (hL : 0 < L)
    (hx : c + 2 * L < x) (hQ : joukowskiRadius ((x - c) / L) < Q)
    (hf : DiffContOnCl ℂ f (joukowskiLayer c L Q))
    (hM : ∀ w ∈ radialLayer Q, ‖f (joukowski c L w)‖ ≤ M)
    (hε : ∀ y ∈ focalSlit c L, ‖f (y : ℂ)‖ ≤ ε) :
    ‖f (x : ℂ)‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius ((x - c) / L)) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius ((x - c) / L)) / Real.log Q) := by
  have ht : 2 < (x - c) / L := (lt_div_iff₀ hL).mpr (by linarith)
  have h := norm_joukowskiRadius_le hL.le ht hQ hf hM hε
  have hcx : c + L * ((x - c) / L) = x := by
    field_simp
    ring
  rwa [hcx] at h

/-- Domain-level left-hand two-constants estimate.  In particular, `U` may be
an open Euclidean disk (or any other neighbourhood) compactly containing the
chosen ellipse; no slit harmonic-measure solver is required. -/
theorem norm_ofReal_left_le_of_differentiableOn {f : ℂ → E} {U : Set ℂ}
    {c L ε M Q x : ℝ} (hL : 0 < L) (hx : x < c - 2 * L)
    (hQ : joukowskiRadius ((c - x) / L) < Q)
    (hsub : closure (joukowskiLayer c L Q) ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hM : ∀ z ∈ joukowskiLayer c L Q, ‖f z‖ ≤ M)
    (hε : ∀ y ∈ focalSlit c L, ‖f (y : ℂ)‖ ≤ ε) :
    ‖f (x : ℂ)‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) := by
  apply norm_ofReal_left_le hL hx hQ
    (diffContOnCl_joukowskiLayer_of_differentiableOn hf hsub) ?_ hε
  intro w hw
  exact hM (joukowski c L w) ⟨w, hw, rfl⟩

/-- Limiting form of the left-hand two-constants return.  The slit errors may
vary, but the complex domain, the outer bound and the resulting positive
exponent are fixed. -/
theorem tendsto_norm_ofReal_left {ι : Type*} {l : Filter ι} {f : ι → ℂ → E}
    {ε : ι → ℝ} {c L M Q x : ℝ} (hεlim : Filter.Tendsto ε l (nhds 0))
    (hL : 0 < L) (hx : x < c - 2 * L)
    (hQ : joukowskiRadius ((c - x) / L) < Q)
    (hf : ∀ n, DiffContOnCl ℂ (f n) (joukowskiLayer c L Q))
    (hM : ∀ n w, w ∈ radialLayer Q → ‖f n (joukowski c L w)‖ ≤ M)
    (hε : ∀ n y, y ∈ focalSlit c L → ‖f n (y : ℂ)‖ ≤ ε n) :
    Filter.Tendsto (fun n => ‖f n (x : ℂ)‖) l (nhds 0) := by
  let θ : ℝ := 1 - Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q
  let α : ℝ := Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q
  have ht : 2 < (c - x) / L := (lt_div_iff₀ hL).mpr (by linarith)
  have hq : 1 < joukowskiRadius ((c - x) / L) := one_lt_joukowskiRadius ht
  have hθ : 0 < θ := slitWeight_pos hq hQ
  have hpow : Filter.Tendsto (fun n => ε n ^ θ) l (nhds 0) :=
    hεlim.rpow_const_nhds_zero hθ
  have hprod : Filter.Tendsto (fun n => ε n ^ θ * M ^ α) l (nhds 0) := by
    simpa using hpow.mul_const (M ^ α)
  apply squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hprod
  exact norm_ofReal_left_le hL hx hQ (hf n) (hM n) (hε n)

end

end SquareIce.Analysis.JoukowskiTwoConstants
