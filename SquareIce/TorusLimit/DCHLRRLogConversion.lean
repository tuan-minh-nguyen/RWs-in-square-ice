import SquareIce.TorusLimit.TorusHeightRepresentatives

/-!
# DCHLRR torus input, unit distances, and logarithm normalization

DCHLRR Theorem 1.1 uses the unshifted logarithm of torus `L¹` distance.
At distance one that logarithm vanishes, although the square-ice height
increment has square one.  We record this literal normalization obstruction,
state the sourced estimate on its positive-logarithm range, and repair the
unit-distance range natively.  The resulting regularized logarithm is the one
used by `prop:height.variance`.

Only the positive-logarithm torus estimate is an input proposition.  The
representative, finite-uniform-average, unit-distance, logarithm, and weak
cluster arguments below are proved here.  No full-plane limit or analytic
height-variance theorem is assumed away.
-/

open scoped BigOperators ENNReal
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume EnvironmentCompact

noncomputable section

/-- The literal unshifted-logarithm finite-torus proposition printed in
DCHLRR Theorem 1.1, specialized to the descended normalized heights and their
actual uniform zero-winding average. -/
def UnshiftedTorusDCHLRRInput (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ u v : Vertex n,
    c * Real.log (torusL1Distance n u v : ℝ) ≤ torusHeightSecondAverage n u v ∧
      torusHeightSecondAverage n u v ≤
        C * Real.log (torusL1Distance n u v : ℝ)

/-- The sourced finite-torus estimate on distances at least two, uniformly in
all nonempty zero-winding tori.  Distance zero is trivial and distance one is
proved separately below; neither is hidden in this input. -/
def PositiveLogTorusDCHLRRInput : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
      (u v : Vertex n), 2 ≤ torusL1Distance n u v →
        c * Real.log (torusL1Distance n u v : ℝ) ≤
          torusHeightSecondAverage n u v ∧
        torusHeightSecondAverage n u v ≤
          C * Real.log (torusL1Distance n u v : ℝ)

private lemma adjacent_of_l1Distance_eq_one {x y : Lattice}
    (h : l1Distance x y = 1) : Adjacent x y := by
  unfold l1Distance at h
  rcases Int.natAbs_eq (x.1 - y.1) with h₁ | h₁ <;>
    rcases Int.natAbs_eq (x.2 - y.2) with h₂ | h₂ <;>
    simp only [Adjacent, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;>
    omega

/-- A zero-distance pair has zero descended-height second moment. -/
theorem torusHeightSecondFunction_eq_zero_of_distance_eq_zero {n : ℕ}
    [NeZero n] (ω : IceEnvironment n) (hω : ZeroWinding ω) (u v : Vertex n)
    (hd : torusL1Distance n u v = 0) :
    torusHeightSecondFunction n ω u v = 0 := by
  apply le_antisymm
  · simpa only [hd, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using torusHeightSecondFunction_le ω hω u v
  · exact sq_nonneg _

/-- At torus distance one, the shortest signed representative gives a genuine
nearest-neighbour step, so every squared height increment is exactly one. -/
theorem torusHeightSecondFunction_eq_one_of_distance_eq_one {n : ℕ}
    [NeZero n] (ω : IceEnvironment n) (hω : ZeroWinding ω) (u v : Vertex n)
    (hd : torusL1Distance n u v = 1) :
    torusHeightSecondFunction n ω u v = 1 := by
  let d₁ := (v.1 - u.1).valMinAbs
  let d₂ := (v.2 - u.2).valMinAbs
  let x := vertexRep n u
  let w := x + (d₁, d₂)
  have hw : vertexMod n w = v := by
    apply Prod.ext
    · simp only [w, x, d₁, vertexMod, vertexRep, Prod.fst_add, Int.cast_add,
        ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
    · simp only [w, x, d₂, vertexMod, vertexRep, Prod.snd_add, Int.cast_add,
        ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      abel
  have hv : torusHeight n ω v = normalizedHeight (periodicLift ω) w := by
    rw [← hw]
    exact torusHeight_vertexMod ω hω w
  have hu : torusHeight n ω u = normalizedHeight (periodicLift ω) x := by
    simpa only [x, vertexMod_vertexRep] using
      torusHeight_vertexMod ω hω (vertexRep n u)
  have hdist : l1Distance x w = 1 := by
    calc
      l1Distance x w = torusL1Distance n v u := by
        simp [w, x, l1Distance, torusL1Distance, cyclicDistance, d₁, d₂]
      _ = torusL1Distance n u v := torusL1Distance_comm n v u
      _ = 1 := hd
  have hstep := normalizedHeight_oneLipschitz (periodicLift ω) x w
    (adjacent_of_l1Distance_eq_one hdist)
  have hr : |((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ)| = 1 := by
    rw [hu, hv]
    exact_mod_cast hstep
  have hs : |((torusHeight n ω u - torusHeight n ω v : ℤ) : ℝ)| ^ 2 = 1 := by
    rw [hr]
    norm_num
  simpa only [torusHeightSecondFunction, sq_abs] using hs

/-- The actual finite uniform torus average vanishes at distance zero. -/
theorem torusHeightSecondAverage_eq_zero_of_distance_eq_zero (n : ℕ)
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n)
    (hd : torusL1Distance n u v = 0) :
    torusHeightSecondAverage n u v = 0 := by
  unfold torusHeightSecondAverage
  have hterm : ∀ ω : ZeroWindingEnvironment n,
      torusHeightSecondFunction n ω.1 u v = 0 := fun ω =>
    torusHeightSecondFunction_eq_zero_of_distance_eq_zero ω.1 ω.2 u v hd
  simp_rw [hterm]
  simp

/-- The actual finite uniform torus average is exactly one at distance one. -/
theorem torusHeightSecondAverage_eq_one_of_distance_eq_one (n : ℕ)
    [NeZero n] [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n)
    (hd : torusL1Distance n u v = 1) :
    torusHeightSecondAverage n u v = 1 := by
  unfold torusHeightSecondAverage
  have hterm : ∀ ω : ZeroWindingEnvironment n,
      torusHeightSecondFunction n ω.1 u v = 1 := fun ω =>
    torusHeightSecondFunction_eq_one_of_distance_eq_one ω.1 ω.2 u v hd
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc : (Fintype.card (ZeroWindingEnvironment n) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero :
      Fintype.card (ZeroWindingEnvironment n) ≠ 0)
  exact div_self hc

/-- Consequently, no literal unshifted upper estimate can cover a unit pair:
its right side is zero while the exact average is one. -/
theorem not_unshiftedTorusDCHLRRInput_of_unit_pair (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)] (u v : Vertex n)
    (hd : torusL1Distance n u v = 1) :
    ¬ UnshiftedTorusDCHLRRInput n := by
  rintro ⟨c, C, hc, hC, h⟩
  have hu := (h u v).2
  rw [torusHeightSecondAverage_eq_one_of_distance_eq_one n u v hd, hd] at hu
  norm_num at hu

/-- The explicit constant used below loses only the harmless factor two in the
positive-logarithm range and absorbs the exact unit-distance computation. -/
noncomputable def dchlrrConversionConstant (c C : ℝ) : ℝ :=
  C + 2 / c + (Real.log 2)⁻¹ + Real.log 2

private lemma dchlrrConversionConstant_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < dchlrrConversionConstant c C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold dchlrrConversionConstant
  positivity

private lemma C_le_dchlrrConversionConstant {c C : ℝ} (hc : 0 < c) :
    C ≤ dchlrrConversionConstant c C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 ≤ 2 / c := div_nonneg (by norm_num) hc.le
  have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog.le
  unfold dchlrrConversionConstant
  linarith

private lemma two_div_c_le_dchlrrConversionConstant {c C : ℝ}
    (hC : 0 < C) : 2 / c ≤ dchlrrConversionConstant c C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog.le
  unfold dchlrrConversionConstant
  linarith

private lemma log_two_le_dchlrrConversionConstant {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) : Real.log 2 ≤ dchlrrConversionConstant c C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 ≤ 2 / c := div_nonneg (by norm_num) hc.le
  have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hlog.le
  unfold dchlrrConversionConstant
  linarith

private lemma inv_log_two_le_dchlrrConversionConstant {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) : (Real.log 2)⁻¹ ≤ dchlrrConversionConstant c C := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 ≤ 2 / c := div_nonneg (by norm_num) hc.le
  unfold dchlrrConversionConstant
  linarith

private lemma inv_conversionConstant_le_half {c C : ℝ} (hc : 0 < c)
    (hC : 0 < C) : (dchlrrConversionConstant c C)⁻¹ ≤ c / 2 := by
  have hK := dchlrrConversionConstant_pos hc hC
  have hc₂ : 0 < 2 / c := div_pos (by norm_num) hc
  have hle : 2 / c ≤ dchlrrConversionConstant c C :=
    two_div_c_le_dchlrrConversionConstant hC
  calc
    (dchlrrConversionConstant c C)⁻¹ ≤ (2 / c)⁻¹ :=
      (inv_le_inv₀ hK hc₂).2 hle
    _ = c / 2 := by field_simp

/-- The regularized logarithm is at most twice the unshifted one whenever the
integer distance is at least two. -/
theorem log_one_add_le_two_mul_log_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Real.log (1 + (d : ℝ)) ≤ 2 * Real.log d := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsquare : 1 + (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + (d : ℝ)) hsquare
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- Positive-logarithm DCHLRR input plus the exact local computations gives
all-distance `log(1+d)` bounds for the actual finite uniform torus average. -/
theorem torusHeightSecondAverage_regularized_of_dchlrr
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
        (u v : Vertex n),
        K⁻¹ * Real.log (1 + (torusL1Distance n u v : ℝ)) ≤
          torusHeightSecondAverage n u v ∧
        torusHeightSecondAverage n u v ≤
          K * Real.log (1 + (torusL1Distance n u v : ℝ)) := by
  rcases hinput with ⟨c, C, hc, hC, h⟩
  let K := dchlrrConversionConstant c C
  have hK : 0 < K := dchlrrConversionConstant_pos hc hC
  refine ⟨K, hK, ?_⟩
  intro n _ _ u v
  by_cases hd0 : torusL1Distance n u v = 0
  · rw [torusHeightSecondAverage_eq_zero_of_distance_eq_zero n u v hd0, hd0]
    norm_num
  by_cases hd1 : torusL1Distance n u v = 1
  · have hd := torusHeightSecondAverage_eq_one_of_distance_eq_one n u v hd1
    rw [hd, hd1]
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKl : Real.log 2 ≤ K := log_two_le_dchlrrConversionConstant hc hC
    have hKi : (Real.log 2)⁻¹ ≤ K := inv_log_two_le_dchlrrConversionConstant hc hC
    norm_num only [Nat.cast_one, Nat.cast_ofNat, one_add_one_eq_two]
    constructor
    · calc
        K⁻¹ * Real.log 2 ≤ K⁻¹ * K :=
          mul_le_mul_of_nonneg_left hKl (inv_nonneg.mpr hK.le)
        _ = 1 := inv_mul_cancel₀ hK.ne'
    · calc
        (1 : ℝ) = (Real.log 2)⁻¹ * Real.log 2 := (inv_mul_cancel₀ hlog.ne').symm
        _ ≤ K * Real.log 2 := mul_le_mul_of_nonneg_right hKi hlog.le
  · have hd2 : 2 ≤ torusL1Distance n u v := by omega
    let d : ℝ := (torusL1Distance n u v : ℝ)
    have hdpos : 0 < d := by
      dsimp [d]
      exact_mod_cast (show 0 < torusL1Distance n u v by omega)
    have hdlog : 0 < Real.log d := Real.log_pos (by
      have : (2 : ℝ) ≤ d := by
        dsimp [d]
        exact_mod_cast hd2
      linarith)
    have hlogmono : Real.log d ≤ Real.log (1 + d) :=
      Real.log_le_log hdpos (by linarith)
    have hlogtwo : Real.log (1 + d) ≤ 2 * Real.log d := by
      exact log_one_add_le_two_mul_log_of_two_le hd2
    have hr := h n u v hd2
    change c * Real.log d ≤ torusHeightSecondAverage n u v ∧
      torusHeightSecondAverage n u v ≤ C * Real.log d at hr
    have hKid : K⁻¹ ≤ c / 2 := inv_conversionConstant_le_half hc hC
    have hCK : C ≤ K := C_le_dchlrrConversionConstant hc
    change K⁻¹ * Real.log (1 + d) ≤ torusHeightSecondAverage n u v ∧
      torusHeightSecondAverage n u v ≤ K * Real.log (1 + d)
    constructor
    · calc
        K⁻¹ * Real.log (1 + d) ≤ (c / 2) * Real.log (1 + d) :=
          mul_le_mul_of_nonneg_right hKid (Real.log_nonneg (by linarith))
        _ ≤ (c / 2) * (2 * Real.log d) :=
          mul_le_mul_of_nonneg_left hlogtwo (by positivity)
        _ = c * Real.log d := by ring
        _ ≤ torusHeightSecondAverage n u v := hr.1
    · calc
        torusHeightSecondAverage n u v ≤ C * Real.log d := hr.2
        _ ≤ K * Real.log d := mul_le_mul_of_nonneg_right hCK hdlog.le
        _ ≤ K * Real.log (1 + d) := mul_le_mul_of_nonneg_left hlogmono hK.le

/-- The regularized finite-torus bounds become exactly the eventual hypotheses
of the existing native zero-winding weak-cluster bridge. -/
theorem zeroWindingHeightSecondMoment_eventually_regularized_of_dchlrr
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice, ∀ᶠ k in atTop,
      K⁻¹ * logL1Distance x y ≤ zeroWindingHeightSecondMoment k x y ∧
        zeroWindingHeightSecondMoment k x y ≤ K * logL1Distance x y := by
  obtain ⟨K, hK, h⟩ := torusHeightSecondAverage_regularized_of_dchlrr hinput
  refine ⟨K, hK, fun x y => ?_⟩
  filter_upwards [torusL1Distance_vertexMod_eventually x y] with k hk
  rw [zeroWindingHeightSecondMoment_eq_torusHeightSecondAverage]
  simpa only [logL1Distance, hk] using
    h (2 * (k + 1)) (vertexMod (2 * (k + 1)) x) (vertexMod (2 * (k + 1)) y)

/-- Conditional native application: the positive-logarithm DCHLRR input and a
zero-winding weak-limit certificate imply the manuscript-normalized height
second-moment bounds at that limit. -/
theorem zeroWinding_log_height_variance_of_dchlrr_of_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    (hinput : PositiveLogTorusDCHLRRInput) :
    ∃ K : ℝ, 0 < K ∧ ∀ x y : Lattice,
      K⁻¹ * logL1Distance x y ≤ heightSecondMoment (π : Measure Environment) x y ∧
        heightSecondMoment (π : Measure Environment) x y ≤
          K * logL1Distance x y := by
  obtain ⟨K, hK, hbounds⟩ :=
    zeroWindingHeightSecondMoment_eventually_regularized_of_dchlrr hinput
  exact ⟨K, hK, zeroWinding_log_height_variance_of_cluster hφ hlim K hbounds⟩

end
end SquareIce.TorusLimit
