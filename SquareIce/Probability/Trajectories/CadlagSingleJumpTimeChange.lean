import SquareIce.Probability.Trajectories.EvaluationMeasurability

/-!
# An exact time change for one-jump càdlàg paths

This module supplies a genuine bounded-horizon `J₁` ingredient missing from the
uniform-grid development.  Two paths which have the same left/right values and
one interior jump are compared by an explicit two-piece affine order
isomorphism.  The construction makes no separability or Borel-projection
assumption.  It is only a one-jump fragment, not the general infinitely-many-
jump mesh convergence theorem.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace SquareIce.FullPlaneWalk.QuenchedJ1

noncomputable section

/-- A right-continuous path with left value `l` before `p` and right value `r`
from `p` onwards.  Boundary choices of `p` are allowed and give the
corresponding endpoint one-sided path. -/
def singleJumpPath {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (p : Horizon U) (l r : E) : CadlagInterval U E where
  val t := if t < p then l else r
  property := by
    constructor
    · intro t
      by_cases htp : t < p
      · apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htp)] with s hs
        change s < p at hs
        simp [hs, htp]
      · have hpt : p ≤ t := not_lt.mp htp
        apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hps : ¬ s < p := not_lt.mpr (hpt.trans hs.le)
        simp [hps, htp]
    · intro t
      rcases lt_trichotomy t p with htp | htp | hpt
      · refine ⟨l, ?_⟩
        apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htp)] with s hs
        change s < p at hs
        simp [hs]
      · subst p
        refine ⟨l, ?_⟩
        apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with s hs
        change s < t at hs
        simp [hs]
      · refine ⟨r, ?_⟩
        apply (tendsto_congr' ?_).2 tendsto_const_nhds
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpt)] with s hs
        change p < s at hs
        have hps : ¬ s < p := not_lt.mpr hs.le
        simp [hps]

@[simp] lemma singleJumpPath_apply {U : ℝ≥0} {E : Type*} [TopologicalSpace E]
    (p : Horizon U) (l r : E) (t : Horizon U) :
    singleJumpPath p l r t = if t < p then l else r := rfl

/-- The two-piece affine real map sending `p` to `q` and fixing `0,U`. -/
private def knotWarpCore (U p q : ℝ) (t : ℝ) : ℝ :=
  if t ≤ p then (q / p) * t else q + ((U - q) / (U - p)) * (t - p)

private lemma knotWarpCore_zero {U p q : ℝ} (hp : 0 < p) :
    knotWarpCore U p q 0 = 0 := by
  simp [knotWarpCore, hp.le]

private lemma knotWarpCore_left {U p q t : ℝ} (ht : t ≤ p) :
    knotWarpCore U p q t = (q / p) * t := by
  simp [knotWarpCore, ht]

private lemma knotWarpCore_right {U p q t : ℝ} (ht : ¬ t ≤ p) :
    knotWarpCore U p q t = q + ((U - q) / (U - p)) * (t - p) := by
  simp [knotWarpCore, ht]

private lemma knotWarpCore_p {U p q : ℝ} (hp : 0 < p) :
    knotWarpCore U p q p = q := by
  rw [knotWarpCore_left le_rfl]
  exact div_mul_cancel₀ q hp.ne'

private lemma knotWarpCore_U {U p q : ℝ} (_hp : 0 < p) (hpU : p < U) :
    knotWarpCore U p q U = U := by
  rw [knotWarpCore_right (not_le.mpr hpU)]
  have hUp : U - p ≠ 0 := sub_ne_zero.mpr hpU.ne'
  field_simp
  ring

private lemma strictMono_knotWarpCore {U p q : ℝ}
    (hp : 0 < p) (hpU : p < U) (hq : 0 < q) (hqU : q < U) :
    StrictMono (knotWarpCore U p q) := by
  have hleft : StrictMono (fun t : ℝ => (q / p) * t) := by
    intro a b hab
    exact mul_lt_mul_of_pos_left hab (div_pos hq hp)
  have hs : 0 < (U - q) / (U - p) := div_pos (sub_pos.mpr hqU) (sub_pos.mpr hpU)
  have hright : StrictMono (fun t : ℝ => q + ((U - q) / (U - p)) * (t - p)) := by
    intro a b hab
    have hmul := mul_lt_mul_of_pos_left (sub_lt_sub_right hab p) hs
    dsimp only
    linarith
  apply hleft.ite' hright (p := fun t => t ≤ p)
  · intro x y hxy hy
    exact hxy.le.trans hy
  · intro x y hx hy hxy
    have hx' : (q / p) * x ≤ q := by
      calc
        (q / p) * x ≤ (q / p) * p :=
          mul_le_mul_of_nonneg_left hx (div_nonneg hq.le hp.le)
        _ = q := div_mul_cancel₀ q hp.ne'
    have hy' : q < q + ((U - q) / (U - p)) * (y - p) := by
      have : 0 < ((U - q) / (U - p)) * (y - p) :=
        mul_pos hs (sub_pos.mpr (lt_of_not_ge hy))
      linarith
    exact hx'.trans_lt hy'

private lemma continuous_knotWarpCore {U p q : ℝ} (hp : 0 < p) :
    Continuous (knotWarpCore U p q) := by
  unfold knotWarpCore
  apply Continuous.if_le (f := fun t : ℝ => t) (g := fun _ => p)
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · intro t ht
    subst p
    simpa using div_mul_cancel₀ q hp.ne'

private lemma knotWarpCore_mem {U p q t : ℝ}
    (hp : 0 < p) (hpU : p < U) (hq : 0 < q) (hqU : q < U)
    (ht : t ∈ Set.Icc (0 : ℝ) U) : knotWarpCore U p q t ∈ Set.Icc (0 : ℝ) U := by
  have hm := strictMono_knotWarpCore hp hpU hq hqU
  constructor
  · have h := hm.monotone ht.1
    simpa [knotWarpCore_zero hp] using h
  · have h := hm.monotone ht.2
    simpa [knotWarpCore_U hp hpU] using h

/-- The real-valued formula for the explicit horizon time change. -/
private def knotWarpMap {U : ℝ≥0} {p q : Horizon U}
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) : Horizon U → Horizon U :=
  fun t => ⟨knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ),
    knotWarpCore_mem hp hpU hq hqU t.property⟩

private lemma strictMono_knotWarpMap {U : ℝ≥0} {p q : Horizon U}
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    StrictMono (knotWarpMap hp hpU hq hqU) := by
  intro a b hab
  exact strictMono_knotWarpCore hp hpU hq hqU hab

private lemma surjective_knotWarpMap {U : ℝ≥0} {p q : Horizon U}
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    Surjective (knotWarpMap hp hpU hq hqU) := by
  intro y
  have hU : (0 : ℝ) ≤ (U : ℝ) := U.property
  have hy : (y : ℝ) ∈ Set.Icc
      (knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) 0)
      (knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (U : ℝ)) := by
    rw [knotWarpCore_zero hp, knotWarpCore_U hp hpU]
    exact y.property
  obtain ⟨t, ht, hty⟩ := intermediate_value_Icc hU
    (continuous_knotWarpCore hp).continuousOn hy
  refine ⟨⟨t, ht⟩, ?_⟩
  exact Subtype.ext hty

/-- The order isomorphism of the horizon which moves the interior knot `p` to
`q`, fixes both endpoints, and is affine on the two complementary intervals. -/
def singleJumpTimeChange {U : ℝ≥0} (p q : Horizon U)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) : TimeChange U :=
  StrictMono.orderIsoOfSurjective (knotWarpMap hp hpU hq hqU)
    (strictMono_knotWarpMap hp hpU hq hqU) (surjective_knotWarpMap hp hpU hq hqU)

@[simp] lemma singleJumpTimeChange_coe {U : ℝ≥0} (p q : Horizon U)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) (t : Horizon U) :
    ((singleJumpTimeChange p q hp hpU hq hqU t : Horizon U) : ℝ) =
      knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ) := rfl

@[simp] lemma singleJumpTimeChange_p {U : ℝ≥0} (p q : Horizon U)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    singleJumpTimeChange p q hp hpU hq hqU p = q := by
  exact Subtype.ext (knotWarpCore_p hp)

private lemma knotWarpCore_deviation_le {U p q t : ℝ}
    (hp : 0 < p) (hpU : p < U) (ht : t ∈ Set.Icc (0 : ℝ) U) :
    |knotWarpCore U p q t - t| ≤ |q - p| := by
  by_cases htp : t ≤ p
  · rw [knotWarpCore_left htp]
    have hr0 : 0 ≤ t / p := div_nonneg ht.1 hp.le
    have hr1 : t / p ≤ 1 := (div_le_one hp).2 htp
    have heq : (q / p) * t - t = (t / p) * (q - p) := by
      field_simp [hp.ne']
    rw [heq, abs_mul, abs_of_nonneg hr0]
    calc
      t / p * |q - p| ≤ 1 * |q - p| :=
        mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ = |q - p| := one_mul _
  · rw [knotWarpCore_right htp]
    have hpt : p < t := lt_of_not_ge htp
    have hUp : 0 < U - p := sub_pos.mpr hpU
    have hr0 : 0 ≤ (U - t) / (U - p) := div_nonneg (sub_nonneg.mpr ht.2) hUp.le
    have hr1 : (U - t) / (U - p) ≤ 1 :=
      (div_le_one hUp).2 (sub_le_sub_left hpt.le U)
    have heq : q + ((U - q) / (U - p)) * (t - p) - t =
        ((U - t) / (U - p)) * (q - p) := by
      field_simp [sub_ne_zero.mpr hpU.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg hr0]
    calc
      (U - t) / (U - p) * |q - p| ≤ 1 * |q - p| :=
        mul_le_mul_of_nonneg_right hr1 (abs_nonneg _)
      _ = |q - p| := one_mul _

/-- Uniform time distortion of the explicit warp is at most the absolute jump
time displacement. -/
theorem timeDistortion_singleJumpTimeChange_le {U : ℝ≥0} (p q : Horizon U)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    timeDistortion (singleJumpTimeChange p q hp hpU hq hqU) ≤
      ENNReal.ofReal |(q : ℝ) - (p : ℝ)| := by
  refine iSup_le fun t => ?_
  rw [boundedEDist, edist_dist, Subtype.dist_eq, Real.dist_eq,
    singleJumpTimeChange_coe]
  exact (min_le_right _ _).trans
    (ENNReal.ofReal_le_ofReal (knotWarpCore_deviation_le hp hpU t.property))

/-- After moving `p` to `q`, two one-jump paths differ only by the supplied
left- and right-value errors. -/
theorem pathDistortion_singleJumpPath_le {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (p q : Horizon U) (l l' r r' : E)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    pathDistortion (singleJumpPath p l r) (singleJumpPath q l' r')
      (singleJumpTimeChange p q hp hpU hq hqU) ≤
        max (boundedEDist l l') (boundedEDist r r') := by
  refine iSup_le fun t => ?_
  by_cases htp : t < p
  · have he : singleJumpTimeChange p q hp hpU hq hqU t < q := by
      change knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ) < (q : ℝ)
      calc
        knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ) <
            knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (p : ℝ) :=
          strictMono_knotWarpCore hp hpU hq hqU htp
        _ = (q : ℝ) := knotWarpCore_p hp
    simp [singleJumpPath_apply, htp, he]
  · have hpt : p ≤ t := not_lt.mp htp
    have hq' : q ≤ singleJumpTimeChange p q hp hpU hq hqU t := by
      change (q : ℝ) ≤ knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ)
      calc
        (q : ℝ) = knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (p : ℝ) :=
          (knotWarpCore_p hp).symm
        _ ≤ knotWarpCore (U : ℝ) (p : ℝ) (q : ℝ) (t : ℝ) :=
          (strictMono_knotWarpCore hp hpU hq hqU).monotone hpt
    have he : ¬ singleJumpTimeChange p q hp hpU hq hqU t < q := not_lt.mpr hq'
    simp [singleJumpPath_apply, htp, he]

/-- Exact finite-error `J₁` comparison for one-jump càdlàg paths. -/
theorem j1EDist_singleJumpPath_le {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (p q : Horizon U) (l l' r r' : E)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    j1EDist (singleJumpPath p l r) (singleJumpPath q l' r') ≤
      max (ENNReal.ofReal |(q : ℝ) - (p : ℝ)|)
        (max (boundedEDist l l') (boundedEDist r r')) := by
  calc
    j1EDist (singleJumpPath p l r) (singleJumpPath q l' r') ≤
        distortion (singleJumpPath p l r) (singleJumpPath q l' r')
          (singleJumpTimeChange p q hp hpU hq hqU) := iInf_le _ _
    _ ≤ max (ENNReal.ofReal |(q : ℝ) - (p : ℝ)|)
        (max (boundedEDist l l') (boundedEDist r r')) :=
      max_le ((timeDistortion_singleJumpTimeChange_le p q hp hpU hq hqU).trans
        (le_max_left _ _)) ((pathDistortion_singleJumpPath_le p q l l' r r'
          hp hpU hq hqU).trans (le_max_right _ _))

/-- With the same values on both sides of the jump, jump-time displacement is
the entire upper bound on the `J₁` error. -/
theorem j1EDist_singleJumpPath_same_values_le {U : ℝ≥0} {E : Type*}
    [PseudoEMetricSpace E] (p q : Horizon U) (l r : E)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : 0 < (q : ℝ)) (hqU : (q : ℝ) < (U : ℝ)) :
    j1EDist (singleJumpPath p l r) (singleJumpPath q l r) ≤
      ENNReal.ofReal |(q : ℝ) - (p : ℝ)| := by
  simpa using j1EDist_singleJumpPath_le p q l l r r hp hpU hq hqU

/-- Genuine `J₁` convergence on the interior one-jump class follows from
convergence of the jump times. -/
theorem tendsto_singleJumpPath {U : ℝ≥0} {E : Type*} [PseudoEMetricSpace E]
    (p : Horizon U) (q : ℕ → Horizon U) (l r : E)
    (hp : 0 < (p : ℝ)) (hpU : (p : ℝ) < (U : ℝ))
    (hq : ∀ n, 0 < (q n : ℝ)) (hqU : ∀ n, (q n : ℝ) < (U : ℝ))
    (hlim : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (p : ℝ))) :
    Tendsto (fun n => singleJumpPath (q n) l r) atTop (𝓝 (singleJumpPath p l r)) := by
  apply tendsto_iff_edist_tendsto_0.2
  have hconst : Tendsto (fun _ : ℕ => (p : ℝ)) atTop (𝓝 (p : ℝ)) :=
    tendsto_const_nhds
  have hsub : Tendsto (fun n : ℕ => (p : ℝ) - (q n : ℝ)) atTop (𝓝 0) := by
    have h := hconst.sub hlim
    simpa only [sub_self] using h
  have hreal : Tendsto (fun n => |(p : ℝ) - (q n : ℝ)|) atTop (𝓝 0) := by
    simpa using hsub.abs
  have hof : Tendsto (fun n => ENNReal.ofReal |(p : ℝ) - (q n : ℝ)|)
      atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hreal
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
  · intro n
    exact bot_le
  · intro n
    exact j1EDist_singleJumpPath_same_values_le (q n) p l r (hq n) (hqU n) hp hpU


end
end SquareIce.FullPlaneWalk.QuenchedJ1
