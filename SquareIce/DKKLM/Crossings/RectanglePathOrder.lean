import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

/-! # Order of disjoint rectangle crossings

We prove the order preservation used when passing between the sides of
the rectangles in DKKLM, arXiv:2603.06268v1, (339). If two paths
reverse order, the two routes around the parameter square give different
real lifts of the angle of their difference.
-/

open Set
open scoped unitInterval Real

namespace SquareIce

private def upperParameter (t : I) : I :=
  ⟨min (2 * (t : ℝ)) 1, le_min (by nlinarith [t.property.1]) (by norm_num), min_le_right _ _⟩

private def lowerParameter (t : I) : I :=
  ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _,
    max_le (by linarith [t.property.2]) (by norm_num)⟩

private theorem continuous_upperParameter : Continuous upperParameter :=
  Continuous.subtype_mk (by fun_prop) _

private theorem continuous_lowerParameter : Continuous lowerParameter :=
  Continuous.subtype_mk (by fun_prop) _

private theorem upperParameter_one_or_lowerParameter_zero (t : I) :
    upperParameter t = 1 ∨ lowerParameter t = 0 := by
  rcases le_total 1 (2 * (t : ℝ)) with h | h
  · exact Or.inl (Subtype.ext (min_eq_right h))
  · exact Or.inr (Subtype.ext (max_eq_right (by linarith)))

private def rightParameterPath : Path ((0 : I), (0 : I)) (1, 1) :=
  ⟨⟨fun t => (upperParameter t, lowerParameter t),
    continuous_upperParameter.prodMk continuous_lowerParameter⟩,
    by ext <;> norm_num [upperParameter, lowerParameter],
    by ext <;> norm_num [upperParameter, lowerParameter]⟩

private def leftParameterPath : Path ((0 : I), (0 : I)) (1, 1) :=
  ⟨⟨fun t => (lowerParameter t, upperParameter t),
    continuous_lowerParameter.prodMk continuous_upperParameter⟩,
    by ext <;> norm_num [upperParameter, lowerParameter],
    by ext <;> norm_num [upperParameter, lowerParameter]⟩

private theorem homotopic_parameterPaths : Path.Homotopic rightParameterPath leftParameterPath := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

private theorem complex_mem_slitPlane_of_nonneg_re {z : ℂ} (hz : z ≠ 0)
    (hr : 0 ≤ z.re) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  exact hz (Complex.ext (le_antisymm h.1 hr) h.2)

/-- Disjoint continuous paths that traverse the same horizontal strip
    preserve their order on the two vertical sides. -/
theorem endpoint_order_of_disjoint_horizontal_paths
    {p₀ p₁ q₀ q₁ : ℝ × ℝ} (p : Path p₀ p₁) (q : Path q₀ q₁)
    {a b : ℝ} (hp₀ : p₀.1 = a) (hq₀ : q₀.1 = a)
    (hp₁ : p₁.1 = b) (hq₁ : q₁.1 = b)
    (hp : ∀ t, (p t).1 ∈ Icc a b) (hq : ∀ t, (q t).1 ∈ Icc a b)
    (hdisj : Disjoint (range p) (range q))
    (hstart : p₀.2 < q₀.2) : p₁.2 < q₁.2 := by
  by_contra! hend
  have hneq : p₁ ≠ q₁ := by
    intro he
    exact Set.disjoint_left.mp hdisj ⟨1, p.target⟩ ⟨1, q.target.trans he.symm⟩
  have hrev : q₁.2 < p₁.2 := by
    refine lt_of_le_of_ne hend fun e => hneq (Prod.ext (hp₁.trans hq₁.symm) e.symm)
  let F (st : I × I) : ℂ :=
    ((p st.1).1 - (q st.2).1 : ℝ) + ((p st.1).2 - (q st.2).2 : ℝ) * Complex.I
  have hF : Continuous F := by unfold F; fun_prop
  have hFre (st : I × I) : (F st).re = (p st.1).1 - (q st.2).1 := by simp [F]
  have hFim (st : I × I) : (F st).im = (p st.1).2 - (q st.2).2 := by simp [F]
  have hFne (st : I × I) : F st ≠ 0 := by
    intro h0
    have hEq : p st.1 = q st.2 := by
      apply Prod.ext <;> apply sub_eq_zero.mp
      · rw [← hFre, h0, Complex.zero_re]
      · rw [← hFim, h0, Complex.zero_im]
    exact Set.disjoint_left.mp hdisj ⟨st.1, rfl⟩ ⟨st.2, hEq.symm⟩
  have hright (t : I) : F (rightParameterPath t) ∈ Complex.slitPlane := by
    apply complex_mem_slitPlane_of_nonneg_re (hFne _)
    rw [hFre]
    change 0 ≤ (p (upperParameter t)).1 - (q (lowerParameter t)).1
    rcases upperParameter_one_or_lowerParameter_zero t with h | h
    · rw [h, p.target, hp₁]
      exact sub_nonneg.mpr (hq _).2
    · rw [h, q.source, hq₀]
      exact sub_nonneg.mpr (hp _).1
  have hleft (t : I) : -F (leftParameterPath t) ∈ Complex.slitPlane := by
    apply complex_mem_slitPlane_of_nonneg_re (neg_ne_zero.mpr (hFne _))
    rw [Complex.neg_re, hFre, neg_sub]
    change 0 ≤ (q (upperParameter t)).1 - (p (lowerParameter t)).1
    rcases upperParameter_one_or_lowerParameter_zero t with h | h
    · rw [h, q.target, hq₁]
      exact sub_nonneg.mpr (hp _).2
    · rw [h, p.source, hp₀]
      exact sub_nonneg.mpr (hq _).1
  let A : C(I × I, Real.Angle) :=
    ⟨fun st => ((F st).arg : Real.Angle), continuous_iff_continuousAt.mpr
      fun st => (Complex.continuousAt_arg_coe_angle (hFne st)).comp hF.continuousAt⟩
  let u : C(I, ℝ) := ⟨fun t => (F (rightParameterPath t)).arg,
    Complex.continuousOn_arg.comp_continuous (hF.comp rightParameterPath.continuous) hright⟩
  let v : C(I, ℝ) := ⟨fun t => (-F (leftParameterPath t)).arg - π,
    (Complex.continuousOn_arg.comp_continuous (hF.comp leftParameterPath.continuous).neg hleft).sub
      continuous_const⟩
  have hu_lift : ((↑) : ℝ → Real.Angle) ∘ u = A.comp rightParameterPath.toContinuousMap := rfl
  have hv_lift : ((↑) : ℝ → Real.Angle) ∘ v = A.comp leftParameterPath.toContinuousMap := by
    funext t
    change (((-F (leftParameterPath t)).arg - π : ℝ) : Real.Angle) =
      ((F (leftParameterPath t)).arg : Real.Angle)
    rw [Real.Angle.coe_sub, Complex.arg_neg_coe_angle (hFne _), add_sub_cancel_right]
  have hu₀ : u 0 = -(π / 2) := by
    apply Complex.arg_eq_neg_pi_div_two_iff.mpr
    rw [hFre, hFim, rightParameterPath.source, p.source, q.source, hp₀, hq₀, sub_self]
    exact ⟨rfl, sub_neg.mpr hstart⟩
  have hu₁ : u 1 = π / 2 := by
    apply Complex.arg_eq_pi_div_two_iff.mpr
    rw [hFre, hFim, rightParameterPath.target, p.target, q.target, hp₁, hq₁, sub_self]
    exact ⟨rfl, sub_pos.mpr hrev⟩
  have hv₀ : v 0 = -(π / 2) := by
    have harg : (-F (leftParameterPath 0)).arg = π / 2 := by
      apply Complex.arg_eq_pi_div_two_iff.mpr
      rw [Complex.neg_re, Complex.neg_im, hFre, hFim, leftParameterPath.source,
        p.source, q.source, hp₀, hq₀, sub_self, neg_zero, neg_sub]
      exact ⟨rfl, sub_pos.mpr hstart⟩
    change (-F (leftParameterPath 0)).arg - π = _
    rw [harg]
    ring
  have hv₁ : v 1 = -(π / 2) - π := by
    have harg : (-F (leftParameterPath 1)).arg = -(π / 2) := by
      apply Complex.arg_eq_neg_pi_div_two_iff.mpr
      rw [Complex.neg_re, Complex.neg_im, hFre, hFim, leftParameterPath.target,
        p.target, q.target, hp₁, hq₁, sub_self, neg_zero, neg_sub]
      exact ⟨rfl, sub_neg.mpr hrev⟩
    change (-F (leftParameterPath 1)).arg - π = _
    rw [harg]
  let cov : IsCoveringMap ((↑) : ℝ → Real.Angle) := AddCircle.isCoveringMap_coe (2 * π)
  have hu_init : (A.comp rightParameterPath.toContinuousMap) 0 = (↑(-(π / 2)) : Real.Angle) :=
    (congrFun hu_lift 0).symm.trans (congrArg _ hu₀)
  have hv_init : (A.comp leftParameterPath.toContinuousMap) 0 = (↑(-(π / 2)) : Real.Angle) :=
    (congrFun hv_lift 0).symm.trans (congrArg _ hv₀)
  have hHomotopic := ContinuousMap.HomotopicRel.comp_continuousMap homotopic_parameterPaths A
  have hfinish := cov.liftPath_apply_one_eq_of_homotopicRel hHomotopic _ hu_init hv_init
  rw [← (cov.eq_liftPath_iff' hu_init).mpr ⟨hu_lift, hu₀⟩,
    ← (cov.eq_liftPath_iff' hv_init).mpr ⟨hv_lift, hv₀⟩, hu₁, hv₁] at hfinish
  linarith [Real.pi_pos]

/-- The order of a disjoint family on either of the two opposite sides
determines the order on the other side. -/
theorem strictMono_target_iff_source_of_disjoint_horizontal_paths
    {ι : Type*} [Preorder ι] {p q : ι → ℝ × ℝ} (γ : ∀ i, Path (p i) (q i))
    {a b : ℝ} (hstart : ∀ i, (p i).1 = a) (hend : ∀ i, (q i).1 = b)
    (hbetween : ∀ i t, (γ i t).1 ∈ Icc a b)
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j)))) :
    StrictMono (fun i => (q i).2) ↔ StrictMono (fun i => (p i).2) := by
  constructor
  · intro h i j hij
    rcases lt_trichotomy (p i).2 (p j).2 with hlt | heq | hgt
    · exact hlt
    · have he : p i = p j := Prod.ext ((hstart i).trans (hstart j).symm) heq
      exact False.elim
        (Set.disjoint_left.mp (hdisj hij.ne) ⟨0, (γ i).source⟩ ⟨0, (γ j).source.trans he.symm⟩)
    · have hrev := endpoint_order_of_disjoint_horizontal_paths (γ j) (γ i)
        (hstart j) (hstart i) (hend j) (hend i) (hbetween j) (hbetween i) (hdisj hij.ne.symm) hgt
      exact False.elim (hrev.not_gt (h hij))
  · intro h i j hij
    exact endpoint_order_of_disjoint_horizontal_paths (γ i) (γ j)
      (hstart i) (hstart j) (hend i) (hend j) (hbetween i) (hbetween j) (hdisj hij.ne) (h hij)

end SquareIce
