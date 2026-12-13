/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Components.Geometry.ConnectedSeparatorCount
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open scoped ENNReal

namespace SquareIce.Components

private theorem measure_eq_zero_of_count_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (event : ι → Set Ω) (p : ℝ≥0∞)
    (hp : p ≠ ∞) (C : ℕ) (indices : ℕ → Finset ι)
    (hsize : ∀ n, (indices n).card = (n + 1) ^ 2)
    (hmeasurable : ∀ i, MeasurableSet (event i))
    (hequal : ∀ i, μ (event i) = p)
    (hcount : ∀ (n : ℕ) (ω : Ω), (@Finset.filter ι (fun i => ω ∈ event i)
      (Classical.decPred _) (indices n)).card ≤ C * (n + 1)) :
    p = 0 := by
  classical
  let f (i : ι) := (event i).indicator (1 : Ω → ℝ≥0∞)
  have hfinite (n : ℕ) : (((n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * p ≤
      ((C * (n + 1) : ℕ) : ℝ≥0∞) := by
    calc
      (((n + 1 : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * p = ∑ i ∈ indices n, μ (event i) := by
        simp [hequal, hsize, nsmul_eq_mul]
      _ = ∫⁻ ω, ∑ i ∈ indices n, f i ω ∂μ := by
        rw [lintegral_finsetSum (f := f) _
          (fun i _ => measurable_const.indicator (hmeasurable i))]
        exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hmeasurable i)).symm
      _ ≤ ∫⁻ _, ((C * (n + 1) : ℕ) : ℝ≥0∞) ∂μ := by
        refine lintegral_mono fun ω => ?_
        simpa only [f, Set.indicator_apply, Pi.one_apply, Finset.sum_boole, Nat.cast_le] using
          (show (((indices n).filter (fun i => ω ∈ event i)).card : ℝ≥0∞) ≤
            ((C * (n + 1) : ℕ) : ℝ≥0∞) by exact_mod_cast hcount n ω)
      _ = ((C * (n + 1) : ℕ) : ℝ≥0∞) := by rw [lintegral_const, measure_univ, mul_one]
  by_contra hzero
  have hpPos : 0 < p.toReal := ENNReal.toReal_pos hzero hp
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / p.toReal)
  have hbig : (C : ℝ) < (n + 1 : ℝ) * p.toReal := by
    apply (div_lt_iff₀ hpPos).mp
    exact hn.trans (by linarith)
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hfinite n)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h
  push_cast at h
  have hmul := mul_lt_mul_of_pos_right hbig (show (0 : ℝ) < n + 1 by positivity)
  nlinarith

private noncomputable def boxFaces (r : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Finset.Icc (-(r : ℤ)) (r : ℤ))

private theorem mem_boxFaces_iff {r : ℕ} {v : ℤ × ℤ} :
    v ∈ boxFaces r ↔
      (-(r : ℤ) ≤ v.1 ∧ v.1 ≤ r) ∧ (-(r : ℤ) ≤ v.2 ∧ v.2 ≤ r) := by
  simp only [boxFaces, Finset.mem_product, Finset.mem_Icc]

private theorem boxFaces_subset_succ (r : ℕ) : boxFaces r ⊆ boxFaces (r + 1) := by
  intro v hv
  rw [mem_boxFaces_iff] at hv ⊢
  omega

private theorem boxFaces_card (r : ℕ) : (boxFaces r).card = (2 * r + 1) ^ 2 := by
  have hcard : (Finset.Icc (-(r : ℤ)) (r : ℤ)).card = 2 * r + 1 := by
    rw [Int.card_Icc]
    omega
  simp only [boxFaces, Finset.card_product, hcard, pow_two]

private theorem boxFaces_boundary_card (r : ℕ) :
    (boxFaces (r + 1) \ boxFaces r).card = 8 * (r + 1) := by
  have h := Finset.card_sdiff_add_card_eq_card (boxFaces_subset_succ r)
  rw [boxFaces_card r, boxFaces_card (r + 1)] at h
  nlinarith

private theorem not_mem_boxFaces_inner_of_adj
    {r : ℕ} {a b : ℤ × ℤ} (hb : b ∉ boxFaces (r + 1))
    (h₁ : -1 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ 1)
    (h₂ : -1 ≤ b.2 - a.2 ∧ b.2 - a.2 ≤ 1) : a ∉ boxFaces r := by
  rw [mem_boxFaces_iff] at hb ⊢
  omega

/-- The translate of the vertex set by the indicated displacement. -/
def translateVertices (z : ℤ × ℤ) (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  (fun v => v + z) '' S

private theorem index_eq_of_add_mul_eq {r step : ℕ} {a b : ℤ} {i j : ℕ}
    (ha : -(r : ℤ) ≤ a ∧ a ≤ r) (hb : -(r : ℤ) ≤ b ∧ b ≤ r)
    (hstep : 2 * r < step)
    (hab : a + (step : ℤ) * i = b + (step : ℤ) * j) :
    i = j := by
  have h (i j : ℕ) (hij : i < j) : (step : ℤ) * i + step ≤ (step : ℤ) * j := by
    have hij' : (i : ℤ) + 1 ≤ j := by omega
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left hij' (show 0 ≤ (step : ℤ) by positivity)
  rcases lt_trichotomy i j with hij | hij | hji
  · have := h i j hij
    omega
  · exact hij
  · have := h j i hji
    omega

/-- Under a law invariant by even translations, a specified finite connected
set almost surely does not separate three infinite components of its original
component. An event at each translate can specify any measurable witness of
this separation. The edge assumption allows diagonal as well as axis-aligned
edges in the integer coordinates. -/
theorem measure_eq_zero_of_threeInfiniteBranches {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : Ω → SimpleGraph (ℤ × ℤ))
    (hstep : ∀ ω {u v}, (G ω).Adj u v →
      (-1 ≤ v.1 - u.1 ∧ v.1 - u.1 ≤ 1) ∧ (-1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 1))
    (S : Set (ℤ × ℤ)) (r : ℕ)
    (hS : ∀ v ∈ S, (-(r : ℤ) ≤ v.1 ∧ v.1 ≤ r) ∧ (-(r : ℤ) ≤ v.2 ∧ v.2 ≤ r))
    (event : ℤ × ℤ → Set Ω)
    (hmeasurable : ∀ z, MeasurableSet (event z))
    (hstationary : ∀ x y : ℤ, μ (event (2 * x, 2 * y)) = μ (event 0))
    (hbranch : ∀ z ω, ω ∈ event z → Nonempty (ThreeInfiniteBranches (G ω)
      (translateVertices z S))) :
    μ (event 0) = 0 := by
  classical
  let step := 2 * (2 * r + 1)
  let offset (i : ℕ × ℕ) : ℤ × ℤ := ((step : ℤ) * i.1, (step : ℤ) * i.2)
  let radius (n : ℕ) := step * n + r
  let indices (n : ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hsep {i j : ℕ × ℕ} (hij : i ≠ j) :
      Disjoint (translateVertices (offset i) S) (translateVertices (offset j) S) := by
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ => hij ?_
    obtain ⟨a, ha, rfl⟩ := hv₁
    obtain ⟨b, hb, hab⟩ := hv₂
    have ha' := hS a ha
    have hb' := hS b hb
    have hd : 2 * r < step := by dsimp [step]; omega
    exact Prod.ext
      (index_eq_of_add_mul_eq ha'.1 hb'.1 hd (congrArg Prod.fst hab.symm))
      (index_eq_of_add_mul_eq ha'.2 hb'.2 hd (congrArg Prod.snd hab.symm))
  have hinside {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ indices n) :
      translateVertices (offset i) S ⊆ (boxFaces (radius n) : Set (ℤ × ℤ)) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := hv
    have ha' := hS a ha
    have hi' : i.1 ≤ n ∧ i.2 ≤ n := by simpa [indices, Nat.lt_succ_iff] using hi
    have h₁ := mul_le_mul_of_nonneg_left (show (i.1 : ℤ) ≤ n by omega)
      (show 0 ≤ (step : ℤ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (show (i.2 : ℤ) ≤ n by omega)
      (show 0 ≤ (step : ℤ) by positivity)
    have h₁' : 0 ≤ (step : ℤ) * i.1 := by positivity
    have h₂' : 0 ≤ (step : ℤ) * i.2 := by positivity
    refine mem_boxFaces_iff.mpr ?_
    simp only [offset, radius, Nat.cast_add, Nat.cast_mul, Prod.fst_add, Prod.snd_add]
    omega
  refine measure_eq_zero_of_count_bound μ (fun i => event (offset i)) (μ (event 0))
    (measure_ne_top _ _) (8 * (step + r + 1)) indices ?_ (fun i => hmeasurable (offset i)) ?_ ?_
  · intro n
    simp [indices, pow_two]
  · intro i
    simpa only [offset, step, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      mul_assoc] using
      hstationary (((2 : ℤ) * r + 1) * i.1) (((2 : ℤ) * r + 1) * i.2)
  · intro n ω
    let selected := (indices n).filter fun i => ω ∈ event (offset i)
    let outer := boxFaces (radius n + 1)
    let boundary := outer \ boxFaces (radius n)
    have hboundary : boundary.Nonempty := Finset.card_pos.mp (by
      rw [boxFaces_boundary_card (radius n)]
      positivity)
    have hcross {a b} (ha : a ∈ outer) (hb : b ∉ outer) (hab : (G ω).Adj a b) :
        a ∈ boundary :=
      Finset.mem_sdiff.mpr ⟨ha, not_mem_boxFaces_inner_of_adj hb (hstep ω hab).1 (hstep ω hab).2⟩
    let witness (i : ℕ × ℕ) (hi : i ∈ selected) :
        ThreeBranchSeparator (deleteVertices (G ω) (outer : Set (ℤ × ℤ))ᶜ) boundary :=
      ((hbranch (offset i) ω (Finset.mem_filter.mp hi).2).some).toThreeBranchSeparator
        outer boundary (fun _ h => boxFaces_subset_succ _ (hinside (Finset.mem_filter.mp hi).1 h))
        (Set.disjoint_left.mpr fun _ hv hb =>
          (Finset.mem_sdiff.mp hb).2 (hinside (Finset.mem_filter.mp hi).1 hv)) hcross
    have hcount := ThreeBranchSeparator.card_lt_card_boundary selected witness hboundary
      (fun _ _ _ _ hij => hsep hij)
    change selected.card ≤ 8 * (step + r + 1) * (n + 1)
    change selected.card < (boxFaces (radius n + 1) \ boxFaces (radius n)).card at hcount
    rw [boxFaces_boundary_card] at hcount
    dsimp [radius] at hcount
    nlinarith

end SquareIce.Components
