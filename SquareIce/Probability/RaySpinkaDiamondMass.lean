import SquareIce.Probability.RaySpinkaDiamondCount
import SquareIce.Probability.RaySpinkaSourceDiamonds
import SquareIce.TorusLimit.CommonLimit.MaximalColoringEntropy
import SquareIce.TorusLimit.Entropy.BoxEntropy

/-! # Probabilities of prescribed colourings in a square

We adapt Galvin, Kahn, Randall and Sorkin,
[§5, Lemma 5.1 and (31)–(34)](https://arxiv.org/html/1210.4232v1#S5.E31).
We delete the edges joining the square to its exterior and prescribe the
alternating colours at both ends of each deleted edge. For a square of
side length `m + 1` we prescribe at most `8 * (m + 1)` colours. We can then restore every
deleted edge without violating properness.
-/

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory
open SquareIce.RaySpinkaFiniteRectangles
open SquareIce.TorusLimit.Entropy SquareIce.TorusLimit.M7 SquareIce.TorusLimit.FiniteEntropy

namespace SquareIce.RaySpinka.ProtectedIteration.SourceProcess

open FiniteHeight FiniteNativeLawBridge

noncomputable section

private abbrev square (m : ℕ) := Rectangle (m : ℤ) (m : ℤ)

private lemma mem_square_iff {m : ℕ} {v : ℤ × ℤ} :
    v ∈ square m ↔ 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v.1 ≤ (m : ℤ) ∧ v.2 ≤ (m : ℤ) := by
  simp only [square, Rectangle, Set.mem_Icc, Prod.le_def, and_assoc]

private def layers (m : ℕ) : Finset (ℤ × ℤ) :=
  let I := Finset.Icc (0 : ℤ) (m : ℤ)
  let J : Finset ℤ := {-1, 0, (m : ℤ), (m : ℤ) + 1}
  (I ×ˢ J) ∪ (J ×ˢ I)

private lemma card_layers (m : ℕ) : (layers m).card ≤ 8 * (m + 1) := by
  let I := Finset.Icc (0 : ℤ) (m : ℤ)
  let J : Finset ℤ := {-1, 0, (m : ℤ), (m : ℤ) + 1}
  have hI : I.card = m + 1 := by simp [I, Int.card_Icc]
  have hJ : J.card ≤ 4 := Finset.card_le_four
  refine (Finset.card_union_le (I ×ˢ J) (J ×ˢ I)).trans ?_
  rw [Finset.card_product, Finset.card_product, hI]
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ hJ) (Nat.mul_le_mul_right _ hJ)).trans
    (by omega)

private lemma crossing_mem {m : ℕ} {v w : ℤ × ℤ} (h : ColoringAdjacent v w)
    (hne : ¬(v ∈ square m ↔ w ∈ square m)) : v ∈ layers m ∧ w ∈ layers m := by
  simp only [mem_square_iff] at hne
  rcases h with h | h | h | h <;>
    simp only [east, north, Prod.ext_iff] at h <;>
    simp only [layers, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_insert, Finset.mem_singleton] <;> omega

private def cut (D : Finset (ℤ × ℤ)) (m : ℕ) : FiniteColoringModel D where
  Adj v w := ColoringAdjacent v.1 w.1 ∧ (v.1 ∈ square m ↔ w.1 ∈ square m)
  frozen := internalBoundary D
  boundary v := alternatingColor 0 1 v.1

private lemma card_cut (D : Finset (ℤ × ℤ)) (m : ℕ) :
    Fintype.card (Coloring (cut D m)) ≤
      3 ^ (8 * (m + 1)) * Fintype.card (Coloring (squareLatticeModel D 0 1)) := by
  classical
  let S := Finset.univ.filter fun v : D => v.1 ∈ layers m
  have hS : S.card ≤ 8 * (m + 1) := by
    apply le_trans _ (card_layers m)
    exact Finset.card_le_card_of_injOn Subtype.val
      (fun v hv => (Finset.mem_filter.mp hv).2) Subtype.val_injective.injOn
  have hsymm (v w : D) (h : (cut D m).Adj v w) : (cut D m).Adj w v := by
    refine ⟨?_, h.2.symm⟩
    have := h.1
    unfold ColoringAdjacent at this ⊢
    grind
  have hpar (x v w : D) (h : (cut D m).Adj v w) :
      (cut D m).boundary v = (cut D m).boundary x ↔
      (cut D m).boundary w ≠ (cut D m).boundary x := by
    simp only [cut, alternatingColor, evenVertex_iff_not_of_adjacent h.1]
    by_cases hx : EvenVertex x.1 <;> by_cases hw : EvenVertex w.1 <;> simp [hx, hw]
  let f (c : (cut D m).Pinned S) : Coloring (squareLatticeModel D 0 1) :=
    ⟨c.1.1, by
      refine ⟨?_, c.1.2.2⟩
      intro v w hvw
      by_cases hh : v.1 ∈ square m ↔ w.1 ∈ square m
      · exact c.1.2.1 v w ⟨hvw, hh⟩
      obtain ⟨hv, hw⟩ := crossing_mem hvw hh
      rw [c.2 v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩),
          c.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)]
      exact alternatingColor_ne_of_adjacent (by decide : (0 : ZMod 3) ≠ 1) hvw⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (Subtype.ext
      (congrArg (fun c : Coloring (squareLatticeModel D 0 1) => c.1) h))
  exact ((cut D m).card_le_three_pow_mul_card_pinned hsymm hpar S).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hS) (Fintype.card_le_of_injective f hf))

private lemma square_mem (m n : ℕ) (hmn : m ≤ n) {v : ℤ × ℤ} (hv : v ∈ square m) :
    v ∈ largeSourceDomain 0 n := by
  obtain ⟨_, _, _, _⟩ := mem_square_iff.mp hv
  rw [largeSourceDomain, mem_diamond_iff_latticeRadius, latticeRadius]
  omega

private lemma frozen_outside (m n : ℕ) (hmn : m ≤ n)
    (v : largeSourceDomain 0 n) (hv : v ∈ internalBoundary (largeSourceDomain 0 n)) :
    v.1 ∉ square m := by
  intro h
  obtain ⟨_, _, _, _⟩ := mem_square_iff.mp h
  rw [mem_internalBoundary] at hv
  simp only [largeSourceDomain, mem_diamond_iff_latticeRadius,
    latticeRadius, east, north, west, south] at hv
  omega

open scoped Classical in
private lemma card_fibre_mul_box_le (m n : ℕ) (hmn : m ≤ n) (τ : BoxColoring m) :
    let D := largeSourceDomain 0 n
    let A := extendedProperColoring D ⁻¹' (boxRestriction m ⁻¹' {τ})
    Fintype.card A * Fintype.card (BoxColoring m) ≤ Fintype.card (Coloring (cut D m)) := by
  intro D A
  let fill (p : A × BoxColoring m) (v : D) : ZMod 3 :=
    if h : v.1 ∈ square m then p.2.1 ⟨v.1, h⟩ else p.1.1.1 v
  let f (p : A × BoxColoring m) : Coloring (cut D m) :=
    ⟨fill p, by
      constructor
      · intro v w h
        by_cases hv : v.1 ∈ square m
        · have hw := h.2.mp hv
          simp only [fill, dif_pos hv, dif_pos hw]
          exact p.2.2 h.1
        · have hw := mt h.2.mpr hv
          simp only [fill, dif_neg hv, dif_neg hw]
          exact p.1.1.2.1 _ _ h.1
      · intro v hv
        have hout := frozen_outside m n hmn v hv
        simp only [fill, dif_neg hout]
        exact p.1.1.2.2 _ hv⟩
  have hτ (c : A) (v : D) (hv : v.1 ∈ square m) : c.1.1 v = τ.1 ⟨v.1, hv⟩ := by
    have he : boxRestriction m (extendedProperColoring D c.1) = τ := c.2
    have h := congrFun (congrArg (fun b : BoxColoring m => b.1) he) ⟨v.1, hv⟩
    simpa only [boxRestriction, extendedProperColoring, extendColor, dif_pos v.2] using h
  have hf : Function.Injective f := by
    intro p q he
    have hh (v : D) : fill p v = fill q v :=
      congrFun (congrArg (fun c : Coloring (cut D m) => c.1) he) v
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext v
      by_cases hv : v.1 ∈ square m
      · exact (hτ p.1 v hv).trans (hτ q.1 v hv).symm
      · simpa only [fill, dif_neg hv] using hh v
    · apply Subtype.ext
      funext z
      have hz : z.1 ∈ square m := z.2
      simpa only [fill, dif_pos hz] using hh ⟨z.1, square_mem m n hmn hz⟩
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f hf

/-- Galvin–Kahn–Randall–Sorkin, (32), for the centred diamonds with even
radius and the square with vertices in `{0,…,m}²`. -/
theorem measureMass_boxLaw_largeSourceDomain_le (m n : ℕ) (hmn : m ≤ n) (τ : BoxColoring m) :
    measureMass (boxLaw (extendedColoringProbability (largeSourceDomain 0 n)) m) τ ≤
      (3 : ℝ) ^ (8 * (m + 1)) / (Fintype.card (BoxColoring m) : ℝ) := by
  classical
  let D := largeSourceDomain 0 n
  let A := extendedProperColoring D ⁻¹' (boxRestriction m ⁻¹' {τ})
  let _ : Nonempty (BoxColoring m) := ⟨τ⟩
  let _ : Nonempty (Coloring (squareLatticeModel D 0 1)) :=
    squareLatticeColoringNonempty D (by decide)
  have hcard : Fintype.card A * Fintype.card (BoxColoring m) ≤
      3 ^ (8 * (m + 1)) * Fintype.card (Coloring (squareLatticeModel D 0 1)) :=
    (card_fibre_mul_box_le m n hmn τ).trans (card_cut D m)
  rw [measureMass, boxLaw_toMeasure, map_measureReal_apply (measurable_boxRestriction m)
    (measurableSet_singleton τ)]
  change ((extendedColoringLaw D).toMeasure (boxRestriction m ⁻¹' {τ})).toReal ≤ _
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _
    (measurable_boxRestriction m (measurableSet_singleton τ)), extendedColoringLaw,
    PMF.toOuterMeasure_map_apply, squareLatticeUniformLaw,
    PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast hcard

open Filter Topology SquareIce.InfiniteVolume

/-- The entropy deficit on a square of side length `m+1` is at most
`8 * (m+1) * log 3`, uniformly in the size of the larger diamond. -/
theorem diamond_limit_entropy_lower
    {μ : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    (m : ℕ) :
    boxLogCount m - 8 * ((m : ℝ) + 1) * Real.log 3 ≤ probabilityEntropy (boxLaw μ m) := by
  refine ge_of_tendsto (tendsto_probabilityEntropy_boxLaw hlim m) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have h := neg_log_le_probabilityEntropy_of_le _ (measureMass_boxLaw_largeSourceDomain_le m n hn)
  have hcard : (Fintype.card (BoxColoring m) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_boxColoring_pos m)).ne'
  rw [Real.log_div (by positivity) hcard, Real.log_pow] at h
  push_cast at h
  simpa only [boxLogCount, neg_sub] using h

/-- A stationary weak limit of the finite uniform diamond laws has
maximal entropy. -/
theorem isMaxEntropyColoringLaw_diamond_limit
    {μ : ProbabilityMeasure ProperColoring}
    (hlim : Tendsto (fun n => extendedColoringProbability (largeSourceDomain 0 n)) atTop (𝓝 μ))
    (hstat : ∀ z, MeasurePreserving (nativeColorTranslate z)
      (μ : Measure ProperColoring) (μ : Measure ProperColoring)) :
    IsMaxEntropyColoringLaw boxTopologicalEntropy μ := by
  apply isMaxEntropyColoringLaw_of_tendsto (ν := fun _ : ℕ => μ)
    (n := id) (L := fun m => boxLogCount m - 8 * ((m : ℝ) + 1) * Real.log 3)
    tendsto_const_nhds tendsto_id (fun _ => hstat) (diamond_limit_entropy_lower hlim)
  have hN : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_boxEntropyRatio.sub (hN.const_div_atTop (8 * Real.log 3))
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun m => ?_)
  simp only [boxEntropyRatio, id_eq, Nat.cast_add, Nat.cast_one]
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp

end
end SquareIce.RaySpinka.ProtectedIteration.SourceProcess
