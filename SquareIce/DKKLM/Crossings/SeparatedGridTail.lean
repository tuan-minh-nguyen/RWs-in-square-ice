import SquareIce.Probability.Estimates.SeparatedAnnulusGrid
import SquareIce.Probability.Estimates.SeparatedBoxGeometricTails
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
set_option warningAsError true

/-!
# The probability estimate on the annular grid

Using the separated classes and conditional geometric tails, we prove
the bound for the sum in DKKLM, arXiv:2603.06268v1, (344).
-/

open scoped BigOperators ENNReal
open Set MeasureTheory

namespace SquareIce.SeparatedAnnulusGrid

/-- The tail bound for the sum of counts over the annular grid. The
conditional geometric estimate is only used for other boxes in the
same class. -/
theorem measure_sum_annulusGrid_ge_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {m K : ℕ} (X : annulusGrid m → Ω → ℕ) (E : Set Ω)
    {q s : ℝ≥0∞} (hqs : q ≤ s ^ 2) (hs : s ≤ 1)
    (hcond : ∀ (a : annulusGrid m → ℕ) (I : Finset (annulusGrid m))
      (u : annulusGrid m), u ∉ I → (∀ v ∈ I, gridClass v.1 = gridClass u.1) →
      μ ((E ∩ {ω | ∀ v ∈ I, a v ≤ X v ω}) ∩ {ω | a u ≤ X u ω}) ≤
        q ^ a u * μ (E ∩ {ω | ∀ v ∈ I, a v ≤ X v ω})) :
    μ (E ∩ {ω | 25 * (K * m ^ 2) ≤ ∑ u, X u ω}) ≤
      25 * ((s ^ K * ((1 - s)⁻¹) ^ 20) ^ (m ^ 2) * μ E) := by
  classical
  let T := ↥(annulusGrid m)
  let e : (ZMod 5 × ZMod 5) ≃ Fin 25 := Fintype.equivFinOfCardEq card_gridClass
  let colour (u : T) := e (gridClass u.1)
  let V (j : Fin 25) := {u : T // colour u = j}
  let Y (j : Fin 25) (i : V j) : Ω → ℕ := X i.1
  have hcard (j : Fin 25) : Fintype.card (V j) ≤ 20 * m ^ 2 := calc
    _ ≤ Fintype.card T := Fintype.card_subtype_le _
    _ = _ := (Fintype.card_coe _).trans (card_annulusGrid m)
  have hsum (ω : Ω) : (∑ j, ∑ i, Y j i ω) = ∑ u, X u ω := calc
    _ = ∑ x : Σ j, V j, X x.2.1 ω := (Fintype.sum_sigma _).symm
    _ = _ := (Equiv.sigmaFiberEquiv colour).sum_comp (fun u => X u ω)
  have hstep (j : Fin 25) (a : V j → ℕ) (I : Finset (V j)) (i : V j) (hi : i ∉ I) :
      μ ((E ∩ {ω | ∀ h ∈ I, a h ≤ Y j h ω}) ∩ {ω | a i ≤ Y j i ω}) ≤
        q ^ a i * μ (E ∩ {ω | ∀ h ∈ I, a h ≤ Y j h ω}) := by
    let f : V j ↪ T := ⟨Subtype.val, Subtype.val_injective⟩
    let b (u : T) : ℕ := if hu : colour u = j then a ⟨u, hu⟩ else 0
    have hf (h : V j) : b (f h) = a h := dif_pos h.2
    have hother (v : T) (hv : v ∈ I.map f) : gridClass v.1 = gridClass (f i).1 := by
      obtain ⟨h, _, rfl⟩ := Finset.mem_map.mp hv
      exact e.injective (h.2.trans i.2.symm)
    have hI : f i ∉ I.map f := by simpa using hi
    have hE : {ω | ∀ v ∈ I.map f, b v ≤ X v ω} =
        {ω | ∀ h ∈ I, a h ≤ Y j h ω} := by
      ext ω
      constructor
      · intro h k hk
        have hv := h (f k) (Finset.mem_map.mpr ⟨k, hk, rfl⟩)
        change a k ≤ X (f k) ω
        rwa [hf k] at hv
      · intro h v hv
        obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hv
        change b (f k) ≤ Y j k ω
        rw [hf k]
        exact h k hk
    have hh := hcond b (I.map f) (f i) hI hother
    change μ ((E ∩ {ω | ∀ v ∈ I.map f, b v ≤ X v ω}) ∩
        {ω | b (f i) ≤ Y j i ω}) ≤
          q ^ b (f i) * μ (E ∩ {ω | ∀ v ∈ I.map f, b v ≤ X v ω}) at hh
    rw [hE, hf i] at hh
    exact hh
  simpa only [hsum, Nat.cast_ofNat] using
    SeparatedBoxGeometricTails.measure_partition_sum_ge_linear_threshold μ
      (p := 25) (C := 20) (K := K) (M := m ^ 2) (by decide) Y E hqs hs hcard hstep

/-- Outside-measurable threshold events satisfy the same bound on the
whole grid when each count has the stated conditional geometric estimate.
The other threshold events used in the proof are all supported on disjoint
enlarged boxes. -/
theorem measure_sum_annulusGrid_ge_le_of_exterior {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {m K : ℕ} (X : annulusGrid m → Ω → ℕ) (E : Set Ω)
    (x : ℝ × ℝ) {a : ℝ} (ha : 0 < a)
    (exterior : annulusGrid m → MeasurableSpace Ω)
    {q s : ℝ≥0∞} (hqs : q ≤ s ^ 2) (hs : s ≤ 1)
    (hE : ∀ u, MeasurableSet[exterior u] E)
    (hother : ∀ u v : annulusGrid m,
      Disjoint (enlargedGridBox x a u.1) (enlargedGridBox x a v.1) →
      ∀ k : ℕ, MeasurableSet[exterior u] {ω | k ≤ X v ω})
    (htail : ∀ (u : annulusGrid m) (k : ℕ) (A : Set Ω), MeasurableSet[exterior u] A →
      μ (A ∩ {ω | k ≤ X u ω}) ≤ q ^ k * μ A) :
    μ (E ∩ {ω | 25 * (K * m ^ 2) ≤ ∑ u, X u ω}) ≤
      25 * ((s ^ K * ((1 - s)⁻¹) ^ 20) ^ (m ^ 2) * μ E) := by
  apply measure_sum_annulusGrid_ge_le μ X E hqs hs
  intro b I u hnot hclass
  apply htail
  refine (hE u).inter ?_
  have hb : {ω | ∀ v ∈ I, b v ≤ X v ω} = ⋂ v : I, {ω | b v.1 ≤ X v.1 ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, Subtype.forall]
  rw [hb]
  exact MeasurableSet.iInter fun v => hother u v.1
    (disjoint_enlargedGridBox_of_gridClass_eq ha (hclass v.1 v.2).symm
      (fun huv => hnot (Subtype.ext huv ▸ v.2))) (b v.1)

end SquareIce.SeparatedAnnulusGrid
