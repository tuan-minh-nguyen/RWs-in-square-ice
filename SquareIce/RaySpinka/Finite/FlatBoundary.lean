import SquareIce.DKKLM.Annulus.SpinSupport
import SquareIce.DKKLM.Plane.SpinLimit
import SquareIce.RaySpinka.Estimates.SurroundingLoop
import SquareIce.TorusLimit.TorusHeightRepresentatives

set_option autoImplicit false
set_option warningAsError true

/-!
# Constant height on the boundary of an even box

We prescribe positive spins on the even boundary of the box. At sites
at lattice distance two the heights then agree. Walking along the four
sides we prove that the boundary height is constant, including at the
corners. We also check that this event has positive probability and is
measurable in the exterior of any annulus in the smaller box.
-/

open Filter MeasureTheory
open SquareIce InfiniteVolume TorusLimit
open TorusLimit.Entropy TorusLimit.M7 TorusLimit.CommonLimitConstruction
open TorusLimit.DKKLMAuxiliary.PlaneExterior TorusLimit.DKKLMAuxiliary.PlaneExterior.Client

namespace SquareIce.RaySpinka.SelectedZero

open MaximalEvenDomain
open scoped Classical

/-- The positive even-spin event on the internal boundary. -/
def flatBoundary (k : ℕ) : Set PlaneSpinState :=
  planePatternCell (bd (evenBox k)) (fun _ => true)

variable {k : ℕ} {s : PlaneSpinState} {v w : Lattice}

theorem flatBoundary_spin (hs : s ∈ flatBoundary k) (hv : v ∈ bd (evenBox k)) :
    evenSpin (planeHeight s) v = 1 := by
  have h : planeSpin s v = true := congrFun hs ⟨v, hv⟩
  exact of_decide_eq_true h

theorem even_of_mem_bd_evenBox (hv : v ∈ bd (evenBox k)) : EvenFace v := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
  exact evenBox_boundary k u hu

theorem flatBoundary_pos (H : RectangularTorusLimitInput)
    (U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy) (k : ℕ) :
    0 < (planeSpinLaw H.law : Measure PlaneSpinState).real (flatBoundary k) := by
  have h := inv_pow_mul_le_planePatternCell_inter_exterior_of_tendsto_e8Sequence
    (φ := id) tendsto_id (tendsto_e8Sequence_planeSpinLaw H U) (bd (evenBox k))
    (fun _ hv => even_of_mem_bd_evenBox hv) (fun _ => true) MeasurableSet.univ
  rw [Set.preimage_univ, Set.univ_inter, probReal_univ, mul_one] at h
  exact lt_of_lt_of_le (by positivity) h

theorem outside_of_mem_bd_evenBox (hk : 2 ≤ k) (hv : v ∈ bd (evenBox k)) :
    v ∉ vertexBox 0 (k - 2) := by
  apply DiagonalLoop.outside_inner_box hv
  simpa only [show k - 2 + 1 + 1 = k by omega] using inner_evenBox (k - 2 + 1)

theorem flatBoundary_exterior {r : ℕ} {z : Lattice} {R : ℝ} (hk : 2 ≤ k)
    (hR : R ≤ (r : ℝ)) (hsub : vertexBox z r ⊆ vertexBox 0 (k - 2)) :
    MeasurableSet[annulusExteriorSigma (annulusEvenFaces (Pick.toReal z) 0 R)]
      (flatBoundary k) := by
  let D := annulusEvenFaces (Pick.toReal z) 0 R
  have avoids (v : Lattice) (hv : v ∈ bd (evenBox k)) : v ∉ D := by
    intro h
    apply outside_of_mem_bd_evenBox hk hv
    apply hsub
    have hd := ((mem_annulusEvenFaces _ _ _ _).mp h).2.2.trans hR
    simp only [Pick.toReal, Prod.dist_eq, Real.dist_eq, max_le_iff, abs_le] at hd
    have h₁ : - (r : ℤ) ≤ v.1 - z.1 ∧ v.1 - z.1 ≤ (r : ℤ) := by exact_mod_cast hd.1
    have h₂ : - (r : ℤ) ≤ v.2 - z.2 ∧ v.2 - z.2 ≤ (r : ℤ) := by exact_mod_cast hd.2
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
    omega
  let j (v : bd (evenBox k)) : {v : Lattice // EvenFace v ∧ v ∉ D} :=
    ⟨v.1, even_of_mem_bd_evenBox v.2, avoids v.1 v.2⟩
  let g (b : {v : Lattice // EvenFace v ∧ v ∉ D} → Bool) (v : bd (evenBox k)) := b (j v)
  have hg : Measurable g := measurable_pi_lambda _ fun v => measurable_pi_apply (j v)
  exact MeasurableSpace.measurableSet_comap.mpr
    ⟨g ⁻¹' {fun _ => true}, hg (measurableSet_singleton _), rfl⟩

private theorem surface_mem (he : EvenFace v)
    (hx : -(k : ℤ) ≤ v.1 ∧ v.1 ≤ k) (hy : -(k : ℤ) ≤ v.2 ∧ v.2 ≤ k)
    (hb : v.1 = k ∨ v.1 = -(k : ℤ) ∨ v.2 = k ∨ v.2 = -(k : ℤ)) :
    v ∈ bd (evenBox k) := by
  refine mem_bd_iff.mpr ⟨Finset.mem_filter.mpr ⟨?_, Or.inl he⟩, ?_⟩
  · simpa only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero, zero_sub, zero_add] using And.intro hx hy
  rcases hb with h | h | h | h
  · refine ⟨east v, fun h' => ?_, Or.inl rfl⟩
    have hm := evenBox_subset k h'
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, east] at hm
    omega
  · refine ⟨west v, fun h' => ?_, Or.inr (Or.inl (by simp [east, west]))⟩
    have hm := evenBox_subset k h'
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, west] at hm
    omega
  · refine ⟨north v, fun h' => ?_, Or.inr (Or.inr (Or.inl rfl))⟩
    have hm := evenBox_subset k h'
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.snd_zero, north] at hm
    omega
  · refine ⟨south v, fun h' => ?_, Or.inr (Or.inr (Or.inr (by simp [north, south])))⟩
    have hm := evenBox_subset k h'
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.snd_zero, south] at hm
    omega

theorem corner_mem_bd_evenBox (k : ℕ) : ((k : ℤ), (k : ℤ)) ∈ bd (evenBox k) :=
  surface_mem ⟨k, rfl⟩ ⟨by dsimp; omega, le_rfl⟩ ⟨by dsimp; omega, le_rfl⟩ (Or.inl rfl)

private theorem height_multiple (hs : s ∈ flatBoundary k) (hv : v ∈ bd (evenBox k)) :
    planeHeight s v % 4 = 0 := by
  have ha := even_height (normalizedHeight_zero s.1) (normalizedHeight_oneLipschitz s.1)
    (even_of_mem_bd_evenBox hv)
  have he : planeHeight s v % 2 = 0 := by
    rw [Int.even_iff] at ha
    simp only [planeHeight, twoGaugeOffset]
    split <;> omega
  have hb := flatBoundary_spin hs hv
  rcases Int.even_or_odd (planeHeight s v / 2) with h | h
  · rw [Int.even_iff] at h
    omega
  · rw [evenSpin, signPow_of_odd h] at hb
    contradiction

private theorem height_near (hs : s ∈ flatBoundary k) (hv : v ∈ bd (evenBox k))
    (hw : w ∈ bd (evenBox k)) (hd : l1Distance v w ≤ 2) :
    planeHeight s v = planeHeight s w := by
  have hx := height_multiple hs hv
  have hy := height_multiple hs hw
  have h : |planeHeight s v - planeHeight s w| ≤ (l1Distance v w : ℤ) := by
    simpa only [planeHeight, add_sub_add_right_eq_sub] using
      TorusLimit.abs_normalizedHeight_sub_le s.1 v w
  rw [abs_le] at h
  omega

private theorem along_side (hs : s ∈ flatBoundary k) (f : ℤ → Lattice)
    (hf : ∀ i : ℤ, -(k : ℤ) ≤ i → i ≤ k → (k + i) % 2 = 0 → f i ∈ bd (evenBox k))
    (hd : ∀ i, l1Distance (f i) (f (i + 2)) ≤ 2)
    (i : ℤ) (hl : -(k : ℤ) ≤ i) (hu : i ≤ k) (he : (k + i) % 2 = 0) :
    planeHeight s (f i) = planeHeight s (f k) := by
  suffices ∀ n : ℕ, i = (k : ℤ) - 2 * n → planeHeight s (f i) = planeHeight s (f k) from
    this ((k - i) / 2).toNat (by omega)
  intro n
  induction n generalizing i with
  | zero =>
    intro h
    rw [show i = (k : ℤ) by omega]
  | succ n ih =>
    intro h
    exact (height_near hs (hf i hl hu he) (hf (i + 2) (by omega) (by omega) (by omega))
      (hd i)).trans (ih _ (by omega) (by omega) (by omega) (by omega))

private theorem surface_height (hs : s ∈ flatBoundary k)
    (he : EvenFace v) (hx : -(k : ℤ) ≤ v.1 ∧ v.1 ≤ k) (hy : -(k : ℤ) ≤ v.2 ∧ v.2 ≤ k)
    (hb : v.1 = k ∨ v.1 = -(k : ℤ) ∨ v.2 = k ∨ v.2 = -(k : ℤ)) :
    planeHeight s v = planeHeight s ((k : ℤ), (k : ℤ)) := by
  have row (y : ℤ) (hy : y = k ∨ y = -(k : ℤ)) :=
    along_side hs (fun x => (x, y)) (fun x hl hu hp =>
      surface_mem (by simp only [EvenFace, Int.even_iff]; omega) ⟨hl, hu⟩
        (by dsimp; omega) (Or.inr (Or.inr hy))) (by intro i; simp only [l1Distance]; omega)
  have col (x : ℤ) (hx : x = k ∨ x = -(k : ℤ)) :=
    along_side hs (fun y => (x, y)) (fun y hl hu hp =>
      surface_mem (by simp only [EvenFace, Int.even_iff]; omega)
        (by dsimp; omega) ⟨hl, hu⟩ (hx.imp_right Or.inl))
        (by intro i; simp only [l1Distance]; omega)
  rw [EvenFace, Int.even_iff] at he
  rcases hb with h | h | h
  · exact (col v.1 (Or.inl h) _ hy.1 hy.2 (by omega)).trans
      (row _ (Or.inl rfl) _ hx.1 hx.2 (by omega))
  · exact (col v.1 (Or.inr h) _ hy.1 hy.2 (by omega)).trans
      (row _ (Or.inl rfl) _ hx.1 hx.2 (by omega))
  · exact (row v.2 h _ hx.1 hx.2 (by omega)).trans
      (col _ (Or.inl rfl) _ hy.1 hy.2 (by omega))

private theorem to_corner (hk : 2 ≤ k) (hs : s ∈ flatBoundary k) (hv : v ∈ bd (evenBox k)) :
    planeHeight s v = planeHeight s ((k : ℤ), (k : ℤ)) := by
  have hi := outside_of_mem_bd_evenBox hk hv
  have ho := evenBox_subset k (bd_subset _ hv)
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero, Prod.snd_zero,
    zero_sub, zero_add] at hi ho
  have he := even_of_mem_bd_evenBox hv
  by_cases hb : v.1 = k ∨ v.1 = -(k : ℤ) ∨ v.2 = k ∨ v.2 = -(k : ℤ)
  · exact surface_height hs he ho.1 ho.2 hb
  let f (x : ℤ) := if x < 0 then x - 1 else x + 1
  let w : Lattice := (f v.1, f v.2)
  have hstep (x : ℤ) : f x = x - 1 ∧ x < 0 ∨ f x = x + 1 ∧ 0 ≤ x := by
    unfold f
    split <;> omega
  have hx := hstep v.1
  have hy := hstep v.2
  have he' : EvenFace w := by
    simp only [w, EvenFace, Int.even_iff] at he ⊢
    omega
  have hx' : -(k : ℤ) ≤ w.1 ∧ w.1 ≤ k := by dsimp only [w]; omega
  have hy' : -(k : ℤ) ≤ w.2 ∧ w.2 ≤ k := by dsimp only [w]; omega
  have hb' : w.1 = k ∨ w.1 = -(k : ℤ) ∨ w.2 = k ∨ w.2 = -(k : ℤ) := by
    dsimp only [w]
    omega
  exact (height_near hs hv (surface_mem he' hx' hy' hb')
    (by simp only [w, l1Distance]; omega)).trans (surface_height hs he' hx' hy' hb')

/-- Positive spins force a common boundary height. -/
theorem flatBoundary_height (hk : 2 ≤ k) (hs : s ∈ flatBoundary k)
    (hv : v ∈ bd (evenBox k)) (hw : w ∈ bd (evenBox k)) :
    planeHeight s v = planeHeight s w :=
  (to_corner hk hs hv).trans (to_corner hk hs hw).symm

end SquareIce.RaySpinka.SelectedZero
