import SquareIce.RaySpinka.Limit.QuadMaxEntropy

set_option warningAsError true
set_option autoImplicit false

/-!
# Local-mixing marginals on strict translated/reflected cells

This module transports only finite marginal-distance inequalities.  It does not
assert local mixing of a whole-field limit, stationarity, entropy, or raw
convergence of either square-ice cluster.
-/

open scoped BigOperators ENNReal ProbabilityTheory BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.RaySpinka.TranslatedLocalMixing

open SquareIce SquareIce.InfiniteVolume SquareIce.RaySpinka
open SquareIce.RaySpinka.FiniteAlternating
open SquareIce.RaySpinka.FiniteHeight
open SquareIce.RaySpinka.FiniteNativeLawBridge
open SquareIce.RaySpinka.AlternatingBoundaryCount
open SquareIce.RaySpinka.ProtectedHistoryTranslation
open SquareIce.TorusLimit
open SquareIce.TorusLimit.M7
open SquareIce.RaySpinka.QuadReflectedAlternating
open SquareIce.RaySpinka.QuadMaxEntropy

noncomputable section

/-- The signed cell-coordinate identity at arbitrary lattice coordinates,
without restricting to the original positive rectangle. -/
theorem cellCoordinates_eq_of_quotient (M : ℕ) (i j : ℤ)
    (p : Vertex (2 * M)) (v : Lattice)
    (hi : (v + phasePoint p).1 / (M : ℤ) = i)
    (hj : (v + phasePoint p).2 / (M : ℤ) = j) :
    cellCoordinates M i j p v =
      (reflectedIndex (M : ℤ) (v + phasePoint p).1,
        reflectedIndex (M : ℤ) (v + phasePoint p).2) := by
  apply Prod.ext
  · change _ = reflectedIndex (M : ℤ) (v + phasePoint p).1
    rw [reflectedIndex_eq_cellCoordinate_x p v hi]
    rfl
  · change _ = reflectedIndex (M : ℤ) (v + phasePoint p).2
    rw [reflectedIndex_eq_cellCoordinate_y p v hj]
    rfl

/-- Strict containment of the whole centred radius-`n` box after undoing the
cell reflection.  This is the deep-interior condition that is not supplied by
`CellGood` on the positive observation rectangle alone. -/
def DeepCellGood (M n : ℕ) (i j : ℤ) (p : Vertex (2 * M)) : Prop :=
  ∀ v : vertexBox (0 : Lattice) n,
    (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).1 /
        (M : ℤ) = i ∧
    (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).2 /
        (M : ℤ) = j ∧
    0 < reflectedIndex (M : ℤ)
        (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).1 ∧
    reflectedIndex (M : ℤ)
        (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).1 <
        (M : ℤ) ∧
    0 < reflectedIndex (M : ℤ)
        (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).2 ∧
    reflectedIndex (M : ℤ)
        (axisSignPoint (cellSign i) (cellSign j) v.1 + phasePoint p).2 <
        (M : ℤ)

/-- A deep strict cell recovers the earlier positive-rectangle condition. -/
theorem deepCellGood_cellGood {M N n : ℕ} (hNn : N ≤ n)
    (i j : ℤ) (p : Vertex (2 * M)) (hg : DeepCellGood M n i j p) :
    CellGood M N i j p := by
  intro v
  have hv : (0 : ℤ) ≤ v.1.1 ∧ v.1.1 ≤ (N : ℤ) ∧
      (0 : ℤ) ≤ v.1.2 ∧ v.1.2 ≤ (N : ℤ) := by
    have h := v.2
    simp only [RaySpinkaFiniteRectangles.Rectangle, Set.mem_Icc, Prod.le_def] at h
    exact ⟨h.1.1, h.2.1, h.1.2, h.2.2⟩
  have hNnZ : (N : ℤ) ≤ (n : ℤ) := by exact_mod_cast hNn
  have hmem : axisSignPoint (cellSign i) (cellSign j) v.1 ∈
      vertexBox (0 : Lattice) n := by
    simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
      Prod.snd_zero, zero_sub, zero_add]
    cases cellSign i <;> cases cellSign j <;>
      simp_all only [axisSignPoint, Bool.false_eq_true, ↓reduceIte] <;> omega
  have h := hg ⟨axisSignPoint (cellSign i) (cellSign j) v.1, hmem⟩
  simpa only [axisSignPoint_involutive] using h

/-- Deep strict containment is exactly enough to place M7's radius-`n` box in
the literal translated finite-source domain. -/
theorem vertexBox_subset_cellDomain_of_deepCellGood {M n : ℕ}
    (i j : ℤ) (p : Vertex (2 * M)) (hg : DeepCellGood M n i j p) :
    (vertexBox (0 : Lattice) n : Set Lattice) ⊆
      (cellFieldLaw M i j p).domain := by
  intro u hu
  change u ∈ translateDomain (cellTranslate M i j p) (positiveSquare M)
  rw [mem_translateDomain]
  have h := hg ⟨u, hu⟩
  have hcoords := cellCoordinates_eq_of_quotient M i j p
    (axisSignPoint (cellSign i) (cellSign j) u) h.1 h.2.1
  have harg : cellCoordinates M i j p
      (axisSignPoint (cellSign i) (cellSign j) u) =
      u + cellTranslate M i j p := by
    simp only [cellCoordinates, axisSignPoint_involutive, cellTranslate]
  rw [← harg, hcoords]
  exact mem_positiveSquare.mpr
    ⟨⟨h.2.2.1.le, h.2.2.2.1.le⟩, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩

/-- The signed positive square is contained in the centred vertex box of the
same radius, independently of either reflection bit. -/
theorem signedBox_subset_vertexBox (N : ℕ) (sx sy : Bool) :
    signedBox N sx sy ⊆ vertexBox (0 : Lattice) N := by
  intro u hu
  rw [signedBox, Finset.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  change axisSignPoint sx sy v ∈ vertexBox (0 : Lattice) N
  have hv' := mem_positiveSquare.mp hv
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc, Prod.fst_zero,
    Prod.snd_zero, zero_sub, zero_add]
  cases sx <;> cases sy <;>
    simp_all [axisSignPoint] <;> omega

@[simp]
theorem card_signedBox (N : ℕ) (sx sy : Bool) :
    (signedBox N sx sy).card = (N + 1) ^ 2 := by
  simp [signedBox, positiveSquare, Int.card_Icc, pow_two]

/-- The normalized observation law on the signed coordinates is literally the
finite `FieldLaw` marginal, with its given domain proof. -/
theorem sourceSignedProbability_eq_cellMarginal (M N : ℕ) (i j : ℤ)
    (p : Vertex (2 * M))
    (hID : (signedBox N (cellSign i) (cellSign j) : Set Lattice) ⊆
      (cellFieldLaw M i j p).domain) :
    sourceSignedProbability M N i j p =
      (cellFieldLaw M i j p).marginal hID := by
  rw [sourceSignedProbability_eq_cellAmbientMarginal]
  exact ambientMarginal_extendedAlternatingColoringProbability _ _ hID

/-- M7's marginal-distance estimate on a strict reflected/translated signed
observation box.  The same positive index subtraction `n-k` and the exact
observation cardinality are retained. -/
theorem cellFieldLaw_dist_signedBox_marginal_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (i j : ℤ)
    (p q : Vertex (2 * M)) (hp : DeepCellGood M n i j p)
    (hq : DeepCellGood M n i j q)
    (E : Set (signedBox N (cellSign i) (cellSign j) → ZMod 3))
    (hE : MeasurableSet E) :
    dist (((cellFieldLaw M i j p).marginal
        (signedBox_subset_cellDomain M N i j p
          (deepCellGood_cellGood (hNk.trans hkn) i j p hp)) :
        Measure (signedBox N (cellSign i) (cellSign j) → ZMod 3)).real E)
      (((cellFieldLaw M i j q).marginal
        (signedBox_subset_cellDomain M N i j q
          (deepCellGood_cellGood (hNk.trans hkn) i j q hq)) :
        Measure (signedBox N (cellSign i) (cellSign j) → ZMod 3)).real E) ≤
      ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  have hIk : signedBox N (cellSign i) (cellSign j) ⊆ vertexBox (0 : Lattice) k :=
    fun _ hu => vertexBox_zero_mono hNk (signedBox_subset_vertexBox N _ _ hu)
  have h := M7.locallyMixing_dist_marginal_real S.locallyMixing hn hkn
    (signedBox N (cellSign i) (cellSign j)) hIk
    (cellFieldLaw M i j p) (cellFieldLaw M i j q)
    (cellFieldLaw_mem M i j p) (cellFieldLaw_mem M i j q)
    (vertexBox_subset_cellDomain_of_deepCellGood i j p hp)
    (vertexBox_subset_cellDomain_of_deepCellGood i j q hq) E hE
  simpa only [card_signedBox] using h

/-- The estimate after the exact coordinate reindexing to the normalized
alternating-source observation laws.  This is a statement about two finite
marginals, not about whole-field `LocallyMixing`. -/
theorem sourceSignedProbability_dist_real {ρ : ℕ → ℝ}
    (S : FiniteLocalMixingSourceInput ρ) {M N n k : ℕ}
    (hn : 1 ≤ n) (hNk : N ≤ k) (hkn : k ≤ n) (i j : ℤ)
    (p q : Vertex (2 * M)) (hp : DeepCellGood M n i j p)
    (hq : DeepCellGood M n i j q)
    (E : Set (signedBox N (cellSign i) (cellSign j) → ZMod 3))
    (hE : MeasurableSet E) :
    dist ((sourceSignedProbability M N i j p :
        Measure (signedBox N (cellSign i) (cellSign j) → ZMod 3)).real E)
      ((sourceSignedProbability M N i j q :
        Measure (signedBox N (cellSign i) (cellSign j) → ZMod 3)).real E) ≤
      ((N + 1) ^ 2 : ℕ) * ρ (n - k) := by
  rw [sourceSignedProbability_eq_cellMarginal M N i j p,
    sourceSignedProbability_eq_cellMarginal M N i j q]
  exact cellFieldLaw_dist_signedBox_marginal_real S hn hNk hkn i j p q hp hq E hE

end

end SquareIce.RaySpinka.TranslatedLocalMixing
