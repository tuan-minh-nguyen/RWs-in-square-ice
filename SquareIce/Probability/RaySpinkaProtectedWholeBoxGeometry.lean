import SquareIce.Probability.RaySpinkaCor43SourceGeometry
import SquareIce.Probability.RaySpinkaWholeRegionCovariance

set_option warningAsError true

/-!
# Protected dyadic gates and the complete arrow-observation box

Deterministic protected-stop geometry. A scale gate is evaluated on the actual
optional current domain: failure is not given a fictitious radius-one
enclosure. On a successful domain the gate supplies the same witness as
`ReturnDyadicGate`. The second group proves the exact colour-support
enlargement from arrows in `Q_R` to colours in `Q_{R+1}`. No probability bound
or Corollary-4.3 enclosure claim is made here.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.ProtectedIteration

open SquareIce SquareIce.Environment InfiniteVolume TorusLimit
open SquareIce.RaySpinka
open SquareIce.RaySpinka.Cor43SourceGeometry
open SquareIce.RaySpinka.NativeCellCovariance
open SquareIce.RaySpinka.NativeColoringCoupling
open SquareIce.RaySpinka.WholeRegionCovariance

noncomputable section

variable {v : ℤ × ℤ}

/-- A genuine domain encloses a dyadic box whose radius meets the protected
threshold. -/
def EnclosesDyadicAtLeast (v : ℤ × ℤ) (C₀ r : ℕ)
    (D : Finset (ℤ × ℤ)) : Prop :=
  ∃ q, C₀ * r ≤ 2 ^ q ∧ vertexBox v (2 ^ q) ⊆ D

/-- The scale gate on an optional current domain. `none` is actual scale
exit, not a vacuously true universal statement. -/
def DyadicScaleGate (v : ℤ × ℤ) (C₀ r : ℕ) :
    Option (Finset (ℤ × ℤ)) → Prop
  | none => False
  | some D => EnclosesDyadicAtLeast v C₀ r D

lemma dyadicScaleGate_some {D : Finset (ℤ × ℤ)} {C₀ r : ℕ} :
    DyadicScaleGate v C₀ r (some D) ↔ EnclosesDyadicAtLeast v C₀ r D := Iff.rfl

@[simp] lemma not_dyadicScaleGate_none {C₀ r : ℕ} :
    ¬ DyadicScaleGate v C₀ r (none (α := Finset (ℤ × ℤ))) := by
  simp [DyadicScaleGate]

lemma enclosesDyadicAtLeast_mono {D E : Finset (ℤ × ℤ)} {C₀ r : ℕ}
    (h : EnclosesDyadicAtLeast v C₀ r D) (hDE : D ⊆ E) :
    EnclosesDyadicAtLeast v C₀ r E := by
  obtain ⟨q, hq, hbox⟩ := h
  exact ⟨q, hq, hbox.trans hDE⟩

lemma dyadicScaleGate_mono {D E : Finset (ℤ × ℤ)} {C₀ r : ℕ}
    (h : DyadicScaleGate v C₀ r (some D)) (hDE : D ⊆ E) :
    DyadicScaleGate v C₀ r (some E) :=
  enclosesDyadicAtLeast_mono h hDE

/-- At an existing return-index domain, the optional protected gate is exactly
the existential scale supplied by `ReturnDyadicGate`. -/
lemma dyadicScaleGate_returnDyadicGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    {D : Finset (ℤ × ℤ)}
    (hD : hist.domains[zeroHeightWalkLength j - 1]? = some D)
    (hgate : ReturnDyadicGate v C₀ r j hist) :
    DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?) := by
  rw [hD]
  exact hgate D hD

lemma returnDyadicGate_of_dyadicScaleGate {C₀ r : ℕ}
    {B : Finset (ℤ × ℤ)} {j : ℕ} {hist : EssentialHistory B}
    (hgate : DyadicScaleGate v C₀ r (hist.domains[zeroHeightWalkLength j - 1]?)) :
    ReturnDyadicGate v C₀ r j hist := by
  intro D hD
  rw [hD] at hgate
  exact hgate

/-- The exploration and native arrow clients use the same lattice box. -/
lemma vertexBox_eq_colorCube (v : ℤ × ℤ) (r : ℕ) :
    vertexBox v r = colorCube v r := by
  classical
  ext x
  rw [mem_colorCube]
  simp only [vertexBox, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨hx, hy⟩
    rw [abs_le, abs_le]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨hx, hy⟩
    rw [abs_le] at hx
    rw [abs_le] at hy
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Both colours determining an arrow based in `Q_R` lie in `Q_{R+1}`. -/
lemma arrowColorSupport_subset_colorCube_succ {z : ℤ × ℤ} {R : ℕ}
    {q : Axis × Lattice} (hq : q.2 ∈ colorCube z R) :
    arrowColorSupport q ⊆ colorCube z (R + 1) := by
  classical
  intro x hx
  simp only [arrowColorSupport, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [← vertexBox_eq_colorCube] at hq ⊢
    exact vertexBox_subset_vertexBox z (Nat.le_succ R) hq
  · have hi : q.1 = 0 ∨ q.1 = 1 := by
      have hlt := q.1.isLt
      have hv : q.1.val = 0 ∨ q.1.val = 1 := by omega
      rcases hv with hv | hv
      · left
        apply Fin.ext
        simpa using hv
      · right
        apply Fin.ext
        simpa using hv
    rw [← vertexBox_eq_colorCube] at hq ⊢
    rcases hi with hi | hi <;> rw [hi] <;>
      simp [arrowPrevious, vertexBox, Finset.mem_product, Finset.mem_Icc] at hq ⊢ <;>
      constructor <;> omega

/-- Exact all-arrow colour-support enlargement, with no probabilistic split. -/
lemma arrowObservationBox_biUnion_arrowColorSupport_subset_colorCube_succ
    (z : ℤ × ℤ) (R : ℕ) :
    (arrowObservationBox z R).biUnion arrowColorSupport ⊆ colorCube z (R + 1) := by
  classical
  intro x hx
  obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
  have hq' : q.2 ∈ colorCube z R := (Finset.mem_product.mp hq).2
  exact arrowColorSupport_subset_colorCube_succ hq' hxq

/-- Equality on `Q_{R+1}` controls every colour supporting every observed arrow. -/
lemma eq_on_biUnion_arrowColorSupport_of_eq_on_colorCube_succ
    {c c' : M7.ProperColoring} {z : ℤ × ℤ} {R : ℕ}
    (h : ∀ x ∈ colorCube z (R + 1), c.1 x = c'.1 x) :
    ∀ q ∈ arrowObservationBox z R, ∀ x ∈ arrowColorSupport q, c.1 x = c'.1 x := by
  intro q hq x hx
  apply h
  exact arrowObservationBox_biUnion_arrowColorSupport_subset_colorCube_succ z R
    (Finset.mem_biUnion.mpr ⟨q, hq, hx⟩)

/-- Enlarged-box agreement is disjoint from the one whole-arrow-support
colour disagreement event. -/
lemma not_finiteColoringDisagreement_biUnion_of_eq_on_colorCube_succ
    {c c' : M7.ProperColoring} {z : ℤ × ℤ} {R : ℕ}
    (h : ∀ x ∈ colorCube z (R + 1), c.1 x = c'.1 x) :
    (c, c') ∉ finiteColoringDisagreement
      ((arrowObservationBox z R).biUnion arrowColorSupport) := by
  classical
  intro hne
  simp only [finiteColoringDisagreement, Set.mem_iUnion] at hne
  obtain ⟨x, hx, hne⟩ := hne
  exact hne (h x
    (arrowObservationBox_biUnion_arrowColorSupport_subset_colorCube_succ z R hx))

end
end SquareIce.RaySpinka.ProtectedIteration
