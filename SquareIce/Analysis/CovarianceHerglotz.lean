import SquareIce.Analysis.O2SpectralExistence
import Mathlib.Analysis.Matrix.Order

set_option warningAsError true
set_option maxHeartbeats 800000

open scoped BigOperators ComplexConjugate RCLike ComplexOrder
open MeasureTheory RCLike
open Classical

namespace SquareIce.Analysis.Herglotz

open SquareIce.Analysis.O2SpectralExistence
open SquareIce.Analysis.O2FiniteSpectralDensity

/-- Positive definiteness on an arbitrary additive commutative group. -/
def PositiveDefinite {G : Type*} [AddCommGroup G] (c : G → ℂ) : Prop :=
  ∀ (t : Finset G) (a : G → ℂ),
    0 ≤ re (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (v - u))

/-- Hermitian symmetry of a covariance on an additive group. -/
def HermitianCovariance {G : Type*} [AddCommGroup G] (c : G → ℂ) : Prop :=
  ∀ z, c (-z) = conj (c z)

lemma positiveDefinite_iff_positiveCovariance (c : Frequency → ℂ) :
    PositiveDefinite c ↔ PositiveCovariance c := Iff.rfl

lemma covarianceQuadratic_conj {G : Type*} [AddCommGroup G] {c : G → ℂ}
    (hherm : HermitianCovariance c) (t : Finset G) (a : G → ℂ) :
    conj (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (v - u)) =
      ∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (v - u) := by
  simp only [map_sum, map_mul, Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  rw [show u - v = -(v - u) by abel, hherm, Complex.conj_conj]
  ring

lemma covarianceQuadratic_im {G : Type*} [AddCommGroup G] {c : G → ℂ}
    (hherm : HermitianCovariance c) (t : Finset G) (a : G → ℂ) :
    RCLike.im (∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * c (v - u)) = 0 := by
  have h := congrArg (RCLike.im : ℂ → ℝ) (covarianceQuadratic_conj hherm t a)
  simp only [RCLike.conj_im] at h
  linarith

lemma posSemidef_toeplitz {G : Type*} [AddCommGroup G] {c : G → ℂ}
    (hpos : PositiveDefinite c) (hherm : HermitianCovariance c) :
    Matrix.PosSemidef (fun u v : G => c (v - u)) := by
  constructor
  · ext u v
    change conj (c (u - v)) = c (v - u)
    rw [show u - v = -(v - u) by abel, hherm]
    exact Complex.conj_conj _
  · intro a
    let t := a.support
    apply RCLike.nonneg_iff.mpr
    constructor
    · have h := hpos t (fun z => a z)
      simpa only [Finsupp.sum, t, RCLike.star_def, mul_assoc, mul_left_comm,
        mul_comm] using h
    · have h := covarianceQuadratic_im hherm t (fun z => a z)
      simpa only [Finsupp.sum, t, RCLike.star_def, mul_assoc, mul_left_comm,
        mul_comm] using h

lemma posSemidef_toeplitz_finset {G : Type*} [AddCommGroup G] {c : G → ℂ}
    (hpos : PositiveDefinite c) (hherm : HermitianCovariance c) (t : Finset G) :
    Matrix.PosSemidef (fun u v : t => c (v - u)) := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext u v
    change conj (c (u - v)) = c (v - u)
    rw [show (u : G) - v = -((v : G) - u) by abel, hherm]
    exact Complex.conj_conj _
  · intro a
    let a' : G → ℂ := fun z => if hz : z ∈ t then a ⟨z, hz⟩ else 0
    have hsubtype (F : G → ℂ) : (∑ u : t, F u) = ∑ u ∈ t, F u :=
      (Finset.sum_subtype t (fun _ => Iff.rfl) F).symm
    have h := hpos t a'
    have heq : (∑ u : t, conj (a u) * ∑ v : t, c (v - u) * a v) =
        ∑ u ∈ t, ∑ v ∈ t, conj (a' u) * a' v * c (v - u) := by
      calc
        _ = ∑ u : t, conj (a' u) * ∑ v : t, c (v - u) * a' v := by
          apply Finset.sum_congr rfl
          intro u hu
          simp only [a', dif_pos u.property]
          apply congrArg (fun w : ℂ => conj (a u) * w)
          apply Finset.sum_congr rfl
          intro v hv
          simp only [dif_pos v.property]
        _ = ∑ u ∈ t, conj (a' u) * ∑ v : t, c (v - u) * a' v :=
          hsubtype (fun u : G => conj (a' u) * ∑ v : t, c (v - u) * a' v)
        _ = ∑ u ∈ t, conj (a' u) * ∑ v ∈ t, c (v - u) * a' v := by
          apply Finset.sum_congr rfl
          intro u hu
          exact congrArg (fun w : ℂ => conj (a' u) * w)
            (hsubtype (fun v : G => c (v - (u : G)) * a' v))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v hv
          ring
    apply RCLike.nonneg_iff.mpr
    constructor
    · change 0 ≤ re (∑ u : t, conj (a u) * ∑ v : t, c (v - u) * a v)
      rw [heq]
      exact h
    · change RCLike.im (∑ u : t, conj (a u) * ∑ v : t, c (v - u) * a v) = 0
      rw [heq]
      exact covarianceQuadratic_im hherm t a'

/-- Schur products preserve positive-definite covariance kernels. -/
theorem PositiveDefinite.mul {G : Type*} [AddCommGroup G] {c d : G → ℂ}
    (hc : PositiveDefinite c) (hch : HermitianCovariance c)
    (hd : PositiveDefinite d) (hdh : HermitianCovariance d) :
    PositiveDefinite (fun z => c z * d z) := by
  intro t a
  let A : Matrix t t ℂ := fun u v => c (v - u)
  let B : Matrix t t ℂ := fun u v => d (v - u)
  have hA : A.PosSemidef := posSemidef_toeplitz_finset hc hch t
  have hB : B.PosSemidef := posSemidef_toeplitz_finset hd hdh t
  have hAB := hA.hadamard hB
  have h := hAB.re_dotProduct_nonneg (fun u : t => a u)
  change 0 ≤ re (∑ u : t, conj (a u) * ∑ v : t,
    (c (v - u) * d (v - u)) * a v) at h
  have hsubtype (F : G → ℂ) : (∑ u : t, F u) = ∑ u ∈ t, F u :=
    (Finset.sum_subtype t (fun _ => Iff.rfl) F).symm
  have heq : (∑ u : t, conj (a u) * ∑ v : t, (c (v - u) * d (v - u)) * a v) =
      ∑ u ∈ t, ∑ v ∈ t, conj (a u) * a v * (c (v - u) * d (v - u)) := by
    calc
      _ = ∑ u ∈ t, conj (a u) * ∑ v : t, (c (v - u) * d (v - u)) * a v :=
        hsubtype (fun u : G => conj (a u) * ∑ v : t,
          (c (v - u) * d (v - u)) * a v)
      _ = ∑ u ∈ t, conj (a u) * ∑ v ∈ t, (c (v - u) * d (v - u)) * a v := by
        apply Finset.sum_congr rfl
        intro u hu
        exact congrArg (fun w : ℂ => conj (a u) * w)
          (hsubtype (fun v : G => (c (v - (u : G)) * d (v - (u : G))) * a v))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u hu
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        ring
  rw [← heq]
  exact h

end SquareIce.Analysis.Herglotz
