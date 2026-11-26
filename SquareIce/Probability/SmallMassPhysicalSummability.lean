/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Probability.SmallMassFullFieldQjump

/-!
# A physical bounded-source instantiation of small-mass dyadic summability

The reciprocal mass ladder `ν_n = (n+4)⁻¹` tends to zero, while its inverse
fourth power is beaten by the dyadic exponential.  On unit cells, with source
amplitude and normalization scale both equal to two, this discharges the exact
mass/radius/scale tail in `SmallMassFullFieldQjump`.

We also record the exact unweighted consequence of any such tail hypothesis.
Since `ν_n ≤ 1`, summability of `N²ν⁻⁴A²/2ⁿ` forces summability of
`N²A²/2ⁿ`.  Thus inverse-mass factors cannot repair a divergent unweighted
amplitude/radius series.  The positive instantiation uses a fixed bounded
source; it is not the paper's changing normalized-full-plane cutoff family.
-/

open Filter Finset Function MeasurableEquiv MeasurableSpace MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace

namespace SquareIce.FullPlaneWalk

open InfiniteVolume InfiniteVolume.StationaryModel InfiniteVolume.StationaryCellTrial
open ComponentBandBridge ComponentBandBridge.ComponentNormalized
open CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response FiniteCell.Response.Grid
open CelisoReflection.GridTranspose

noncomputable section

/-- The explicit mass ladder used by the bounded-source client.  Its initial
value is `1/4`, and every subsequent value is smaller. -/
def physicalReciprocalMass (n : ℕ) : ℝ := ((n : ℝ) + 4)⁻¹

lemma physicalReciprocalMass_pos (n : ℕ) : 0 < physicalReciprocalMass n := by
  unfold physicalReciprocalMass
  positivity

lemma physicalReciprocalMass_le_one (n : ℕ) : physicalReciprocalMass n ≤ 1 := by
  have hn : (1 : ℝ) ≤ (n : ℝ) + 4 := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    linarith
  rw [physicalReciprocalMass, ← one_div]
  exact (div_le_one (by positivity)).2 hn

@[simp] lemma physicalReciprocalMass_inv (n : ℕ) :
    (physicalReciprocalMass n)⁻¹ = (n : ℝ) + 4 := by
  rw [physicalReciprocalMass, inv_inv]

/-- Every rung lies strictly below the amplitude `2`; hence the old
compatibility premise `ν⁻¹ ≤ sCell` fails at `sCell = 2`. -/
lemma two_lt_physicalReciprocalMass_inv (n : ℕ) :
    (2 : ℝ) < (physicalReciprocalMass n)⁻¹ := by
  rw [physicalReciprocalMass_inv]
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  linarith

lemma physicalReciprocalMass_zero_ne_one :
    physicalReciprocalMass 0 ≠ physicalReciprocalMass 1 := by
  norm_num [physicalReciprocalMass]

/-- If the inverse-mass-weighted tail is summable, then so is the underlying
unweighted radius/amplitude tail.  No nonnegativity hypothesis on `A` is
needed because only its square occurs. -/
theorem summable_unweighted_radiusAmplitudeTail_of_smallMass
    (N : ℕ → ℕ) (ν A : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1)
    (htail : Summable (fun n =>
      (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * A n ^ 2 / (2 : ℝ) ^ n)) :
    Summable (fun n => (N n : ℝ) ^ 2 * A n ^ 2 / (2 : ℝ) ^ n) := by
  apply htail.of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have hinv : (1 : ℝ) ≤ (ν n)⁻¹ := (one_le_inv₀ (hν n)).2 (hν1 n)
    have hfactor : (1 : ℝ) ≤ (ν n)⁻¹ ^ 4 := one_le_pow₀ hinv
    have hbase : 0 ≤ (N n : ℝ) ^ 2 * A n ^ 2 / (2 : ℝ) ^ n := by positivity
    calc
      (N n : ℝ) ^ 2 * A n ^ 2 / (2 : ℝ) ^ n =
          ((N n : ℝ) ^ 2 * A n ^ 2 / (2 : ℝ) ^ n) * 1 := by ring
      _ ≤ ((N n : ℝ) ^ 2 * A n ^ 2 / (2 : ℝ) ^ n) * (ν n)⁻¹ ^ 4 :=
        mul_le_mul_of_nonneg_left hfactor hbase
      _ = (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 * A n ^ 2 / (2 : ℝ) ^ n := by ring

/-- The same necessary statistic for the literal normalized dyadic band
family.  Component finiteness is retained exactly as in the band consumer. -/
theorem summable_unweighted_dyadicActualBandTail_of_smallMass
    (D : StationaryModel)
    (hfinite : ∀ seed : OddFaceIndex, ∀ᵐ ω ∂D.π, FiniteComponentAt seed.1 ω)
    (N : ℕ → ℕ) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (hν1 : ∀ n, ν n ≤ 1)
    (htail : Summable (fun n => (N n : ℝ) ^ 2 * (ν n)⁻¹ ^ 4 *
      dyadicCellAmplitude D hfinite n ^ 2 / (2 : ℝ) ^ n)) :
    Summable (fun n => (N n : ℝ) ^ 2 *
      dyadicCellAmplitude D hfinite n ^ 2 / (2 : ℝ) ^ n) :=
  summable_unweighted_radiusAmplitudeTail_of_smallMass
    N ν (dyadicCellAmplitude D hfinite) hν hν1 htail

/-- The exact unit-cell/amplitude-two tail of the reciprocal mass ladder is
summable.  The proof shifts the standard polynomial-geometric series by four
and compensates for the four extra geometric factors. -/
theorem summable_physicalReciprocalMass_unitCell_amplitudeTwo_tail :
    Summable (fun n : ℕ => ((1 : ℕ) : ℝ) ^ 2 *
      (physicalReciprocalMass n)⁻¹ ^ 4 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ n) := by
  have hgeo : Summable (fun n : ℕ => (n : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 4 (by norm_num)
  have hshift : Summable (fun n : ℕ =>
      ((n + 4 : ℕ) : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ (n + 4)) :=
    (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 4 * (2 : ℝ)⁻¹ ^ n) 4).2 hgeo
  apply (hshift.mul_left (64 : ℝ)).congr
  intro n
  simp only [physicalReciprocalMass_inv, Nat.cast_one, one_pow, Nat.cast_add,
    Nat.cast_ofNat, div_eq_mul_inv, inv_pow]
  rw [pow_add]
  norm_num
  ring

/-- The actual corrected process on a unit square with source amplitude two,
physical normalization scale two and reciprocal-polynomial mass. -/
noncomputable def physicalReciprocalMassUnitCellTrialVector
    (D : StationaryModel) (G : BoundedCovariantFaceField) (n : ℕ) :
    Environment → WithLp 2 (ℝ × ℝ) :=
  boundedCovariantTiledTrialVector D G (squareRect 1 (by norm_num))
    (physicalReciprocalMass n) (physicalReciprocalMass_pos n)
    (coordinateDatum 0 ((2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)))
    (coordinateDatum 1 ((2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)))

/-- The normalized full fourth-jump moment of the preceding changing-mass
process.  This is the literal consumer expression, not a scalar cell proxy. -/
noncomputable def physicalReciprocalMassUnitCellFourthJumpError
    (D : StationaryModel) (G : BoundedCovariantFaceField)
    (start : Lattice) (m : ℝ) (n : ℕ) : ℝ :=
  fullPlaneAnnealedCorrectedFourthJumpMoment D
    (physicalReciprocalMassUnitCellTrialVector D G n) start ((2 : ℝ) ^ n * m) /
      qpaperNormalization ((2 : ℝ) ^ n) 2 ^ 4

/-- A bounded source supplies every statistical premise of the small-mass
changing-process summability theorem on the explicit reciprocal mass ladder.
Only the source bound is assumed; no finite-range representative is used. -/
theorem summable_physicalReciprocalMassUnitCellFourthJumpError
    (D : StationaryModel) (G : BoundedCovariantFaceField)
    (hG : 2 * G.bound ≤ (2 : ℝ)) (start : Lattice) {m : ℝ} (hm : 0 ≤ m) :
    Summable (physicalReciprocalMassUnitCellFourthJumpError D G start m) := by
  unfold physicalReciprocalMassUnitCellFourthJumpError
  unfold physicalReciprocalMassUnitCellTrialVector
  exact summable_normalized_fullPlaneAnnealedCorrectedFourthJumpMoment_qpaper_dyadic_smallMass
    D (fun _ => G) (fun _ => 1) (fun _ => by norm_num)
      physicalReciprocalMass physicalReciprocalMass_pos physicalReciprocalMass_le_one
      (fun _ => 2) (fun _ => 2)
      (fun _ => by norm_num) (fun _ => hG) start (Cscale := 1) (m := m) hm
      (fun _ => by norm_num) (fun _ => by norm_num)
      summable_physicalReciprocalMass_unitCell_amplitudeTwo_tail

end
end SquareIce.FullPlaneWalk
