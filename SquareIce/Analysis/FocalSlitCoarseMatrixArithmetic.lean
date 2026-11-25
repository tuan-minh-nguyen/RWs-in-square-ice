/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.JoukowskiTwoConstants
import SquareIce.Analysis.CellIsotropicFiniteTrial
import SquareIce.Analysis.CellGlobalAverage

/-!
# Exact coarse-matrix arithmetic on the focal slit

The unit-centred transport interval is disjoint from the actual Joukowski slit
`focalSlit (8/3) (1/2) = [5/3, 11/3]`.  This module evaluates the existing
weighted rectangular coarse matrix at zero stream in the canonical product
basis.  Its potential/potential and flux/flux blocks are respectively `ν`
and `ν⁻¹` times the identity, and its mixed blocks vanish.

At the right focal endpoint the unweighted potential diagonal error from the
identity is exactly `8/3`.  Arbitrary two-sided diagonal weighting still
cannot make the potential or flux uniform error smaller than `3/8`.  These
bounds are sharp: squared weights `3/8` (potential) and `55/24` (flux) attain
`3/8` throughout the slit; at the centre the weighted potential entry is one.

This is a necessary-condition calculation and an obstruction to an
unqualified small-slit assumption, not a bound for arbitrary nonzero stream,
an isotropy assertion, a basis-transport theorem for the normalized expected
cell gate, or a physical response theorem.
-/

namespace SquareIce.FiniteCell.FocalSlitArithmetic

noncomputable section

open scoped BigOperators InnerProductSpace Matrix
open SquareIce SquareIce.CellGrid SquareIce.FiniteCell
open SquareIce.FiniteCell.Grid
open SquareIce.FiniteCell.CellIsotropy
open SquareIce.InfiniteVolume.StationaryCellTrial
open SquareIce.Analysis.JoukowskiTwoConstants

/-- The focal slit used by the coefficient-one return is exactly
`[5/3, 11/3]`; in particular its centre is `8/3`, not coefficient one. -/
theorem focalSlit_eight_thirds_one_half :
    focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ) = Set.Icc (5 / 3 : ℝ) (11 / 3 : ℝ) := by
  norm_num [focalSlit]

/-- The old unit-centred slit and the focal slit are disjoint, so no
unit-to-focal interval composition is available. -/
theorem unitSlit_disjoint_focalSlit :
    Disjoint (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ))
      (focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ)) := by
  rw [Set.disjoint_left]
  intro y hyUnit hyFocal
  rw [focalSlit_eight_thirds_one_half] at hyFocal
  exact (not_lt_of_ge hyFocal.1) (lt_of_le_of_lt hyUnit.2 (by norm_num))

/-- Every entry of the actual zero-stream coarse matrix has the exact two-block
formula in every orthonormal datum basis. -/
theorem zeroStream_coarseMatrix_entry {ι : Type*} [Fintype ι]
    (R : Rect) (b : OrthonormalBasis ι ℝ Datum2) (ν : ℝ) (hν : 0 < ν) (i j : ι) :
    coarseMatrix b ν hν (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) i j =
      ν * inner ℝ (WithLp.fst (b i)) (WithLp.fst (b j)) +
        ν⁻¹ * inner ℝ (WithLp.snd (b i)) (WithLp.snd (b j)) := by
  change inner ℝ (b i) (coarseOperator ν hν
    (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
    (Rect.potZero R) (Rect.solZero R) (b j)) = _
  rw [grid_coarseOperator_zero]
  change inner ℝ (WithLp.fst (b i)) (ν • WithLp.fst (b j)) +
    inner ℝ (WithLp.snd (b i)) (ν⁻¹ • WithLp.snd (b j)) = _
  simp only [real_inner_smul_right]

/-- Potential/potential entries in the canonical physical product basis. -/
theorem zeroStream_coarseMatrix_datum2_pp
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inl i) (Sum.inl j) = if i = j then ν else 0 := by
  rw [zeroStream_coarseMatrix_entry]
  simp only [datum2Basis_inl, withLp_fst_pair, withLp_snd_pair,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
    inner_zero_left, mul_zero, add_zero]
  split_ifs <;> simp_all

/-- Flux/flux entries in the canonical physical product basis. -/
theorem zeroStream_coarseMatrix_datum2_qq
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inr i) (Sum.inr j) = if i = j then ν⁻¹ else 0 := by
  rw [zeroStream_coarseMatrix_entry]
  simp only [datum2Basis_inr, withLp_fst_pair, withLp_snd_pair,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
    inner_zero_left, mul_zero, zero_add]
  split_ifs <;> simp_all

/-- Potential-row/flux-column mixed entries vanish at zero stream. -/
theorem zeroStream_coarseMatrix_datum2_pq
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inl i) (Sum.inr j) = 0 := by
  rw [zeroStream_coarseMatrix_entry]
  simp [datum2Basis_inl, datum2Basis_inr]

/-- Flux-row/potential-column mixed entries vanish at zero stream. -/
theorem zeroStream_coarseMatrix_datum2_qp
    (R : Rect) (ν : ℝ) (hν : 0 < ν) (i j : Fin 2) :
    coarseMatrix datum2Basis ν hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inr i) (Sum.inl j) = 0 := by
  rw [zeroStream_coarseMatrix_entry]
  simp [datum2Basis_inl, datum2Basis_inr]

/-- Exact potential diagonal block at the left focal endpoint `5/3`. -/
theorem zeroStream_focal_left_pp (R : Rect) (hν : 0 < (5 / 3 : ℝ)) (i j : Fin 2) :
    coarseMatrix datum2Basis (5 / 3 : ℝ) hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inl i) (Sum.inl j) = if i = j then 5 / 3 else 0 := by
  exact zeroStream_coarseMatrix_datum2_pp R (5 / 3 : ℝ) hν i j

/-- Exact potential diagonal block at the focal centre `8/3`. -/
theorem zeroStream_focal_centre_pp (R : Rect) (hν : 0 < (8 / 3 : ℝ)) (i j : Fin 2) :
    coarseMatrix datum2Basis (8 / 3 : ℝ) hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inl i) (Sum.inl j) = if i = j then 8 / 3 else 0 := by
  exact zeroStream_coarseMatrix_datum2_pp R (8 / 3 : ℝ) hν i j

/-- Exact potential diagonal block at the right focal endpoint `11/3`. -/
theorem zeroStream_focal_right_pp (R : Rect) (hν : 0 < (11 / 3 : ℝ)) (i j : Fin 2) :
    coarseMatrix datum2Basis (11 / 3 : ℝ) hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inl i) (Sum.inl j) = if i = j then 11 / 3 else 0 := by
  exact zeroStream_coarseMatrix_datum2_pp R (11 / 3 : ℝ) hν i j

/-- Exact flux diagonal block at the right focal endpoint, including the
non-dyadic reciprocal `3/11`. -/
theorem zeroStream_focal_right_qq (R : Rect) (hν : 0 < (11 / 3 : ℝ)) (i j : Fin 2) :
    coarseMatrix datum2Basis (11 / 3 : ℝ) hν (Rect.streamOperator R (fun _ => 0))
        (datumConstant R) (Rect.potZero R) (Rect.solZero R)
        (Sum.inr i) (Sum.inr j) = if i = j then 3 / 11 else 0 := by
  rw [zeroStream_coarseMatrix_datum2_qq]
  norm_num

/-- Any identity-error majorant uniform over the whole focal slit for this
zero-stream cell must be at least `8/3`. -/
theorem zeroStream_focal_identity_error_lower (R : Rect) {ε : ℝ}
    (hε : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      ∀ i j : Fin 2 ⊕ Fin 2,
        |coarseMatrix datum2Basis y hy (Rect.streamOperator R (fun _ => 0))
          (datumConstant R) (Rect.potZero R) (Rect.solZero R) i j -
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) i j| ≤ ε) :
    8 / 3 ≤ ε := by
  have h := hε (11 / 3 : ℝ) (by norm_num [focalSlit]) (by norm_num)
    (Sum.inl 0) (Sum.inl 0)
  rw [zeroStream_focal_right_pp] at h
  norm_num [Matrix.one_apply] at h ⊢
  exact h

/-- Strict obstruction form: no error constant strictly below `8/3` can be
used uniformly on this zero-stream cell over the complete focal slit. -/
theorem zeroStream_no_small_focal_identity_error (R : Rect) {ε : ℝ}
    (hε : ε < 8 / 3) :
    ¬ (∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      ∀ i j : Fin 2 ⊕ Fin 2,
        |coarseMatrix datum2Basis y hy (Rect.streamOperator R (fun _ => 0))
          (datumConstant R) (Rect.potZero R) (Rect.solZero R) i j -
          (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) i j| ≤ ε) := by
  intro hbound
  exact (not_le_of_gt hε) (zeroStream_focal_identity_error_lower R hbound)

/-- After arbitrary two-sided diagonal weighting, every potential diagonal
entry still has uniform focal-slit identity error at least `3/8`.  The proof
uses both exact endpoint values `5/3` and `11/3`. -/
theorem zeroStream_focal_weighted_pp_lower (R : Rect) (w : Fin 2 ⊕ Fin 2 → ℝ)
    (i : Fin 2) {ε : ℝ}
    (hε : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      |w (Sum.inl i) * coarseMatrix datum2Basis y hy
        (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) (Sum.inl i) (Sum.inl i) *
        w (Sum.inl i) - 1| ≤ ε) :
    3 / 8 ≤ ε := by
  have hl := hε (5 / 3 : ℝ) (by norm_num [focalSlit]) (by norm_num)
  have hr := hε (11 / 3 : ℝ) (by norm_num [focalSlit]) (by norm_num)
  rw [zeroStream_coarseMatrix_datum2_pp] at hl hr
  norm_num at hl hr
  rw [abs_le] at hl hr
  nlinarith

/-- The analogous necessary constant for an arbitrarily weighted flux diagonal
is also `3/8`, now using the two reciprocal endpoint values `3/5` and `3/11`. -/
theorem zeroStream_focal_weighted_qq_lower (R : Rect) (w : Fin 2 ⊕ Fin 2 → ℝ)
    (j : Fin 2) {ε : ℝ}
    (hε : ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      |w (Sum.inr j) * coarseMatrix datum2Basis y hy
        (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) (Sum.inr j) (Sum.inr j) *
        w (Sum.inr j) - 1| ≤ ε) :
    3 / 8 ≤ ε := by
  have hl := hε (5 / 3 : ℝ) (by norm_num [focalSlit]) (by norm_num)
  have hr := hε (11 / 3 : ℝ) (by norm_num [focalSlit]) (by norm_num)
  rw [zeroStream_coarseMatrix_datum2_qq] at hl hr
  norm_num at hl hr
  rw [abs_le] at hl hr
  nlinarith

/-- The potential lower bound is attained on the entire slit, not merely at
its three displayed masses.  With squared weight `3/8`, the normalized value
is `3*y/8`, hence exactly one at the centre `y=8/3`; the two endpoint errors
are both `3/8`. -/
theorem zeroStream_focal_weighted_pp_sharp (R : Rect) (i : Fin 2) :
    ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      |Real.sqrt (3 / 8) * coarseMatrix datum2Basis y hy
        (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) (Sum.inl i) (Sum.inl i) *
        Real.sqrt (3 / 8) - 1| ≤ 3 / 8 := by
  intro y hy _
  rw [focalSlit_eight_thirds_one_half] at hy
  rw [zeroStream_coarseMatrix_datum2_pp]
  simp only [ite_true]
  have hw : Real.sqrt (3 / 8 : ℝ) * Real.sqrt (3 / 8 : ℝ) = 3 / 8 := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ (3 / 8 : ℝ) by norm_num)
  have heq : Real.sqrt (3 / 8 : ℝ) * y * Real.sqrt (3 / 8 : ℝ) - 1 =
      (3 / 8 : ℝ) * y - 1 := by
    calc
      _ = (Real.sqrt (3 / 8 : ℝ) * Real.sqrt (3 / 8 : ℝ)) * y - 1 := by ring
      _ = _ := by rw [hw]
  rw [heq, abs_le]
  constructor <;> nlinarith [hy.1, hy.2]

/-- The flux lower bound is sharp as well.  Squared weight `55/24` balances
the endpoint errors, giving the exact majorant `3/8` throughout the slit. -/
theorem zeroStream_focal_weighted_qq_sharp (R : Rect) (j : Fin 2) :
    ∀ y ∈ focalSlit (8 / 3 : ℝ) (1 / 2 : ℝ), ∀ hy : 0 < y,
      |Real.sqrt (55 / 24) * coarseMatrix datum2Basis y hy
        (Rect.streamOperator R (fun _ => 0)) (datumConstant R)
        (Rect.potZero R) (Rect.solZero R) (Sum.inr j) (Sum.inr j) *
        Real.sqrt (55 / 24) - 1| ≤ 3 / 8 := by
  intro y hy hypos
  rw [focalSlit_eight_thirds_one_half] at hy
  rw [zeroStream_coarseMatrix_datum2_qq]
  simp only [ite_true]
  have hw : Real.sqrt (55 / 24 : ℝ) * Real.sqrt (55 / 24 : ℝ) = 55 / 24 := by
    simpa only [pow_two] using Real.sq_sqrt (show 0 ≤ (55 / 24 : ℝ) by norm_num)
  have hlo : (3 / 11 : ℝ) ≤ y⁻¹ := by
    have h := (inv_le_inv₀ (show 0 < (11 / 3 : ℝ) by norm_num) hypos).2 hy.2
    norm_num at h ⊢
    exact h
  have hhi : y⁻¹ ≤ (3 / 5 : ℝ) := by
    have h := (inv_le_inv₀ hypos (show 0 < (5 / 3 : ℝ) by norm_num)).2 hy.1
    norm_num at h ⊢
    exact h
  have heq : Real.sqrt (55 / 24 : ℝ) * y⁻¹ * Real.sqrt (55 / 24 : ℝ) - 1 =
      (55 / 24 : ℝ) * y⁻¹ - 1 := by
    calc
      _ = (Real.sqrt (55 / 24 : ℝ) * Real.sqrt (55 / 24 : ℝ)) * y⁻¹ - 1 := by ring
      _ = _ := by rw [hw]
  rw [heq, abs_le]
  constructor <;> nlinarith [hlo, hhi]

end
end SquareIce.FiniteCell.FocalSlitArithmetic
