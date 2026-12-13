/-
Copyright (c) 2026 Square Ice formalisation contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SquareIce.Analysis.FiniteCell.ComplexCellContinuation

/-!
# Actual square-ice cell coordinates for the complex continuation

This module instantiates the complex normal equations with the existing
finite-dimensional `FiniteCell` potential and residual maps, the actual
zero-boundary variation submodule and the grid stream operator.  The basis
choices are noncomputable but explicit: `stdOrthonormalBasis` on each real
finite-dimensional space.  No variable stream or random walk is complexified.
-/

open Set Function Matrix Complex
open scoped Topology BigOperators ComplexOrder InnerProductSpace

namespace SquareIce.Analysis.GridComplexCellContinuation

noncomputable section

open SquareIce.FiniteCell
open SquareIce.Analysis.ComplexCellContinuation

variable {E D : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]

/-- The potential component `(F,J) ↦ (F,0)` in the residual splitting. -/
def potentialPart : PairSpace E →ₗ[ℝ] PairSpace E where
  toFun x := pair (WithLp.fst x) 0
  map_add' x y := by apply pair_ext <;> simp
  map_smul' a x := by apply pair_ext <;> simp

/-- The unscaled flux residual `(F,J) ↦ (0,J-KF)`. -/
def residualPart (K : E →ₗ[ℝ] E) : PairSpace E →ₗ[ℝ] PairSpace E where
  toFun x := pair 0 (WithLp.snd x - K (WithLp.fst x))
  map_add' x y := by apply pair_ext <;> simp [map_add, sub_eq_add_neg] ; abel
  map_smul' a x := by apply pair_ext <;> simp [map_smul, smul_sub]

private abbrev cellIndex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :=
  Fin (Module.finrank ℝ (PairSpace E))

private abbrev variationIndex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ (PairSpace E)) := Fin (Module.finrank ℝ V)

private abbrev datumIndex (D : Type*) [NormedAddCommGroup D]
    [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] :=
  Fin (Module.finrank ℝ (PairSpace D))

/-- Cell coordinates of the potential factor. -/
def cellPotentialMatrix : Matrix (cellIndex E) (cellIndex E) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace E)).toBasis
    (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (potentialPart (E := E))

/-- Cell coordinates of the unscaled flux residual. -/
def cellResidualMatrix (K : E →ₗ[ℝ] E) : Matrix (cellIndex E) (cellIndex E) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace E)).toBasis
    (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (residualPart K)

/-- Coordinates of a basis of the actual zero-boundary variation submodule. -/
def cellVariationMatrix (U S : Submodule ℝ E) :
    Matrix (cellIndex E) (variationIndex (pairSubspace U S)) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (pairSubspace U S)).toBasis
    (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (pairSubspace U S).subtype

/-- Coordinates of the constant datum embedding. -/
def cellDatumMatrix (c : D →ₗ[ℝ] E) : Matrix (cellIndex E) (datumIndex D) ℝ :=
  LinearMap.toMatrix (stdOrthonormalBasis ℝ (PairSpace D)).toBasis
    (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (constantMap c)

private lemma coords_symm {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (b : OrthonormalBasis ι ℝ H) (x : ι → ℝ) :
    (b.toBasis.repr (b.toBasis.repr.symm
      (Finsupp.equivFunOnFinite.symm x)) : ι → ℝ) = x := by
  rw [LinearEquiv.apply_symm_apply]
  exact Finsupp.equivFunOnFinite.apply_symm_apply x

private lemma toMatrix_mulVec_eq_zero_iff {ι κ H G : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (b : OrthonormalBasis ι ℝ H) (b' : OrthonormalBasis κ ℝ G)
    (f : H →ₗ[ℝ] G) (x : ι → ℝ) :
    (LinearMap.toMatrix b.toBasis b'.toBasis f) *ᵥ x = 0 ↔
      f (b.toBasis.repr.symm (Finsupp.equivFunOnFinite.symm x)) = 0 := by
  let X := b.toBasis.repr.symm (Finsupp.equivFunOnFinite.symm x)
  have hX : (b.toBasis.repr X : ι → ℝ) = x := coords_symm b x
  have hrepr := LinearMap.toMatrix_mulVec_repr b.toBasis b'.toBasis f X
  constructor
  · intro h
    change f X = 0
    have hz : (b'.toBasis.repr (f X) : κ → ℝ) = 0 := by
      rw [← hrepr, hX]
      exact h
    apply b'.toBasis.repr.injective
    ext i
    have hi := congrFun hz i
    simpa using hi
  · intro h
    calc
      (LinearMap.toMatrix b.toBasis b'.toBasis f) *ᵥ x =
          (LinearMap.toMatrix b.toBasis b'.toBasis f) *ᵥ
            (b.toBasis.repr X : ι → ℝ) := by rw [hX]
      _ = (b'.toBasis.repr (f X) : κ → ℝ) := hrepr
      _ = 0 := by rw [h]; simp

private lemma toMatrix_mulVec_injective {ι κ H G : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (b : OrthonormalBasis ι ℝ H) (b' : OrthonormalBasis κ ℝ G)
    (f : H →ₗ[ℝ] G) (hf : Function.Injective f) :
    Function.Injective (LinearMap.toMatrix b.toBasis b'.toBasis f).mulVec := by
  intro x y hxy
  have hzero : (LinearMap.toMatrix b.toBasis b'.toBasis f) *ᵥ (x - y) = 0 := by
    rw [mulVec_sub, hxy, sub_self]
  have hfzero := (toMatrix_mulVec_eq_zero_iff b b' f (x - y)).mp hzero
  have hv : b.toBasis.repr.symm (Finsupp.equivFunOnFinite.symm (x - y)) = 0 := by
    apply hf
    simpa using hfzero
  have hc : x - y = 0 := by
    have hcoord := coords_symm b (x - y)
    rw [hv] at hcoord
    simpa using hcoord.symm
  exact sub_eq_zero.mp hc

private lemma ofRealMatrix_mulVec_re {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℂ) :
    (fun i => ((ofRealMatrix A *ᵥ x) i).re) = A *ᵥ (fun j => (x j).re) := by
  ext i
  simp [Matrix.mulVec, dotProduct, ofRealMatrix]

private lemma ofRealMatrix_mulVec_im {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℂ) :
    (fun i => ((ofRealMatrix A *ᵥ x) i).im) = A *ᵥ (fun j => (x j).im) := by
  ext i
  simp [Matrix.mulVec, dotProduct, ofRealMatrix]

private lemma ofRealMatrix_injective {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (hA : Function.Injective A.mulVec) :
    Function.Injective (ofRealMatrix A).mulVec := by
  intro x y hxy
  funext j
  apply Complex.ext
  · have hr : A *ᵥ (fun i => (x i).re) = A *ᵥ (fun i => (y i).re) := by
      rw [← ofRealMatrix_mulVec_re, ← ofRealMatrix_mulVec_re, hxy]
    exact congrFun (hA hr) j
  · have hi : A *ᵥ (fun i => (x i).im) = A *ᵥ (fun i => (y i).im) := by
      rw [← ofRealMatrix_mulVec_im, ← ofRealMatrix_mulVec_im, hxy]
    exact congrFun (hA hi) j

private lemma complex_commonKernel {r₁ r₂ n : Type*} [Fintype r₁] [Fintype r₂]
    [Fintype n] (C₁ : Matrix r₁ n ℝ) (C₂ : Matrix r₂ n ℝ)
    (hKill : ∀ v : n → ℝ, C₁ *ᵥ v = 0 → C₂ *ᵥ v = 0 → v = 0) :
    ∀ v : n → ℂ, ofRealMatrix C₁ *ᵥ v = 0 → ofRealMatrix C₂ *ᵥ v = 0 → v = 0 := by
  intro v h₁ h₂
  have h₁r : C₁ *ᵥ (fun i => (v i).re) = 0 := by
    rw [← ofRealMatrix_mulVec_re, h₁]
    ext i
    rfl
  have h₂r : C₂ *ᵥ (fun i => (v i).re) = 0 := by
    rw [← ofRealMatrix_mulVec_re, h₂]
    ext i
    rfl
  have h₁i : C₁ *ᵥ (fun i => (v i).im) = 0 := by
    rw [← ofRealMatrix_mulVec_im, h₁]
    ext i
    rfl
  have h₂i : C₂ *ᵥ (fun i => (v i).im) = 0 := by
    rw [← ofRealMatrix_mulVec_im, h₂]
    ext i
    rfl
  have hr := hKill _ h₁r h₂r
  have hi := hKill _ h₁i h₂i
  funext j
  apply Complex.ext
  · exact congrFun hr j
  · exact congrFun hi j

/-- The coordinate variation columns are injective, including after scalar
extension to `ℂ`. -/
lemma cellVariationMatrix_complex_injective (U S : Submodule ℝ E) :
    Function.Injective (ofRealMatrix (cellVariationMatrix (E := E) U S)).mulVec := by
  apply ofRealMatrix_injective
  apply toMatrix_mulVec_injective
  exact Subtype.coe_injective

/-- The potential and unscaled residual factors have no common nonzero
kernel.  This is the elementary cell identity `F=0`, `J-KF=0 ⇒ (F,J)=0`. -/
lemma cell_commonKernel (K : E →ₗ[ℝ] E) :
    ∀ v : cellIndex E → ℂ, ofRealMatrix (cellPotentialMatrix (E := E)) *ᵥ v = 0 →
      ofRealMatrix (cellResidualMatrix K) *ᵥ v = 0 → v = 0 := by
  apply complex_commonKernel
  intro x hp hr
  let b := stdOrthonormalBasis ℝ (PairSpace E)
  let X := b.toBasis.repr.symm (Finsupp.equivFunOnFinite.symm x)
  have hp' : potentialPart (E := E) X = 0 :=
    (toMatrix_mulVec_eq_zero_iff b b (potentialPart (E := E)) x).mp hp
  have hr' : residualPart K X = 0 :=
    (toMatrix_mulVec_eq_zero_iff b b (residualPart K) x).mp hr
  have hF : WithLp.fst X = 0 := congrArg WithLp.fst hp'
  have hR : WithLp.snd X - K (WithLp.fst X) = 0 := congrArg WithLp.snd hr'
  have hJ : WithLp.snd X = 0 := by
    rw [hF, map_zero, sub_zero] at hR
    exact hR
  have hX : X = 0 := pair_ext hF hJ
  have hx : (b.toBasis.repr X : cellIndex E → ℝ) = x := coords_symm b x
  rw [← hx, hX]
  simp

private lemma inner_cellOperator_split (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E)
    (x y : PairSpace E) :
    inner ℝ x (cellOperator ν K y) =
      ν * inner ℝ (potentialPart x) (potentialPart y) +
        ν⁻¹ * inner ℝ (residualPart K x) (residualPart K y) := by
  rw [← inner_cellOperator ν hν K]
  change inner ℝ
    (pair (Real.sqrt ν • WithLp.fst x)
      (Real.sqrt ν⁻¹ • (WithLp.snd x - K (WithLp.fst x))))
    (pair (Real.sqrt ν • WithLp.fst y)
      (Real.sqrt ν⁻¹ • (WithLp.snd y - K (WithLp.fst y)))) =
    ν * (inner ℝ (WithLp.fst x) (WithLp.fst y) + inner ℝ (0 : E) 0) +
      ν⁻¹ * (inner ℝ (0 : E) 0 +
        inner ℝ (WithLp.snd x - K (WithLp.fst x))
          (WithLp.snd y - K (WithLp.fst y)))
  simp only [inner_pair, real_inner_smul_left, real_inner_smul_right,
    inner_zero_right, add_zero]
  have hs₁ := Real.mul_self_sqrt hν.le
  have hs₂ := Real.mul_self_sqrt (inv_nonneg.mpr hν.le)
  linear_combination
    (inner ℝ (WithLp.fst x) (WithLp.fst y)) * hs₁ +
      (inner ℝ (WithLp.snd x - K (WithLp.fst x))
        (WithLp.snd y - K (WithLp.fst y))) * hs₂

private lemma toMatrix_gram_entry {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (b : OrthonormalBasis ι ℝ H) (T : H →ₗ[ℝ] H) (i j : ι) :
    ((LinearMap.toMatrix b.toBasis b.toBasis T)ᵀ *
      LinearMap.toMatrix b.toBasis b.toBasis T) i j = inner ℝ (T (b i)) (T (b j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.repr_apply_apply]
  calc
    _ = ∑ l, inner ℝ (T (b i)) (b l) * inner ℝ (b l) (T (b j)) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [real_inner_comm (b l)]
    _ = _ := b.sum_inner_mul_inner _ _

private lemma ofRealMatrix_conjTranspose_grid {m n : Type*} (A : Matrix m n ℝ) :
    (ofRealMatrix A)ᴴ = (ofRealMatrix A)ᵀ := by
  ext i j
  simp [Matrix.conjTranspose_apply]

private lemma ofRealMatrix_mul_self {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) :
    (ofRealMatrix A)ᴴ * ofRealMatrix A = ofRealMatrix (Aᵀ * A) := by
  rw [ofRealMatrix_conjTranspose_grid]
  change (A.map Complex.ofReal)ᵀ * A.map Complex.ofReal = (Aᵀ * A).map Complex.ofReal
  rw [← Matrix.transpose_map]
  exact (Matrix.map_mul (f := Complex.ofRealHom) (L := Aᵀ) (M := A)).symm

/-- At a real positive coefficient, the continued energy matrix is literally
`ofReal` of the matrix of the existing `FiniteCell.cellOperator`. -/
theorem energyMatrix_ofReal_cellOperator (ν : ℝ) (hν : 0 < ν) (K : E →ₗ[ℝ] E) :
    energyMatrix (ofRealMatrix (cellPotentialMatrix (E := E)))
      (ofRealMatrix (cellResidualMatrix K)) (ν : ℂ) =
    ofRealMatrix (LinearMap.toMatrix
      (stdOrthonormalBasis ℝ (PairSpace E)).toBasis
      (stdOrthonormalBasis ℝ (PairSpace E)).toBasis (cellOperator ν K)) := by
  let b := stdOrthonormalBasis ℝ (PairSpace E)
  ext i j
  have hg₁ : ((ofRealMatrix (cellPotentialMatrix (E := E)))ᴴ *
      ofRealMatrix (cellPotentialMatrix (E := E))) i j =
      ofRealMatrix ((cellPotentialMatrix (E := E))ᵀ *
        cellPotentialMatrix (E := E)) i j := by
    exact congrFun (congrFun (ofRealMatrix_mul_self (cellPotentialMatrix (E := E))) i) j
  have hg₂ : ((ofRealMatrix (cellResidualMatrix K))ᴴ *
      ofRealMatrix (cellResidualMatrix K)) i j =
      ofRealMatrix ((cellResidualMatrix K)ᵀ * cellResidualMatrix K) i j := by
    exact congrFun (congrFun (ofRealMatrix_mul_self (cellResidualMatrix K)) i) j
  have he₁ : ((cellPotentialMatrix (E := E))ᵀ * cellPotentialMatrix (E := E)) i j =
      inner ℝ (potentialPart (b i)) (potentialPart (b j)) := by
    simpa only [cellPotentialMatrix] using
      (toMatrix_gram_entry b (potentialPart (E := E)) i j)
  have he₂ : ((cellResidualMatrix K)ᵀ * cellResidualMatrix K) i j =
      inner ℝ (residualPart K (b i)) (residualPart K (b j)) := by
    simpa only [cellResidualMatrix] using
      (toMatrix_gram_entry b (residualPart K) i j)
  have he₁c : ofRealMatrix ((cellPotentialMatrix (E := E))ᵀ *
      cellPotentialMatrix (E := E)) i j =
      (inner ℝ (potentialPart (b i)) (potentialPart (b j)) : ℂ) := by
    exact congrArg Complex.ofReal he₁
  have he₂c : ofRealMatrix ((cellResidualMatrix K)ᵀ *
      cellResidualMatrix K) i j =
      (inner ℝ (residualPart K (b i)) (residualPart K (b j)) : ℂ) := by
    exact congrArg Complex.ofReal he₂
  simp only [energyMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hg₁, hg₂, he₁c, he₂c]
  simp only [Matrix.map_apply, ofRealMatrix, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  change (ν : ℂ) * (inner ℝ (potentialPart (b i)) (potentialPart (b j)) : ℂ) +
      (ν⁻¹ : ℂ) * (inner ℝ (residualPart K (b i)) (residualPart K (b j)) : ℂ) =
    (inner ℝ (b i) (cellOperator ν K (b j)) : ℂ)
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_inv] using
    (congrArg Complex.ofReal
      (inner_cellOperator_split ν hν K (b i) (b j))).symm

/-- The continued response of the literal finite cell. -/
def continuedCellResponseMatrix (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (z : ℂ) : Matrix (cellIndex E) (datumIndex D) ℂ :=
  responseMatrix (cellVariationMatrix U S) (cellDatumMatrix c)
    (ofRealMatrix (cellPotentialMatrix (E := E)))
    (ofRealMatrix (cellResidualMatrix K)) z

/-- The continued coarse matrix of the literal finite cell. -/
def continuedCellCoarseMatrix (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E)
    (U S : Submodule ℝ E) (z : ℂ) : Matrix (datumIndex D) (datumIndex D) ℂ :=
  coarseMatrix (cellVariationMatrix U S) (cellDatumMatrix c)
    (ofRealMatrix (cellPotentialMatrix (E := E)))
    (ofRealMatrix (cellResidualMatrix K)) z

/-- Holomorphicity of the genuine finite-cell continuation. -/
theorem continuedCellCoarseMatrix_differentiableOn
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E) :
    DifferentiableOn ℂ (continuedCellCoarseMatrix K c U S) rightHalfPlane := by
  exact coarseMatrix_differentiableOn _ _ _ _
    (cellVariationMatrix_complex_injective U S) (cell_commonKernel K)

/-- Compact-uniform local boundedness of every actual cell entry. -/
theorem continuedCellCoarseMatrix_boundedOn_compact
    (K : E →ₗ[ℝ] E) (c : D →ₗ[ℝ] E) (U S : Submodule ℝ E)
    {Kdom : Set ℂ} (hK : IsCompact Kdom) (hsub : Kdom ⊆ rightHalfPlane)
    (i j : datumIndex D) :
    ∃ M : ℝ, ∀ z ∈ Kdom, ‖continuedCellCoarseMatrix K c U S z i j‖ ≤ M := by
  exact coarseMatrix_boundedOn_compact _ _ _ _
    (cellVariationMatrix_complex_injective U S) (cell_commonKernel K) hK hsub i j

open SquareIce.CellGrid
open SquareIce.Analysis.JoukowskiTwoConstants

/-- The continued coarse matrix of the actual weighted rectangular square-ice
cell and its original face stream. -/
def gridCoarseContinuation (R : Rect) (h : R.Face → ℝ) (z : ℂ) :
    Matrix (datumIndex (EuclideanSpace ℝ (Fin 2)))
      (datumIndex (EuclideanSpace ℝ (Fin 2))) ℂ :=
  continuedCellCoarseMatrix (Rect.streamOperator R h)
    (FiniteCell.Grid.datumConstant R) (Rect.potZero R) (Rect.solZero R) z

/-- Holomorphicity for the actual square-ice grid. -/
theorem gridCoarseContinuation_differentiableOn (R : Rect) (h : R.Face → ℝ) :
    DifferentiableOn ℂ (gridCoarseContinuation R h) rightHalfPlane := by
  exact continuedCellCoarseMatrix_differentiableOn _ _ _ _

/-- Compact-uniform local bounds for the actual square-ice grid entries. -/
theorem gridCoarseContinuation_boundedOn_compact (R : Rect) (h : R.Face → ℝ)
    {Kdom : Set ℂ} (hK : IsCompact Kdom) (hsub : Kdom ⊆ rightHalfPlane)
    (i j : datumIndex (EuclideanSpace ℝ (Fin 2))) :
    ∃ M : ℝ, ∀ z ∈ Kdom, ‖gridCoarseContinuation R h z i j‖ ≤ M := by
  exact continuedCellCoarseMatrix_boundedOn_compact _ _ _ _ hK hsub i j

/-- The square-ice grid continuation consumes the explicit half-plane margin
and the existing Joukowski--Hadamard two-constants theorem directly. -/
theorem gridCoarseContinuation_sub_one_entry_norm_ofReal_left_le
    (R : Rect) (h : R.Face → ℝ)
    {c L ε M Q x : ℝ} (hL : 0 < L) (hmargin : 0 < c - L * (Q + 1))
    (hx : x < c - 2 * L) (hQ : joukowskiRadius ((c - x) / L) < Q)
    (i j : datumIndex (EuclideanSpace ℝ (Fin 2)))
    (hM : ∀ z ∈ joukowskiLayer c L Q,
      ‖(gridCoarseContinuation R h z - (1 : Matrix
        (datumIndex (EuclideanSpace ℝ (Fin 2)))
        (datumIndex (EuclideanSpace ℝ (Fin 2))) ℂ)) i j‖ ≤ M)
    (hε : ∀ y ∈ focalSlit c L,
      ‖(gridCoarseContinuation R h (y : ℂ) - (1 : Matrix
        (datumIndex (EuclideanSpace ℝ (Fin 2)))
        (datumIndex (EuclideanSpace ℝ (Fin 2))) ℂ)) i j‖ ≤ ε) :
    ‖(gridCoarseContinuation R h (x : ℂ) - (1 : Matrix
      (datumIndex (EuclideanSpace ℝ (Fin 2)))
      (datumIndex (EuclideanSpace ℝ (Fin 2))) ℂ)) i j‖ ≤
      ε ^ (1 - Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) *
        M ^ (Real.log (joukowskiRadius ((c - x) / L)) / Real.log Q) := by
  exact coarseMatrix_sub_one_entry_norm_ofReal_left_le _ _ _ _
    (cellVariationMatrix_complex_injective (Rect.potZero R) (Rect.solZero R))
    (cell_commonKernel (Rect.streamOperator R h)) hL hmargin hx hQ i j hM hε

end
end SquareIce.Analysis.GridComplexCellContinuation
