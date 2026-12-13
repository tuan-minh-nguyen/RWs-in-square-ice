import SquareIce.Analysis.FiniteCell.ConstantStreamFiniteTrial

/-! # The finite-cell datum, its physical basis and the constant shear -/

open scoped InnerProductSpace
open SquareIce.FiniteCell SquareIce.FiniteCell.Response
open SquareIce.FiniteCell.CellIsotropy SquareIce.FiniteCell.Perturbation

noncomputable section

namespace SquareIce.FiniteCell.ConstantStreamResponse

/-- Convert a pair in the `L²` direct sum to the ordinary coordinate datum. -/
def datumOf (P : Datum2) : Datum :=
  (planeOf (WithLp.fst P), planeOf (WithLp.snd P))

@[simp] lemma pairOf_datumOf (P : Datum2) : pairOf (datumOf P) = P := by
  apply pair_ext <;> simp [datumOf, pairOf]

@[simp] lemma datumOf_pairOf (X : Datum) : datumOf (pairOf X) = X := by
  rcases X with ⟨⟨p₀, p₁⟩, ⟨q₀, q₁⟩⟩
  rfl

end SquareIce.FiniteCell.ConstantStreamResponse

namespace SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

open SquareIce.FiniteCell.ConstantStreamResponse

/-- The native `Datum2` form of the constant-height shear
`(p,q) ↦ (p,q-C_c p)`. -/
def shearDatum (c : ℝ) (P : Datum2) : Datum2 :=
  pair (WithLp.fst P)
    (WithLp.snd P - vectorOf (constantData c (planeOf (WithLp.fst P))))

@[simp] lemma fst_shearDatum (c : ℝ) (P : Datum2) :
    WithLp.fst (shearDatum c P) = WithLp.fst P := rfl

@[simp] lemma snd_shearDatum (c : ℝ) (P : Datum2) :
    WithLp.snd (shearDatum c P) =
      WithLp.snd P - vectorOf (constantData c (planeOf (WithLp.fst P))) := rfl

/-- The native shear agrees with the ordinary-coordinate perturbation API. -/
lemma shearDatum_eq_pairOf (c : ℝ) (P : Datum2) :
    shearDatum c P = pairOf (shear c (datumOf P)) := by
  apply pair_ext
  · simp [shearDatum, pairOf, datumOf]
  · simp only [snd_shearDatum, pairOf, shear, datumOf, withLp_snd_pair,
      LinearMap.coe_mk, AddHom.coe_mk]
    apply (WithLp.ext_iff 2).mpr
    funext i
    fin_cases i <;> simp [vectorOf, planeOf]

end SquareIce.CelisoDuality.AEChangingCellResidual.ConstantShear

namespace SquareIce.InfiniteVolume.StationaryCellTrial

/-- Canonical product-basis vectors are the physical potential/flux axes. -/
@[simp] lemma datum2Basis_inl (k : Fin 2) :
    datum2Basis (Sum.inl k) = pair (EuclideanSpace.single k (1 : ℝ)) 0 := by
  rw [show datum2Basis (Sum.inl k) =
      (OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin 2) ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) (Sum.inl k) from rfl,
    OrthonormalBasis.prod_apply]
  apply pair_ext <;> simp [EuclideanSpace.basisFun_apply]

@[simp] lemma datum2Basis_inr (k : Fin 2) :
    datum2Basis (Sum.inr k) = pair 0 (EuclideanSpace.single k (1 : ℝ)) := by
  rw [show datum2Basis (Sum.inr k) =
      (OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin 2) ℝ)
        (EuclideanSpace.basisFun (Fin 2) ℝ)) (Sum.inr k) from rfl,
    OrthonormalBasis.prod_apply]
  apply pair_ext <;> simp [EuclideanSpace.basisFun_apply]

/-- Coordinates of a datum in the literal `Fin 4` matrix indexing. -/
def datumCoordinates (Q : Datum2) : Fin 4 → ℝ := fun i =>
  (datum2Basis.repr Q) (finSumFinEquiv.symm i)

@[simp] lemma datumCoordinates_pair_inl (p q : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    datumCoordinates (pair p q) (finSumFinEquiv (m := 2) (n := 2) (Sum.inl k)) = p.ofLp k := by
  simp only [datumCoordinates, Equiv.symm_apply_apply,
    OrthonormalBasis.repr_apply_apply, datum2Basis_inl, inner_pair,
    PiLp.inner_apply, PiLp.single_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp

@[simp] lemma datumCoordinates_pair_inr (p q : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    datumCoordinates (pair p q) (finSumFinEquiv (m := 2) (n := 2) (Sum.inr k)) = q.ofLp k := by
  simp only [datumCoordinates, Equiv.symm_apply_apply,
    OrthonormalBasis.repr_apply_apply, datum2Basis_inr, inner_pair,
    inner_zero_left, zero_add, PiLp.inner_apply, PiLp.single_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial]
  simp

end SquareIce.InfiniteVolume.StationaryCellTrial

end
