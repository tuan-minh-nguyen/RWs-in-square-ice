import SquareIce.Components.AEChangingCellResidualAreaGluing

/-! # Representing the checkerboard phase and an odd grid by a single offset -/

set_option autoImplicit false

open MeasureTheory
open SquareIce.CellGrid
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.CelisoDuality.AEChangingCellResidual.AreaGluing

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

local instance (U : Rect) : NeZero U.m := ⟨U.hm.ne'⟩
local instance (U : Rect) : NeZero U.n := ⟨U.hn.ne'⟩
local instance (U : Rect) : IsProbabilityMeasure (offsetLaw U) := by
  unfold offsetLaw
  infer_instance

/-- A grid of twice the side lengths. -/
abbrev doubleCell (U : Rect) : Rect :=
  ⟨2 * U.m, 2 * U.n, Nat.mul_pos (by decide) U.hm, Nat.mul_pos (by decide) U.hn⟩

private def splitOffset (m : ℕ) (x : ZMod (2 * m)) : Phase × ZMod m :=
  (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2) x,
    ZMod.castHom (dvd_mul_left m 2) (ZMod m) x)

private def phaseOffset (U : Rect) (θ : GridOffset (doubleCell U)) : Phase × GridOffset U :=
  ((splitOffset U.m θ.1).1 + (splitOffset U.n θ.2).1,
    (splitOffset U.m θ.1).2, (splitOffset U.n θ.2).2)

/-- The phase is the parity of the sum of the two residues. We retain
the original arrow configuration and reduce both offsets to the grid. -/
def phaseOffsetMap (U : Rect) (a : Environment × GridOffset (doubleCell U)) :
    Ω × GridOffset U :=
  ((a.1, (phaseOffset U a.2).1), (phaseOffset U a.2).2)

theorem measurable_phaseOffsetMap (U : Rect) : Measurable (phaseOffsetMap U) := by
  have hm : Measurable (fun a : Environment × GridOffset (doubleCell U) => phaseOffset U a.2) :=
    (measurable_of_finite (phaseOffset U)).comp measurable_snd
  exact (measurable_fst.prodMk hm.fst).prodMk hm.snd

@[simp] theorem phaseOffsetMap_arrows (U : Rect) (a : Environment × GridOffset (doubleCell U)) :
    (phaseOffsetMap U a).1.1 = a.1 := rfl

theorem phaseOffsetMap_translate (U : Rect) (z : Lattice)
    (a : Environment × GridOffset (doubleCell U)) :
    phaseOffsetMap U (jointTranslate (doubleCell U) z a) =
      augmentedJointTranslate U z (phaseOffsetMap U a) := by
  have hn (y : Phase) : -y = y := by revert y; decide
  rcases a with ⟨ω, θ, η⟩
  simp only [phaseOffsetMap, phaseOffset, splitOffset, jointTranslate, augmentedJointTranslate,
    offsetCast, augTranslate, phaseIncrement, map_sub, map_intCast,
    Prod.mk_sub_mk]
  congr 2
  simp only [sub_eq_add_neg, hn]
  abel

private def splitOffsetEquiv (m : ℕ) (h : Odd m) : ZMod (2*m) ≃ Phase × ZMod m :=
  Equiv.ofBijective (splitOffset m) (by
    have he : splitOffset m = (ZMod.chineseRemainder h.coprime_two_left).toEquiv := by
      funext x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      simp [splitOffset]
      rfl
    rw [he]
    exact Equiv.bijective _)

private def phaseOffsetEquiv (U : Rect) (h : Odd U.m) (h' : Odd U.n) :
    GridOffset (doubleCell U) ≃ (Phase × GridOffset U) × Phase :=
  ((splitOffsetEquiv U.m h).prodCongr (splitOffsetEquiv U.n h')).trans
    { toFun := fun a => ((a.1.1 + a.2.1, a.1.2, a.2.2), a.2.1)
      invFun := fun a => ((a.1.1 - a.2, a.1.2.1), (a.2, a.1.2.2))
      left_inv := by intro a; simp
      right_inv := by intro a; simp }

/-- Every fixed phase and grid offset can be realized on the doubled cell. -/
theorem phaseOffsetMap_surjective (U : Rect) (ho : Odd U.m) (ho' : Odd U.n) :
    Function.Surjective (phaseOffsetMap U) := by
  rintro ⟨⟨ω, σ⟩, θ⟩
  obtain ⟨ξ, he⟩ := (phaseOffsetEquiv U ho ho').surjective ((σ, θ), 0)
  exact ⟨(ω, ξ), congrArg (fun p : (Phase × GridOffset U) × Phase =>
    ((ω, p.1.1), p.1.2)) he⟩

private theorem uniform_atom {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] [Nonempty α] (x : α) :
    (PMF.uniformOfFintype α).toMeasure {x} = (Fintype.card α : ENNReal)⁻¹ := by
  rw [PMF.toMeasure_uniformOfFintype_apply _ (measurableSet_singleton x)]
  simp

private theorem phaseOffsetEquiv_preserving (U : Rect) (h : Odd U.m) (h' : Odd U.n) :
    MeasurePreserving (phaseOffsetEquiv U h h') (offsetLaw (doubleCell U))
      ((phaseLaw.prod (offsetLaw U)).prod phaseLaw) := by
  let e := phaseOffsetEquiv U h h'
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton ?_⟩
  rintro ⟨⟨σ, θ⟩, τ⟩
  change (Measure.map e (offsetLaw (doubleCell U))) _ = _
  have he (y : (Phase × GridOffset U) × Phase) : e ⁻¹' {y} = {e.symm y} := by
    ext x
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _),
    he]
  unfold offsetLaw phaseLaw
  rw [uniform_atom, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [uniform_atom, uniform_atom, uniform_atom, Fintype.card_congr e]
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness)),
    ENNReal.mul_inv (Or.inr (by finiteness)) (Or.inl (by finiteness))]

/-- For odd sides a uniform offset on the doubled grid produces a fair
phase and a uniform offset, independent of each other and of the arrows. -/
theorem measurePreserving_phaseOffsetMap (D : StationaryModel) (U : Rect)
    (ho : Odd U.m) (ho' : Odd U.n) :
    MeasurePreserving (phaseOffsetMap U) (jointLaw D (doubleCell U))
      ((law D).prod (offsetLaw U)) := by
  have h : MeasurePreserving (phaseOffset U) (offsetLaw (doubleCell U))
      (phaseLaw.prod (offsetLaw U)) :=
    measurePreserving_fst.comp (phaseOffsetEquiv_preserving U ho ho')
  exact (measurePreserving_prodAssoc D.π phaseLaw (offsetLaw U)).symm.comp
    ((MeasurePreserving.id D.π).prod h)

end
end SquareIce.FiniteCell.ShortInterval
