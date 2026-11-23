import SquareIce.Components.ActualBandCovariance

/-!
# A one-family shifted-seed construction for actual component bands

For an even lattice vector `z`, an arbitrary `ActualBandData` family determines
another such family whose seeds are translated by `-z`.  Environment
translation is surjective: every `ω` is `translate z (translate (-z) ω)`.
Consequently the original family's finiteness at the translated preimage
supplies all component-finiteness fields of the shifted family.  The literal
signed values then satisfy exact covariance, with no second family assumed.
-/

open scoped BigOperators

namespace SquareIce
namespace ComponentBandBridge

open ComponentTranslation
open Components
open InfiniteVolume

noncomputable section

namespace ActualBandData

variable {ι : Type*}

/-- Translate every seed of an actual band by `-z`, for even `z`.
Component finiteness in an arbitrary environment is obtained by evaluating
`B.finiteComponent` at the inverse-translated environment. -/
def shiftedSeeds (B : ActualBandData ι) (z : Lattice) (hz : EvenFace z) :
    ActualBandData ι where
  seed i := B.seed i - z
  oddSeed i := oddFace_sub_of_even (B.oddSeed i) hz
  seed_injective := by
    intro i j hij
    apply B.seed_injective
    exact sub_left_injective hij
  finiteComponent ω i := by
    have hfin : (complementComponent
        (normalizedHeight (translate (-z) ω)) (B.seed i)).Finite :=
      B.finiteComponent (translate (-z) ω) i
    have hshift : (complementComponent
        (normalizedHeight (translate z (translate (-z) ω)))
        (B.seed i - z)).Finite := by
      apply finite_complementComponent_normalizedHeight_translate
        (translate (-z) ω) hz (B.seed i - z)
      simpa only [sub_add_cancel] using hfin
    simpa only [translate_translate, add_neg_cancel, translate_zero] using hshift
  scale := B.scale

@[simp] lemma shiftedSeeds_seed (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (i : ι) :
    (B.shiftedSeeds z hz).seed i = B.seed i - z := rfl

@[simp] lemma shiftedSeeds_scale (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) :
    (B.shiftedSeeds z hz).scale = B.scale := rfl

/-- The shifted family really has finite components in every environment.
This exposing corollary makes clear that no finiteness premise on `C` remains. -/
theorem shiftedSeeds_finiteComponent (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (ω : Environment) (i : ι) :
    (complementComponent (normalizedHeight ω)
      ((B.shiftedSeeds z hz).seed i)).Finite :=
  (B.shiftedSeeds z hz).finiteComponent ω i

/-- The same active components occur on both sides; in particular, no second
independent finiteness witness occurs in this finset covariance statement. -/
theorem components_shiftedSeeds_translate (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    B.components (x + z) ω =
      (B.shiftedSeeds z hz).components x (translate z ω) := by
  have h := components_translate_of_equiv B (B.shiftedSeeds z hz) z hz
    (Equiv.refl ι) (fun _ => rfl) rfl x ω
  simpa only [Equiv.refl_toEmbedding, Finset.map_refl] using h

/-- Active-fibre covariance at an arbitrary environment. -/
theorem components_shiftedSeeds (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    B.components (x + z) (translate (-z) ω) =
      (B.shiftedSeeds z hz).components x ω := by
  have h := B.components_shiftedSeeds_translate z hz x (translate (-z) ω)
  simpa only [translate_translate, add_neg_cancel, translate_zero] using h

/-- Exact covariance for the single family obtained by shifting the seeds. -/
theorem value_shiftedSeeds_translate (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    (B.shiftedSeeds z hz).value x (translate z ω) =
      B.value (x + z) ω := by
  exact value_translate_of_equiv B (B.shiftedSeeds z hz) z hz (Equiv.refl ι)
    (fun _ => rfl) rfl x ω

/-- Covariance at a wholly arbitrary environment, using its translated
preimage.  This is equivalent to `value_shiftedSeeds_translate` by translation
invertibility. -/
theorem value_shiftedSeeds (B : ActualBandData ι) (z : Lattice)
    (hz : EvenFace z) (x : Lattice) (ω : Environment) :
    (B.shiftedSeeds z hz).value x ω =
      B.value (x + z) (translate (-z) ω) := by
  have h := B.value_shiftedSeeds_translate z hz x (translate (-z) ω)
  simpa only [translate_translate, add_neg_cancel, translate_zero] using h

/-- Applying the construction twice composes the seed displacements. -/
lemma shiftedSeeds_seed_shiftedSeeds (B : ActualBandData ι) (z w : Lattice)
    (hz : EvenFace z) (hw : EvenFace w) (i : ι) :
    ((B.shiftedSeeds z hz).shiftedSeeds w hw).seed i =
      B.seed i - (z + w) := by
  simp only [shiftedSeeds_seed]
  abel

end ActualBandData

end
end ComponentBandBridge
end SquareIce

#print axioms SquareIce.ComponentBandBridge.ActualBandData.shiftedSeeds
#print axioms SquareIce.ComponentBandBridge.ActualBandData.shiftedSeeds_finiteComponent
#print axioms SquareIce.ComponentBandBridge.ActualBandData.components_shiftedSeeds_translate
#print axioms SquareIce.ComponentBandBridge.ActualBandData.components_shiftedSeeds
#print axioms SquareIce.ComponentBandBridge.ActualBandData.value_shiftedSeeds_translate
#print axioms SquareIce.ComponentBandBridge.ActualBandData.value_shiftedSeeds
#print axioms SquareIce.ComponentBandBridge.ActualBandData.shiftedSeeds_seed_shiftedSeeds
