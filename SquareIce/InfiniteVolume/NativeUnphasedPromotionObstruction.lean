import SquareIce.InfiniteVolume.NativeBoundedCumulativeCutoffBridge

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Set

namespace SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi

open SquareIce SquareIce.Environment
open SquareIce.Components SquareIce.ComponentBandBridge
open SquareIce.ComponentBandBridge.ComponentNormalized
open SquareIce.InfiniteVolume SquareIce.TorusLimit
open SquareIce.InfiniteVolume.StationaryModel
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.Analysis.CumulativeNormalizedGeneration

noncomputable section

/-- Agreement at zero and at one odd anchor spreads to every face. -/
theorem eq_of_covariant_zero_and_odd
    (H : BoundedEvenCovariantFaceField) (G : BoundedCovariantFaceField)
    {a : Lattice} (ha : OddFace a)
    (h0 : ∀ ω, G.toFun ω 0 = H.toFun ω 0)
    (haG : ∀ ω, G.toFun ω a = H.toFun ω a) :
    ∀ ω x, G.toFun ω x = H.toFun ω x := by
  intro ω x
  rcases evenFace_or_oddFace x with hx | hx
  · calc
      G.toFun ω x = G.toFun (translate x ω) 0 := by
        simpa using (G.covariant x ω 0).symm
      _ = H.toFun (translate x ω) 0 := h0 _
      _ = H.toFun ω x := by
        simpa using H.covariant x hx ω 0
  · let z := x - a
    have hz : EvenFace z := evenFace_sub_of_oddFace hx ha
    calc
      G.toFun ω x = G.toFun (translate z ω) a := by
        have h := (G.covariant z ω a).symm
        simpa only [show a + z = x by dsimp [z]; abel] using h
      _ = H.toFun (translate z ω) a := haG _
      _ = H.toFun ω x := by
        have h := H.covariant z hz ω a
        simpa only [show a + z = x by dsimp [z]; abel] using h

/-- Stationarity spreads two AE anchor agreements to every face. -/
theorem ae_eq_of_covariant_zero_and_odd
    (D : StationaryModel)
    (H : BoundedEvenCovariantFaceField) (G : BoundedCovariantFaceField)
    {a : Lattice} (ha : OddFace a)
    (h0 : ∀ᵐ ω ∂D.π, G.toFun ω 0 = H.toFun ω 0)
    (haG : ∀ᵐ ω ∂D.π, G.toFun ω a = H.toFun ω a) :
    ∀ x, ∀ᵐ ω ∂D.π, G.toFun ω x = H.toFun ω x := by
  intro x
  rcases evenFace_or_oddFace x with hx | hx
  · filter_upwards [D.ae_translate x h0] with ω hω
    calc
      G.toFun ω x = G.toFun (translate x ω) 0 := by
        simpa using (G.covariant x ω 0).symm
      _ = H.toFun (translate x ω) 0 := hω
      _ = H.toFun ω x := by
        simpa using H.covariant x hx ω 0
  · let z := x - a
    have hz : EvenFace z := evenFace_sub_of_oddFace hx ha
    filter_upwards [D.ae_translate z haG] with ω hω
    calc
      G.toFun ω x = G.toFun (translate z ω) a := by
        have h := (G.covariant z ω a).symm
        simpa only [show a + z = x by dsimp [z]; abel] using h
      _ = H.toFun (translate z ω) a := hω
      _ = H.toFun ω x := by
        have h := H.covariant z hz ω a
        simpa only [show a + z = x by dsimp [z]; abel] using h

/-- Existing four-face promotion forces agreement at every face. -/
theorem EvenCumulativeCutoffDictionary.promote_forces_ae_eq
    {D : StationaryModel} {H : BoundedEvenCovariantFaceField} {N : ℕ}
    (_C : EvenCumulativeCutoffDictionary D H N) (G : BoundedCovariantFaceField)
    (_hY : ∀ᵐ ω ∂D.π, G.toFun ω (-step 1) = H.toFun ω (-step 1))
    (hX : ∀ᵐ ω ∂D.π, G.toFun ω (-step 0) = H.toFun ω (-step 0))
    (_hD : ∀ᵐ ω ∂D.π,
      G.toFun ω (-(step 0 + step 1)) = H.toFun ω (-(step 0 + step 1)))
    (h0 : ∀ᵐ ω ∂D.π, G.toFun ω 0 = H.toFun ω 0) :
    ∀ x, ∀ᵐ ω ∂D.π, G.toFun ω x = H.toFun ω x := by
  apply ae_eq_of_covariant_zero_and_odd D H G
      (a := -step 0) (by norm_num [OddFace, Int.odd_iff, step]) h0 hX

/-- Four-face promotion requires full covariance of the original field. -/
theorem EvenCumulativeCutoffDictionary.promote_requires_covariant
    {D : StationaryModel} {H : BoundedEvenCovariantFaceField} {N : ℕ}
    (C : EvenCumulativeCutoffDictionary D H N) (G : BoundedCovariantFaceField)
    (hY : ∀ᵐ ω ∂D.π, G.toFun ω (-step 1) = H.toFun ω (-step 1))
    (hX : ∀ᵐ ω ∂D.π, G.toFun ω (-step 0) = H.toFun ω (-step 0))
    (hD : ∀ᵐ ω ∂D.π,
      G.toFun ω (-(step 0 + step 1)) = H.toFun ω (-(step 0 + step 1)))
    (h0 : ∀ᵐ ω ∂D.π, G.toFun ω 0 = H.toFun ω 0)
    (z x : Lattice) :
    ∀ᵐ ω ∂D.π, H.toFun (translate z ω) x = H.toFun ω (x + z) := by
  have heq := C.promote_forces_ae_eq G hY hX hD h0
  filter_upwards [D.ae_translate z (heq x), heq (x + z)] with ω htrans hface
  calc
    H.toFun (translate z ω) x = G.toFun (translate z ω) x := htrans.symm
    _ = G.toFun ω (x + z) := G.covariant z ω x
    _ = H.toFun ω (x + z) := hface

end
end SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi
