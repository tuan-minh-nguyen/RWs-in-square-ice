import SquareIce.TorusLimit.FiberRadius
import SquareIce.TorusLimit.ZeroWinding

/-!
# An exact wired radius numerator on the flat odd-height family

This file calibrates the genuine `2 ^ card FreeComponent` numerator on an
explicit family of nonnegative periodic heights. It proves no polynomial
radius tail and makes no support-cardinality approximation to that numerator.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

local instance wiredRadiusCalibrationPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000

/-- The parity of a torus vertex, tested on its canonical representative. -/
lemma oddFace_planeRepresentative_iff {n : ℕ} (u : Vertex n) :
    OddFace (planeRepresentative u) ↔ Odd (u.1.val + u.2.val) := by
  change Odd ((u.1.val : ℤ) + (u.2.val : ℤ)) ↔ Odd (u.1.val + u.2.val)
  norm_cast

/-- The odd elements of `Fin (2*m)`, paired with their index. -/
def oddFinEquiv (m : ℕ) : {k : Fin (2 * m) // Odd k.val} ≃ Fin m where
  toFun k := ⟨k.1.val / 2, by obtain ⟨r, hr⟩ := k.2; omega⟩
  invFun j := ⟨⟨2 * j.val + 1, by have hj := j.isLt; omega⟩,
    show Odd (2 * j.val + 1) from ⟨j.val, by omega⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    obtain ⟨r, hr⟩ := k.2
    dsimp
    omega
  right_inv j := by apply Fin.ext; dsimp; omega

/-- The even elements of `Fin (2*m)`, paired with their index. -/
def evenFinEquiv (m : ℕ) : {k : Fin (2 * m) // Even k.val} ≃ Fin m where
  toFun k := ⟨k.1.val / 2, by obtain ⟨r, hr⟩ := k.2; omega⟩
  invFun j := ⟨⟨2 * j.val, by have hj := j.isLt; omega⟩,
    show Even (2 * j.val) from ⟨j.val, by omega⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    obtain ⟨r, hr⟩ := k.2
    dsimp
    omega
  right_inv j := by apply Fin.ext; dsimp; omega

lemma odd_zmod_iff_odd_fin {m : ℕ} [NeZero (2 * m)] (a : ZMod (2 * m)) :
    Odd a.val ↔ Odd (((ZMod.finEquiv (2 * m)).symm a : Fin (2 * m)).val) := by
  rw [finEquiv_symm_val]

lemma even_zmod_iff_even_fin {m : ℕ} [NeZero (2 * m)] (a : ZMod (2 * m)) :
    Even a.val ↔ Even (((ZMod.finEquiv (2 * m)).symm a : Fin (2 * m)).val) := by
  rw [finEquiv_symm_val]

/-- Exact enumeration of odd residues on an even torus coordinate. -/
def oddZModEquiv (m : ℕ) [NeZero (2 * m)] :
    {a : ZMod (2 * m) // Odd a.val} ≃ Fin m :=
  (Equiv.subtypeEquiv (ZMod.finEquiv (2 * m)).symm odd_zmod_iff_odd_fin).trans
    (oddFinEquiv m)

/-- Exact enumeration of even residues on an even torus coordinate. -/
def evenZModEquiv (m : ℕ) [NeZero (2 * m)] :
    {a : ZMod (2 * m) // Even a.val} ≃ Fin m :=
  (Equiv.subtypeEquiv (ZMod.finEquiv (2 * m)).symm even_zmod_iff_even_fin).trans
    (evenFinEquiv m)

@[simp] lemma card_odd_zmod (m : ℕ) [NeZero (2 * m)] :
    Fintype.card {a : ZMod (2 * m) // Odd a.val} = m := by
  rw [Fintype.card_congr (oddZModEquiv m), Fintype.card_fin]

@[simp] lemma card_even_zmod (m : ℕ) [NeZero (2 * m)] :
    Fintype.card {a : ZMod (2 * m) // Even a.val} = m := by
  rw [Fintype.card_congr (evenZModEquiv m), Fintype.card_fin]

lemma sum_odd_count_zmod {m : ℕ} [NeZero (2 * m)] (a : ZMod (2 * m)) :
    (∑ b : ZMod (2 * m), if Odd (a.val + b.val) then 1 else 0) = m := by
  rcases Nat.even_or_odd a.val with ha | ha
  · have hadd (b : ZMod (2 * m)) : Odd (a.val + b.val) ↔ Odd b.val := by
      rw [Nat.odd_add]
      have hna : ¬ Odd a.val := fun h => (Nat.not_even_iff_odd.mpr h) ha
      simp [hna, Nat.not_even_iff_odd]
    simp_rw [hadd]
    have hc := card_odd_zmod m
    rw [Fintype.card_subtype, Finset.card_filter] at hc
    simpa using hc
  · have hadd (b : ZMod (2 * m)) : Odd (a.val + b.val) ↔ Even b.val := by
      rw [Nat.odd_add]
      simp only [ha, true_iff]
    simp_rw [hadd]
    have hc := card_even_zmod m
    rw [Fintype.card_subtype, Finset.card_filter] at hc
    simpa using hc

/-- There are exactly `2*m^2` odd faces on the `(2*m)`-torus. -/
theorem card_odd_faces (m : ℕ) [NeZero (2 * m)] :
    Fintype.card {u : Vertex (2 * m) // OddFace (planeRepresentative u)} =
      2 * m ^ 2 := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter]
  simp_rw [oddFace_planeRepresentative_iff]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_odd_count_zmod]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

/-- Plane height which is zero on even faces and one on odd faces. -/
noncomputable def flatOddHeight (z : Lattice) : ℤ := zeroEvenHeight 0 true z

lemma flatOddHeight_apply (z : Lattice) :
    flatOddHeight z = if EvenFace z then 0 else 1 := by
  by_cases hz : EvenFace z <;> simp [flatOddHeight, zeroEvenHeight, hz]

lemma flatOddHeight_zero : flatOddHeight 0 = 0 := zeroEvenHeight_zero 0 true

lemma flatOddHeight_oneLipschitz : OneLipschitz flatOddHeight :=
  zeroEvenHeight_oneLipschitz 0 true

lemma evenFace_add_even_displacement {x z : Lattice}
    (hz₁ : Even z.1) (hz₂ : Even z.2) :
    EvenFace (x + z) ↔ EvenFace x := by
  obtain ⟨a, ha⟩ := hz₁
  obtain ⟨b, hb⟩ := hz₂
  rcases evenFace_or_oddFace x with hx | hx
  · obtain ⟨c, hc⟩ := hx
    constructor
    · intro _
      exact ⟨c, hc⟩
    · intro _
      exact ⟨c + a + b, by dsimp at ha hb hc ⊢; omega⟩
  · have hx' : ¬ EvenFace x := not_evenFace_of_oddFace hx
    constructor
    · intro he
      exact False.elim (hx' (by
        obtain ⟨d, hd⟩ := he
        refine ⟨d - a - b, ?_⟩
        obtain ⟨c, hc⟩ := hx
        dsimp at ha hb hc hd ⊢
        omega))
    · intro he
      exact False.elim (hx' he)

/-- The flat odd height descends to every even torus. -/
noncomputable def flatOddTorusHeight (m : ℕ) : TorusHeight (2 * m) where
  val := ⟨flatOddHeight, flatOddHeight_zero, flatOddHeight_oneLipschitz⟩
  property x := by
    have hn₁ : Even ((2 * m : ℕ) : ℤ) := ⟨(m : ℤ), by
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      ring⟩
    have hn₀ : Even (0 : ℤ) := ⟨0, by simp⟩
    constructor
    · change flatOddHeight (x + (((2 * m : ℕ) : ℤ), 0)) = flatOddHeight x
      simp only [flatOddHeight_apply]
      rw [evenFace_add_even_displacement hn₁ hn₀]
    · change flatOddHeight (x + (0, ((2 * m : ℕ) : ℤ))) = flatOddHeight x
      simp only [flatOddHeight_apply]
      rw [evenFace_add_even_displacement hn₀ hn₁]

/-- Its nonnegative absolute profile. -/
noncomputable def flatOddProfile (m : ℕ) : NonnegativeTorusHeight (2 * m) :=
  ⟨flatOddTorusHeight m, fun z => by
    rw [show (flatOddTorusHeight m).1.1 z = flatOddHeight z from rfl,
      flatOddHeight_apply]
    split_ifs <;> norm_num⟩

lemma flatOddProfile_apply (m : ℕ) (z : Lattice) :
    (flatOddProfile m).1.1.1 z = if EvenFace z then 0 else 1 :=
  flatOddHeight_apply z

lemma flatOdd_torusHeightAt (m : ℕ) (u : Vertex (2 * m)) :
    torusHeightAt (flatOddTorusHeight m) u =
      if EvenFace (planeRepresentative u) then 0 else 1 :=
  flatOddHeight_apply (planeRepresentative u)

lemma flatOdd_pos_iff (m : ℕ) (u : Vertex (2 * m)) :
    0 < torusHeightAt (flatOddTorusHeight m) u ↔
      OddFace (planeRepresentative u) := by
  rw [flatOdd_torusHeightAt]
  by_cases hu : EvenFace (planeRepresentative u)
  · have hno : ¬ OddFace (planeRepresentative u) := not_oddFace_of_evenFace hu
    simp [hu, hno]
  · have ho : OddFace (planeRepresentative u) := Int.not_even_iff_odd.mp hu
    simp [hu, ho]

/-- The positive support is exactly the odd torus faces. -/
def flatOddSupportEquiv (m : ℕ) : positiveSupport (flatOddProfile m) ≃
    {u : Vertex (2 * m) // OddFace (planeRepresentative u)} :=
  Equiv.subtypeEquiv (Equiv.refl _) (flatOdd_pos_iff m)

/-- Ordinary torus steps alternate parity, so no edge joins two positive
vertices of the flat odd profile. -/
lemma flatOdd_noPositiveAdj (m : ℕ) [NeZero (2 * m)]
    (u v : positiveSupport (flatOddProfile m)) :
    ¬ (positiveSupportGraph (flatOddProfile m)).Adj u v := by
  intro huv
  obtain ⟨_hne, x, y, hxy, hx, hy⟩ := huv
  have hu := u.2
  have hv := v.2
  change 0 < torusHeightAt (flatOddTorusHeight m) u.1 at hu
  change 0 < torusHeightAt (flatOddTorusHeight m) v.1 at hv
  have hux : torusHeightAt (flatOddTorusHeight m) u.1 = flatOddHeight x :=
    torusHeightAt_eq_of_vertexMod (flatOddTorusHeight m) hx
  have hvy : torusHeightAt (flatOddTorusHeight m) v.1 = flatOddHeight y :=
    torusHeightAt_eq_of_vertexMod (flatOddTorusHeight m) hy
  rw [hux] at hu
  rw [hvy] at hv
  rw [flatOddHeight_apply] at hu
  rw [flatOddHeight_apply] at hv
  rcases evenFace_or_oddFace x with hxe | hxo
  · rw [if_pos hxe] at hu
    exact (lt_irrefl 0 hu)
  · have hye := evenFace_of_odd_adjacent (adjacent_symm hxy) hxo
    rw [if_pos hye] at hv
    exact (lt_irrefl 0 hv)

lemma flatOdd_eq_of_reachable (m : ℕ) [NeZero (2 * m)]
    {u v : positiveSupport (flatOddProfile m)}
    (huv : (positiveSupportGraph (flatOddProfile m)).Reachable u v) : u = v := by
  rw [SimpleGraph.reachable_eq_reflTransGen] at huv
  induction huv with
  | refl => rfl
  | tail _ hstep _ => exact False.elim (flatOdd_noPositiveAdj m _ _ hstep)

/-- Every component of the flat positive-support graph is one odd vertex. -/
def flatOddComponentEquiv (m : ℕ) [NeZero (2 * m)] :
    positiveSupport (flatOddProfile m) ≃ PositiveComponent (flatOddProfile m) :=
  Equiv.ofBijective
    (fun u => (positiveSupportGraph (flatOddProfile m)).connectedComponentMk u)
    ⟨fun _ _ huv => flatOdd_eq_of_reachable m (SimpleGraph.ConnectedComponent.exact huv),
      fun c => SimpleGraph.ConnectedComponent.ind (fun u => ⟨u, rfl⟩) c⟩

/-- Wiring removes exactly the odd vertices in `B`: no two such vertices can
merge, so this is an equivalence rather than a support-count estimate. -/
def flatOddFreeEquiv (m : ℕ) [NeZero (2 * m)] (B : Set (Vertex (2 * m))) :
    {u : positiveSupport (flatOddProfile m) // u.1 ∉ B} ≃
      FreeComponent (flatOddProfile m) B :=
  Equiv.subtypeEquiv (flatOddComponentEquiv m) (fun u => by
    constructor
    · intro huB htouch
      obtain ⟨v, hvB, hvc⟩ := htouch
      have hvu : v = u := flatOdd_eq_of_reachable m
        (SimpleGraph.ConnectedComponent.exact hvc)
      subst v
      exact huB hvB
    · intro htouch huB
      apply htouch
      exact ⟨u, huB, rfl⟩)

/-- With empty wiring these are exactly all the odd vertices. -/
def flatOddFreeEmptyEquiv (m : ℕ) [NeZero (2 * m)] :
    positiveSupport (flatOddProfile m) ≃
      FreeComponent (flatOddProfile m) (∅ : Set (Vertex (2 * m))) :=
  (flatOddComponentEquiv m).trans
    { toFun := fun c => ⟨c, by simp [ComponentTouches]⟩
      invFun := fun c => c.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

@[simp] lemma card_flatOdd_support (m : ℕ) [NeZero (2 * m)] :
    Fintype.card (positiveSupport (flatOddProfile m)) = 2 * m ^ 2 :=
  (Fintype.card_congr (flatOddSupportEquiv m)).trans (card_odd_faces m)

/-- The flat odd profile with no wired vertices. -/
def flatOddBoundaryProfileEmpty (m : ℕ) [NeZero (2 * m)] :
    PositiveBoundaryProfile (2 * m) (∅ : Set (Vertex (2 * m))) :=
  ⟨flatOddProfile m, by simp [PositiveBoundaryCondition]⟩

@[simp] lemma card_free_flatOdd_empty (m : ℕ) [NeZero (2 * m)] :
    Fintype.card (FreeComponent (flatOddProfile m) (∅ : Set (Vertex (2 * m)))) =
      2 * m ^ 2 := by
  calc
    Fintype.card (FreeComponent (flatOddProfile m) (∅ : Set (Vertex (2 * m)))) =
        Fintype.card (positiveSupport (flatOddProfile m)) :=
      (Fintype.card_congr (flatOddFreeEmptyEquiv m)).symm
    _ = Fintype.card {u : Vertex (2 * m) // OddFace (planeRepresentative u)} :=
      Fintype.card_congr (flatOddSupportEquiv m)
    _ = 2 * m ^ 2 := card_odd_faces m

/-- The exact exponential sign-fiber weight at scale `2*m`, with no support
cardinality surrogate: the exponent is the actual free-component count. -/
theorem flatOdd_weight_empty (m : ℕ) [NeZero (2 * m)] :
    positiveBoundaryWeight (flatOddBoundaryProfileEmpty m) = (2 : ℝ) ^ (2 * m ^ 2) := by
  change (2 : ℝ) ^ Fintype.card
    (FreeComponent (flatOddProfile m) (∅ : Set (Vertex (2 * m)))) = _
  rw [card_free_flatOdd_empty]

/-- The same profile with one of its odd vertices positively wired. -/
def flatOddBoundaryProfileSingleton (m : ℕ) [NeZero (2 * m)]
    (b : positiveSupport (flatOddProfile m)) :
    PositiveBoundaryProfile (2 * m) ({b.1} : Set (Vertex (2 * m))) :=
  ⟨flatOddProfile m, by
    intro u hu
    rw [Set.mem_singleton_iff] at hu
    subst u
    exact b.2⟩

@[simp] lemma card_free_flatOdd_singleton (m : ℕ) [NeZero (2 * m)]
    (b : positiveSupport (flatOddProfile m)) :
    Fintype.card (FreeComponent (flatOddProfile m) ({b.1} : Set (Vertex (2 * m)))) =
      2 * m ^ 2 - 1 := by
  calc
    Fintype.card (FreeComponent (flatOddProfile m) ({b.1} : Set (Vertex (2 * m)))) =
        Fintype.card {u : positiveSupport (flatOddProfile m) //
          u.1 ∉ ({b.1} : Set (Vertex (2 * m)))} :=
      (Fintype.card_congr (flatOddFreeEquiv m {b.1})).symm
    _ = Fintype.card (positiveSupport (flatOddProfile m)) - 1 := by
      simp only [Set.mem_singleton_iff]
      rw [Fintype.card_subtype_compl (fun u : positiveSupport (flatOddProfile m) =>
        u.1 = b.1)]
      congr 1
      simpa only [Subtype.ext_iff] using (Fintype.card_subtype_eq b)
    _ = 2 * m ^ 2 - 1 := by rw [card_flatOdd_support]

/-- Wiring one odd vertex removes exactly one factor of two, including the
subtraction in the exponent, at every scale. -/
theorem flatOdd_weight_singleton (m : ℕ) [NeZero (2 * m)]
    (b : positiveSupport (flatOddProfile m)) :
    positiveBoundaryWeight (flatOddBoundaryProfileSingleton m b) =
      (2 : ℝ) ^ (2 * m ^ 2 - 1) := by
  change (2 : ℝ) ^ Fintype.card
    (FreeComponent (flatOddProfile m) ({b.1} : Set (Vertex (2 * m)))) = _
  rw [card_free_flatOdd_singleton]

/-- Any set of odd faces is admissible as positive wiring for this profile. -/
def flatOddBoundaryProfile (m : ℕ) [NeZero (2 * m)] (B : Set (Vertex (2 * m)))
    (hB : ∀ u ∈ B, OddFace (planeRepresentative u)) :
    PositiveBoundaryProfile (2 * m) B :=
  ⟨flatOddProfile m, fun u hu => (flatOdd_pos_iff m u).2 (hB u hu)⟩

/-- Exact weight after arbitrary admissible wiring, parameterized by the
remaining odd vertices rather than by the unweighted profile support. -/
theorem flatOdd_weight (m : ℕ) [NeZero (2 * m)] (B : Set (Vertex (2 * m)))
    (hB : ∀ u ∈ B, OddFace (planeRepresentative u)) :
    positiveBoundaryWeight (flatOddBoundaryProfile m B hB) =
      (2 : ℝ) ^ Fintype.card {u : positiveSupport (flatOddProfile m) // u.1 ∉ B} := by
  change (2 : ℝ) ^ Fintype.card (FreeComponent (flatOddProfile m) B) = _
  congr 1
  exact (Fintype.card_congr (flatOddFreeEquiv m B)).symm

/-- The positive value of the seed in `zeroEvenHeight` is irrelevant when
its Boolean sign is `true`. -/
lemma flatOddHeight_eq_zeroEvenHeight (seed : Lattice) :
    flatOddHeight = zeroEvenHeight seed true := by
  funext z
  by_cases hz : EvenFace z <;> simp [flatOddHeight, zeroEvenHeight, hz]

/-- Every agreement-complement component of the flat odd height is a
singleton, and its finite dual radius is one. -/
theorem flatOdd_complementComponent (seed : Lattice) (hseed : OddFace seed) :
    complementComponent flatOddHeight seed = {seed} := by
  rw [flatOddHeight_eq_zeroEvenHeight seed]
  exact complementComponent_zeroEvenHeight hseed true

theorem flatOdd_dualRadius (seed : Lattice) (hseed : OddFace seed)
    (hC : (complementComponent flatOddHeight seed).Finite) :
    dualRadius flatOddHeight seed hC = 1 := by
  have hC' : (complementComponent (zeroEvenHeight seed true) seed).Finite := by
    rw [← flatOddHeight_eq_zeroEvenHeight seed]
    exact hC
  have hr := dualRadius_zeroEvenHeight hseed true hC'
  simpa only [flatOddHeight_eq_zeroEvenHeight seed] using hr

@[simp] theorem flatOdd_componentRadiusTop (seed : Lattice) (hseed : OddFace seed) :
    componentRadiusTop flatOddHeight seed = 1 := by
  have hC : (complementComponent flatOddHeight seed).Finite := by
    rw [flatOdd_complementComponent seed hseed]
    exact Set.finite_singleton seed
  rw [componentRadiusTop_of_finite hC, flatOdd_dualRadius seed hseed hC]
  norm_num

/-- On this profile the genuine radius event is exactly `L < 1`. -/
lemma flatOdd_absoluteRadiusGt_iff (m : ℕ) (seed : Lattice) (hseed : OddFace seed)
    (L : ℝ) :
    AbsoluteComponentRadiusGt seed L (flatOddProfile m) ↔ L < 1 := by
  change ENNReal.ofReal L < componentRadiusTop (flatOddProfile m).1.1.1 seed ↔ L < 1
  rw [show (flatOddProfile m).1.1.1 = flatOddHeight from rfl,
    flatOdd_componentRadiusTop seed hseed, ENNReal.ofReal_lt_one]

/-- The actual summand in the finite wired `2 ^ card FreeComponent` radius
numerator. No unweighted profile count or normalization appears here. -/
theorem flatOdd_radiusEventWeight (m : ℕ) [NeZero (2 * m)]
    (B : Set (Vertex (2 * m))) (hB : ∀ u ∈ B, OddFace (planeRepresentative u))
    (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L)
        (flatOddBoundaryProfile m B hB) =
      if L < 1 then
        (2 : ℝ) ^ Fintype.card {u : positiveSupport (flatOddProfile m) // u.1 ∉ B}
      else 0 := by
  change (if AbsoluteComponentRadiusGt seed L (flatOddProfile m) then
    positiveBoundaryWeight (flatOddBoundaryProfile m B hB) else 0) = _
  rw [flatOdd_absoluteRadiusGt_iff m seed hseed, flatOdd_weight]

/-- Unwired calibration of the actual radius numerator: exponential volume
scaling for `L < 1`, and exactly zero for every `1 ≤ L`. -/
theorem flatOdd_radiusEventWeight_empty (m : ℕ) [NeZero (2 * m)]
    (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L)
        (flatOddBoundaryProfileEmpty m) =
      if L < 1 then (2 : ℝ) ^ (2 * m ^ 2) else 0 := by
  change (if AbsoluteComponentRadiusGt seed L (flatOddProfile m) then
    positiveBoundaryWeight (flatOddBoundaryProfileEmpty m) else 0) = _
  rw [flatOdd_absoluteRadiusGt_iff m seed hseed, flatOdd_weight_empty]

/-- One-site positively wired calibration of the same genuine numerator. -/
theorem flatOdd_radiusEventWeight_singleton (m : ℕ) [NeZero (2 * m)]
    (b : positiveSupport (flatOddProfile m))
    (seed : Lattice) (hseed : OddFace seed) (L : ℝ) :
    positiveBoundaryEventWeight (AbsoluteComponentRadiusGt seed L)
        (flatOddBoundaryProfileSingleton m b) =
      if L < 1 then (2 : ℝ) ^ (2 * m ^ 2 - 1) else 0 := by
  change (if AbsoluteComponentRadiusGt seed L (flatOddProfile m) then
    positiveBoundaryWeight (flatOddBoundaryProfileSingleton m b) else 0) = _
  rw [flatOdd_absoluteRadiusGt_iff m seed hseed, flatOdd_weight_singleton]

end
end SquareIce.TorusLimit
