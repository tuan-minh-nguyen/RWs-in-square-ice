import SquareIce.TorusLimit.FiniteExpectation
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-!
# The exact height lattice and finite torus FKG interface

The lattice operation is on normalized integer heights, not on arrows.  The
unit-jump preservation argument uses the parity identity from `Height.lean`.
No logarithmic variance estimate and no infinite-volume statement is assumed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

/-- Local lattice step for two graph homomorphisms with the same parity at
each vertex.  This is the elementary arithmetic behind the lattice property
of uniform square-ice heights. -/
lemma abs_max_min_sub_eq_one {a b c d : ℤ}
    (hac : a ≡ c [ZMOD 2]) (hbd : b ≡ d [ZMOD 2])
    (hab : |a - b| = 1) (hcd : |c - d| = 1) :
    |max a c - max b d| = 1 ∧ |min a c - min b d| = 1 := by
  have hac' : a % 2 = c % 2 := hac
  have hbd' : b % 2 = d % 2 := hbd
  rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hab with hab | hab
  <;> rcases (abs_eq (by omega : (0 : ℤ) ≤ 1)).mp hcd with hcd | hcd
  <;> rcases le_total a c with h | h <;> rcases le_total b d with k | k
  <;> simp [max_eq_left, max_eq_right, min_eq_left, min_eq_right, h, k,
    not_le.mpr, abs_eq (by omega : (0 : ℤ) ≤ 1)]
  all_goals omega

/-- Normalized one-Lipschitz heights are a sublattice of all integer
functions on the plane. -/
def normalizedHeightSublattice : Sublattice (Lattice → ℤ) where
  carrier := {h | h 0 = 0 ∧ OneLipschitz h}
  supClosed' := by
    intro a ha b hb
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    intro x y hxy
    exact (abs_max_min_sub_eq_one
      ((height_modEq_two ha.1 ha.2 x).trans (height_modEq_two hb.1 hb.2 x).symm)
      ((height_modEq_two ha.1 ha.2 y).trans (height_modEq_two hb.1 hb.2 y).symm)
      (ha.2 x y hxy) (hb.2 x y hxy)).1
  infClosed' := by
    intro a ha b hb
    refine ⟨by simp [ha.1, hb.1], ?_⟩
    intro x y hxy
    exact (abs_max_min_sub_eq_one
      ((height_modEq_two ha.1 ha.2 x).trans (height_modEq_two hb.1 hb.2 x).symm)
      ((height_modEq_two ha.1 ha.2 y).trans (height_modEq_two hb.1 hb.2 y).symm)
      (ha.2 x y hxy) (hb.2 x y hxy)).2

/-- Pointwise order and lattice operations on the existing normalized-height
type.  Evaluation of `sup` and `inf` is definitionally `max` and `min`. -/
instance normalizedHeightDistribLattice : DistribLattice NormalizedHeight :=
  inferInstanceAs (DistribLattice ↥normalizedHeightSublattice)

@[simp] lemma normalizedHeight_sup_apply (a b : NormalizedHeight) (x : Lattice) :
    (a ⊔ b).1 x = max (a.1 x) (b.1 x) := rfl

@[simp] lemma normalizedHeight_inf_apply (a b : NormalizedHeight) (x : Lattice) :
    (a ⊓ b).1 x = min (a.1 x) (b.1 x) := rfl

/-- The two period equations needed for a normalized full-plane height to
descend to an `n`-torus. -/
def PeriodicHeight (n : ℕ) (h : NormalizedHeight) : Prop :=
  ∀ x : Lattice, h.1 (x + ((n : ℤ), 0)) = h.1 x ∧
    h.1 (x + (0, (n : ℤ))) = h.1 x

/-- Heights with both periods, with the origin normalization retained. -/
def TorusHeight (n : ℕ) := {h : NormalizedHeight // PeriodicHeight n h}

/-- Periodicity is preserved by pointwise maxima and minima. -/
def torusHeightSublattice (n : ℕ) : Sublattice NormalizedHeight where
  carrier := {h | PeriodicHeight n h}
  supClosed' := by
    intro a ha b hb x
    change max (a.1 (x + ((n : ℤ), 0))) (b.1 (x + ((n : ℤ), 0))) = max (a.1 x) (b.1 x) ∧
      max (a.1 (x + (0, (n : ℤ)))) (b.1 (x + (0, (n : ℤ)))) = max (a.1 x) (b.1 x)
    rw [(ha x).1, (hb x).1, (ha x).2, (hb x).2]
    exact ⟨rfl, rfl⟩
  infClosed' := by
    intro a ha b hb x
    change min (a.1 (x + ((n : ℤ), 0))) (b.1 (x + ((n : ℤ), 0))) = min (a.1 x) (b.1 x) ∧
      min (a.1 (x + (0, (n : ℤ)))) (b.1 (x + (0, (n : ℤ)))) = min (a.1 x) (b.1 x)
    rw [(ha x).1, (hb x).1, (ha x).2, (hb x).2]
    exact ⟨rfl, rfl⟩

instance torusHeightDistribLattice (n : ℕ) : DistribLattice (TorusHeight n) :=
  inferInstanceAs (DistribLattice ↥(torusHeightSublattice n))

@[simp] lemma torusHeight_sup_apply (n : ℕ) (a b : TorusHeight n) (x : Lattice) :
    (a ⊔ b).1.1 x = max (a.1.1 x) (b.1.1 x) := rfl

@[simp] lemma torusHeight_inf_apply (n : ℕ) (a b : TorusHeight n) (x : Lattice) :
    (a ⊓ b).1.1 x = min (a.1.1 x) (b.1.1 x) := rfl

/-- Zero winding turns the two period heights into the two full periodicity
identities.  Translation invariance of the arrow lift supplies every shifted
period equation; no additional height hypothesis is introduced. -/
theorem normalizedHeight_periodic_of_zeroWinding {n : ℕ} [NeZero n]
    (ω : IceEnvironment n) (hω : ZeroWinding ω) :
    PeriodicHeight n ⟨normalizedHeight (periodicLift ω),
      normalizedHeight_zero _, normalizedHeight_oneLipschitz _⟩ := by
  let Ω := periodicLift ω
  have hx : translate ((n : ℤ), 0) Ω = Ω := by
    rw [← periodicLift_translate n ω ((n : ℤ), 0)]
    simp [vertexMod]
    change periodicLift (((0, 0) : Vertex n) +ᵥ ω) = Ω
    rw [show ((0, 0) : Vertex n) = 0 by rfl, zero_vadd]
  have hy : translate (0, (n : ℤ)) Ω = Ω := by
    rw [← periodicLift_translate n ω (0, (n : ℤ))]
    simp [vertexMod]
    change periodicLift (((0, 0) : Vertex n) +ᵥ ω) = Ω
    rw [show ((0, 0) : Vertex n) = 0 by rfl, zero_vadd]
  have hp := zeroWinding_periodicHeight ω hω
  intro x
  have hxx := congrFun (normalizedHeight_translate Ω ((n : ℤ), 0)) x
  have hyy := congrFun (normalizedHeight_translate Ω (0, (n : ℤ))) x
  rw [hx, hp.2, sub_zero] at hxx
  rw [hy, hp.1, sub_zero] at hyy
  exact ⟨hxx.symm, hyy.symm⟩

/-- The normalized periodic height of an actual zero-winding torus arrow
configuration. -/
def zeroWindingHeight {n : ℕ} [NeZero n] (ω : ZeroWindingEnvironment n) :
    TorusHeight n :=
  ⟨⟨normalizedHeight (periodicLift ω.1), normalizedHeight_zero _,
    normalizedHeight_oneLipschitz _⟩,
    normalizedHeight_periodic_of_zeroWinding ω.1 ω.2⟩

@[simp] lemma zeroWindingHeight_apply {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) (x : Lattice) :
    (zeroWindingHeight ω).1.1 x = normalizedHeight (periodicLift ω.1) x := rfl

/-- A period is stable under every integer multiple, including negative ones. -/
lemma periodicHeight_horizontal_int (n : ℕ) {h : NormalizedHeight}
    (hh : PeriodicHeight n h) (x : Lattice) (k : ℤ) :
    h.1 (x + (k * (n : ℤ), 0)) = h.1 x := by
  induction k using Int.induction_on with
  | zero => exact congrArg (fun z : Lattice => h.1 z) (by ext <;> simp)
  | succ k ih =>
      calc
        h.1 (x + (((k + 1 : ℕ) : ℤ) * (n : ℕ), 0)) =
            h.1 ((x + ((k : ℤ) * (n : ℤ), 0)) + ((n : ℤ), 0)) := by
              apply congrArg (fun z : Lattice => h.1 z)
              ext <;> simp <;> ring
        _ = h.1 (x + ((k : ℤ) * (n : ℤ), 0)) := (hh _).1
        _ = h.1 x := ih
  | pred k ih =>
      calc
        h.1 (x + ((-((k : ℤ)) - 1) * (n : ℕ), 0)) =
            h.1 (x + ((-(k : ℤ)) * (n : ℤ), 0) - ((n : ℤ), 0)) := by
              apply congrArg (fun z : Lattice => h.1 z)
              ext <;> simp <;> ring
        _ = h.1 (x + ((-(k : ℤ)) * (n : ℤ), 0)) := by
          have hk := (hh (x + ((-(k : ℤ)) * (n : ℕ), 0) - ((n : ℤ), 0))).1
          rw [show x + ((-(k : ℤ)) * (n : ℕ), 0) - ((n : ℤ), 0) + ((n : ℤ), 0) =
            x + ((-(k : ℤ)) * (n : ℕ), 0) by abel] at hk
          exact hk.symm
        _ = h.1 x := ih

/-- The vertical counterpart of `periodicHeight_horizontal_int`. -/
lemma periodicHeight_vertical_int (n : ℕ) {h : NormalizedHeight}
    (hh : PeriodicHeight n h) (x : Lattice) (k : ℤ) :
    h.1 (x + (0, k * (n : ℤ))) = h.1 x := by
  induction k using Int.induction_on with
  | zero => exact congrArg (fun z : Lattice => h.1 z) (by ext <;> simp)
  | succ k ih =>
      calc
        h.1 (x + (0, ((k + 1 : ℕ) : ℤ) * (n : ℕ))) =
            h.1 ((x + (0, (k : ℤ) * (n : ℤ))) + (0, (n : ℤ))) := by
              apply congrArg (fun z : Lattice => h.1 z)
              ext <;> simp <;> ring
        _ = h.1 (x + (0, (k : ℤ) * (n : ℤ))) := (hh _).2
        _ = h.1 x := ih
  | pred k ih =>
      calc
        h.1 (x + (0, (-((k : ℤ)) - 1) * (n : ℕ))) =
            h.1 (x + (0, (-(k : ℤ)) * (n : ℤ)) - (0, (n : ℤ))) := by
              apply congrArg (fun z : Lattice => h.1 z)
              ext <;> simp <;> ring
        _ = h.1 (x + (0, (-(k : ℤ)) * (n : ℤ))) := by
          have hk := (hh (x + (0, (-(k : ℤ)) * (n : ℕ)) - (0, (n : ℤ)))).2
          rw [show x + (0, (-(k : ℤ)) * (n : ℕ)) - (0, (n : ℤ)) + (0, (n : ℤ)) =
            x + (0, (-(k : ℤ)) * (n : ℕ)) by abel] at hk
          exact hk.symm
        _ = h.1 x := ih

/-- Plane points with the same torus reduction have the same value in a
periodic height. -/
lemma torusHeight_apply_of_vertexMod_eq (n : ℕ) {h : TorusHeight n}
    {x y : Lattice} (hxy : vertexMod n x = vertexMod n y) :
    h.1.1 x = h.1.1 y := by
  have hxc : ((x.1 : ZMod n) = (y.1 : ZMod n)) := congrArg Prod.fst hxy
  have hyc : ((x.2 : ZMod n) = (y.2 : ZMod n)) := congrArg Prod.snd hxy
  have hx0 : (((x.1 - y.1 : ℤ)) : ZMod n) = 0 := by
    rw [Int.cast_sub, hxc, sub_self]
  have hy0 : (((x.2 - y.2 : ℤ)) : ZMod n) = 0 := by
    rw [Int.cast_sub, hyc, sub_self]
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.1 - y.1) n).mp hx0
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x.2 - y.2) n).mp hy0
  have harg : x = (y + (a * (n : ℤ), 0)) + (0, b * (n : ℤ)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> nlinarith
  calc
    h.1.1 x = h.1.1 ((y + (a * (n : ℤ), 0)) + (0, b * (n : ℤ))) :=
      congrArg (fun z : Lattice => h.1.1 z) harg
    _ = h.1.1 (y + (a * (n : ℤ), 0)) :=
      periodicHeight_vertical_int n h.2 _ b
    _ = h.1.1 y := periodicHeight_horizontal_int n h.2 _ a

/-- The full-plane ice environment determined by a periodic normalized
height. -/
def torusHeightEnvironment {n : ℕ} (h : TorusHeight n) : Environment :=
  arrowOfHeight h.1.1 h.1.2.2

lemma torusHeightEnvironment_arrow_of_vertexMod_eq {n : ℕ}
    (h : TorusHeight n) (i : Axis) {x y : Lattice}
    (hxy : vertexMod n x = vertexMod n y) :
    arrow i (torusHeightEnvironment h) x = arrow i (torusHeightEnvironment h) y := by
  fin_cases i
  · change h.1.1 x - h.1.1 (x - (0, 1)) = h.1.1 y - h.1.1 (y - (0, 1))
    rw [torusHeight_apply_of_vertexMod_eq n hxy]
    have hp : vertexMod n (x - (0, 1)) = vertexMod n (y - (0, 1)) := by
      rw [vertexMod_sub, vertexMod_sub, hxy]
    rw [torusHeight_apply_of_vertexMod_eq n hp]
  · change h.1.1 (x - (1, 0)) - h.1.1 x = h.1.1 (y - (1, 0)) - h.1.1 y
    rw [torusHeight_apply_of_vertexMod_eq n hxy]
    have hp : vertexMod n (x - (1, 0)) = vertexMod n (y - (1, 0)) := by
      rw [vertexMod_sub, vertexMod_sub, hxy]
    rw [torusHeight_apply_of_vertexMod_eq n hp]

/-- The canonical representative of a torus vertex in the plane. -/
def planeRepresentative {n : ℕ} (v : Vertex n) : Lattice :=
  ((v.1.val : ℤ), (v.2.val : ℤ))

@[simp] lemma vertexMod_planeRepresentative {n : ℕ} [NeZero n] (v : Vertex n) :
    vertexMod n (planeRepresentative v) = v := by
  apply Prod.ext
  · simpa only [vertexMod, planeRepresentative, Int.cast_natCast, ZMod.cast_id] using
      (ZMod.natCast_val (R := ZMod n) v.1)
  · simpa only [vertexMod, planeRepresentative, Int.cast_natCast, ZMod.cast_id] using
      (ZMod.natCast_val (R := ZMod n) v.2)

/-- Convert a value known to be `±1` to an arrow. -/
def arrowOfInteger (a : ℤ) : Arrow := if a = 1 then .forward else .backward

lemma arrowIntValue_arrowOfInteger {a : ℤ} (ha : a = 1 ∨ a = -1) :
    arrowIntValue (arrowOfInteger a) = a := by
  rcases ha with rfl | rfl <;> simp [arrowOfInteger, arrowIntValue]

/-- Restrict a periodic height's associated environment to the finite torus. -/
def torusHeightConfiguration (n : ℕ) [NeZero n] (h : TorusHeight n) : Configuration n where
  arrow v i := arrowOfInteger (arrow i (torusHeightEnvironment h) (planeRepresentative v))

@[simp] lemma torusHeightConfiguration_arrowIntValue (n : ℕ) [NeZero n]
    (h : TorusHeight n) (v : Vertex n) (i : Fin 2) :
    arrowIntValue ((torusHeightConfiguration n h).arrow v i) =
      arrow i (torusHeightEnvironment h) (planeRepresentative v) := by
  exact arrowIntValue_arrowOfInteger (arrow_pm i _ _)

lemma ice_torusHeightConfiguration (n : ℕ) [NeZero n] (h : TorusHeight n) :
    IceConfiguration (torusHeightConfiguration n h) := by
  intro v
  have hp (i : Fin 2) :
      arrow i (torusHeightEnvironment h) (planeRepresentative (v - step n i)) =
        arrow i (torusHeightEnvironment h) (planeRepresentative v - InfiniteVolume.step i) := by
    apply torusHeightEnvironment_arrow_of_vertexMod_eq
    rw [vertexMod_planeRepresentative, vertexMod_sub,
      vertexMod_planeRepresentative, vertexMod_step]
  simp only [IceAt, Fin.sum_univ_two, ← coe_arrowIntValue,
    torusHeightConfiguration_arrowIntValue, hp]
  have hi := (torusHeightEnvironment h).ice (planeRepresentative v)
  exact_mod_cast hi

/-- The finite six-vertex environment restricted from a periodic height. -/
def torusHeightIceEnvironment (n : ℕ) [NeZero n] (h : TorusHeight n) : IceEnvironment n :=
  ⟨torusHeightConfiguration n h, ice_torusHeightConfiguration n h⟩

@[simp] lemma torusHeightEnvironment_eq_periodicLift (n : ℕ) [NeZero n]
    (h : TorusHeight n) :
    periodicLift (torusHeightIceEnvironment n h) = torusHeightEnvironment h := by
  apply Environment.ext <;> funext x
  · change arrowIntValue ((torusHeightConfiguration n h).arrow (vertexMod n x) 0) = _
    rw [torusHeightConfiguration_arrowIntValue]
    exact torusHeightEnvironment_arrow_of_vertexMod_eq h 0
      (vertexMod_planeRepresentative _)
  · change arrowIntValue ((torusHeightConfiguration n h).arrow (vertexMod n x) 1) = _
    rw [torusHeightConfiguration_arrowIntValue]
    exact torusHeightEnvironment_arrow_of_vertexMod_eq h 1
      (vertexMod_planeRepresentative _)

@[simp] lemma normalizedHeight_torusHeightEnvironment {n : ℕ} (h : TorusHeight n) :
    normalizedHeight (torusHeightEnvironment h) = h.1.1 := by
  exact congrArg Subtype.val (environmentHeightEquiv.right_inv h.1)

lemma zeroWinding_torusHeightIceEnvironment (n : ℕ) [NeZero n]
    (h : TorusHeight n) : ZeroWinding (torusHeightIceEnvironment n h) := by
  rw [zeroWinding_iff_periodicHeight, torusHeightEnvironment_eq_periodicLift,
    normalizedHeight_torusHeightEnvironment]
  constructor
  · simpa [h.1.2.1] using (h.2 0).2
  · simpa [h.1.2.1] using (h.2 0).1

/-- Every periodic normalized height comes from a zero-winding torus
configuration. -/
def zeroWindingEnvironmentOfHeight (n : ℕ) [NeZero n] (h : TorusHeight n) :
    ZeroWindingEnvironment n :=
  ⟨torusHeightIceEnvironment n h, zeroWinding_torusHeightIceEnvironment n h⟩

lemma arrowIntValue_injective : Function.Injective arrowIntValue := by
  intro a b hab
  cases a <;> cases b <;> simp [arrowIntValue] at hab ⊢

lemma periodicLift_injective (n : ℕ) [NeZero n] :
    Function.Injective (periodicLift : IceEnvironment n → Environment) := by
  intro a b hab
  apply Subtype.ext
  apply Configuration.ext
  funext v i
  apply arrowIntValue_injective
  have hi := congrArg (fun Ω : Environment => arrow i Ω (planeRepresentative v)) hab
  simpa only [periodicLift_arrow, vertexMod_planeRepresentative] using hi

@[simp] lemma zeroWindingHeight_environmentOfHeight (n : ℕ) [NeZero n]
    (h : TorusHeight n) :
    zeroWindingHeight (zeroWindingEnvironmentOfHeight n h) = h := by
  apply Subtype.ext
  apply Subtype.ext
  change normalizedHeight (periodicLift (torusHeightIceEnvironment n h)) = h.1.1
  rw [torusHeightEnvironment_eq_periodicLift, normalizedHeight_torusHeightEnvironment]

@[simp] lemma environmentOfHeight_zeroWindingHeight {n : ℕ} [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    zeroWindingEnvironmentOfHeight n (zeroWindingHeight ω) = ω := by
  apply Subtype.ext
  apply periodicLift_injective n
  change periodicLift (torusHeightIceEnvironment n (zeroWindingHeight ω)) = periodicLift ω.1
  rw [torusHeightEnvironment_eq_periodicLift]
  exact environmentHeightEquiv.left_inv (periodicLift ω.1)

/-- Exact finite equivalence between the constructed zero-winding torus
configurations and their normalized periodic heights. -/
def zeroWindingHeightEquiv (n : ℕ) [NeZero n] :
    ZeroWindingEnvironment n ≃ TorusHeight n where
  toFun := zeroWindingHeight
  invFun := zeroWindingEnvironmentOfHeight n
  left_inv := environmentOfHeight_zeroWindingHeight
  right_inv := zeroWindingHeight_environmentOfHeight n

noncomputable instance torusHeightFintype (n : ℕ) [NeZero n] :
    Fintype (TorusHeight n) :=
  Fintype.ofEquiv (ZeroWindingEnvironment n) (zeroWindingHeightEquiv n)

/-- FKG for the uniform normalized finite sums on the full periodic-height
lattice.  The weight is exactly one on every configuration. -/
theorem torusHeight_uniform_fkg (n : ℕ) [NeZero n]
    (f g : TorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ h, f h) * (∑ h, g h) ≤
      (Fintype.card (TorusHeight n) : ℝ) * (∑ h, f h * g h) := by
  have h := fkg f g (fun _ : TorusHeight n => (1 : ℝ))
    (fun _ => zero_le_one) hf₀ hg₀ hf hg (fun _ _ => by simp)
  simpa only [Pi.mul_apply, mul_one, one_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] using h

/-- The same inequality on the actual zero-winding torus configurations. -/
theorem zeroWinding_uniform_fkg_sum (n : ℕ) [NeZero n]
    (f g : TorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∑ ω : ZeroWindingEnvironment n, f (zeroWindingHeight ω)) *
        (∑ ω : ZeroWindingEnvironment n, g (zeroWindingHeight ω)) ≤
      (Fintype.card (ZeroWindingEnvironment n) : ℝ) *
        (∑ ω : ZeroWindingEnvironment n,
          f (zeroWindingHeight ω) * g (zeroWindingHeight ω)) := by
  have h := torusHeight_uniform_fkg n f g hf₀ hg₀ hf hg
  have ef : (∑ ω : ZeroWindingEnvironment n, f (zeroWindingHeight ω)) =
      ∑ x : TorusHeight n, f x := by
    exact Equiv.sum_comp (zeroWindingHeightEquiv n) f
  have eg : (∑ ω : ZeroWindingEnvironment n, g (zeroWindingHeight ω)) =
      ∑ x : TorusHeight n, g x := by
    exact Equiv.sum_comp (zeroWindingHeightEquiv n) g
  have efg : (∑ ω : ZeroWindingEnvironment n,
      f (zeroWindingHeight ω) * g (zeroWindingHeight ω)) =
      ∑ x : TorusHeight n, f x * g x := by
    exact Equiv.sum_comp (zeroWindingHeightEquiv n) (fun x => f x * g x)
  rw [ef, eg, efg, Fintype.card_congr (zeroWindingHeightEquiv n)]
  exact h

/-- FKG for expectations under the actual uniform zero-winding torus
probability measure.  Nonempty is needed only to normalize the finite sum;
the raw inequality above holds without it. -/
theorem zeroWindingMeasure_fkg (n : ℕ) [NeZero n]
    [Nonempty (ZeroWindingEnvironment n)]
    (f g : TorusHeight n → ℝ) (hf₀ : 0 ≤ f) (hg₀ : 0 ≤ g)
    (hf : Monotone f) (hg : Monotone g) :
    (∫ ω, f (zeroWindingHeight ω) ∂zeroWindingMeasure n) *
        (∫ ω, g (zeroWindingHeight ω) ∂zeroWindingMeasure n) ≤
      ∫ ω, f (zeroWindingHeight ω) * g (zeroWindingHeight ω)
        ∂zeroWindingMeasure n := by
  have h := zeroWinding_uniform_fkg_sum n f g hf₀ hg₀ hf hg
  have hN : (0 : ℝ) < (Fintype.card (ZeroWindingEnvironment n) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  unfold zeroWindingMeasure
  rw [integral_uniformPmfMeasure, integral_uniformPmfMeasure,
    integral_uniformPmfMeasure]
  have h' := (div_le_div_iff_of_pos_right (mul_pos hN hN)).2 h
  calc
    ((∑ x, f (zeroWindingHeight x)) / Fintype.card (ZeroWindingEnvironment n)) *
        ((∑ x, g (zeroWindingHeight x)) / Fintype.card (ZeroWindingEnvironment n)) =
      ((∑ x, f (zeroWindingHeight x)) * ∑ x, g (zeroWindingHeight x)) /
        ((Fintype.card (ZeroWindingEnvironment n) : ℝ) *
          Fintype.card (ZeroWindingEnvironment n)) := by ring
    _ ≤ ((Fintype.card (ZeroWindingEnvironment n) : ℝ) *
        ∑ x, f (zeroWindingHeight x) * g (zeroWindingHeight x)) /
        ((Fintype.card (ZeroWindingEnvironment n) : ℝ) *
          Fintype.card (ZeroWindingEnvironment n)) := h'
    _ = (∑ x, f (zeroWindingHeight x) * g (zeroWindingHeight x)) /
        Fintype.card (ZeroWindingEnvironment n) := by
      field_simp [ne_of_gt hN] <;> ring

end
end SquareIce.TorusLimit
