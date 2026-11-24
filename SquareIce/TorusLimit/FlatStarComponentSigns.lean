import SquareIce.TorusLimit.FiniteExpectation
import SquareIce.TorusLimit.TorusHeightFKG
import SquareIce.Components.SignLaw
import SquareIce.TorusLimit.WiredRadiusCalibration
import SquareIce.TorusLimit.ConditionalCylinderMixing

/-!
# Actual component signs on locally flat stars

A flat star is an odd face of height `±1` whose four neighbours have height
zero. It certifies that the actual complementary component at its centre is a
singleton. On a periodic height, negating one odd residue class is an ice
height involution and reverses the physical odd spin. Two distinct flat-star
residue classes therefore carry the full four-state fair sign law in the
uniform zero-winding torus sector, after restriction to their common flat-star
cylinder. Fixed-cylinder weak convergence transports the unnormalized law to
full-plane zero-winding cluster points.

This is a conditional law on one explicit local geometry class. It does not
prove that the class has positive mass at a cluster point, global component
finiteness, signs for arbitrary nested components, or a radius tail.
-/

open scoped BigOperators ENNReal BoundedContinuousFunction
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.FlatStar

open InfiniteVolume EnvironmentCompact

noncomputable section

open Classical

set_option maxHeartbeats 300000

/-- The five-face flat certificate at `seed`. No independent Boolean sign is
introduced: the physical odd spin is determined by the central height. -/
def FlatStarAt (h : Lattice → ℤ) (seed : Lattice) : Prop :=
  (h seed = 1 ∨ h seed = -1) ∧
    h (seed + (1, 0)) = 0 ∧ h (seed - (1, 0)) = 0 ∧
    h (seed + (0, 1)) = 0 ∧ h (seed - (0, 1)) = 0

lemma FlatStarAt.add_x {h : Lattice → ℤ} {seed : Lattice}
    (hs : FlatStarAt h seed) : h (seed + (1, 0)) = 0 := hs.2.1

lemma FlatStarAt.sub_x {h : Lattice → ℤ} {seed : Lattice}
    (hs : FlatStarAt h seed) : h (seed - (1, 0)) = 0 := hs.2.2.1

lemma FlatStarAt.add_y {h : Lattice → ℤ} {seed : Lattice}
    (hs : FlatStarAt h seed) : h (seed + (0, 1)) = 0 := hs.2.2.2.1

lemma FlatStarAt.sub_y {h : Lattice → ℤ} {seed : Lattice}
    (hs : FlatStarAt h seed) : h (seed - (0, 1)) = 0 := hs.2.2.2.2

lemma FlatStarAt.zero_left_of_adjacent {h : Lattice → ℤ} {seed u : Lattice}
    (hs : FlatStarAt h seed) (hu : Adjacent u seed) : h u = 0 := by
  rcases hu with h | h | h | h
  · have hu : u = seed - (1, 0) := by rw [h]; abel
    rw [hu, hs.sub_x]
  · rw [h, hs.add_x]
  · have hu : u = seed - (0, 1) := by rw [h]; abel
    rw [hu, hs.sub_y]
  · rw [h, hs.add_y]

lemma FlatStarAt.zero_right_of_adjacent {h : Lattice → ℤ} {seed v : Lattice}
    (hs : FlatStarAt h seed) (hv : Adjacent seed v) : h v = 0 :=
  hs.zero_left_of_adjacent (adjacent_symm hv)

lemma evenSpin_of_eq_zero {h : Lattice → ℤ} {u : Lattice} (hu : h u = 0) :
    evenSpin h u = 1 := by
  simp [evenSpin, hu]

lemma evenSpin_eq_one_left_of_flatStar {h : Lattice → ℤ} {seed u : Lattice}
    (hs : FlatStarAt h seed) (hu : Adjacent u seed) : evenSpin h u = 1 :=
  evenSpin_of_eq_zero (hs.zero_left_of_adjacent hu)

/-- No open complementary-component step leaves a flat-star centre. -/
lemma not_oddOpenStep_left_of_flatStar {h : Lattice → ℤ} {seed w : Lattice}
    (hs : FlatStarAt h seed) : ¬ OddOpenStep h seed w := by
  rintro ⟨hd, hv, u, z, hu, hz, huv, huw, hzv, hzw, hne⟩
  rw [evenSpin_eq_one_left_of_flatStar hs huv,
    evenSpin_eq_one_left_of_flatStar hs hzv] at hne
  exact hne rfl

lemma not_oddOpenStep_right_of_flatStar {h : Lattice → ℤ} {seed v : Lattice}
    (hs : FlatStarAt h seed) : ¬ OddOpenStep h v seed := by
  intro hstep
  exact not_oddOpenStep_left_of_flatStar hs (oddOpenStep_symm hstep)

/-- The literal DKKLM complementary component at a flat star is exactly the
singleton, not a positive-support component or an auxiliary index. -/
theorem complementComponent_eq_singleton_of_flatStar
    {h : Lattice → ℤ} {seed : Lattice} (hs : FlatStarAt h seed) :
    complementComponent h seed = {seed} := by
  ext v
  constructor
  · intro hv
    have aux : ∀ {x y : Lattice}, Relation.EqvGen (OddOpenStep h) x y →
        (x = seed ↔ y = seed) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
          constructor
          · intro hx
            subst x
            exact False.elim (not_oddOpenStep_left_of_flatStar hs hxy)
          · intro hy
            subst y
            exact False.elim (not_oddOpenStep_right_of_flatStar hs hxy)
      | refl x => exact Iff.rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ihxy ihyz => exact ihxy.trans ihyz
    have hvs : v = seed := (aux hv).mp rfl
    exact Set.mem_singleton_iff.mpr hvs
  · intro hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    exact seed_mem_complementComponent h seed

lemma flatStar_finiteComponent {h : Lattice → ℤ} {seed : Lattice}
    (hs : FlatStarAt h seed) : (complementComponent h seed).Finite := by
  rw [complementComponent_eq_singleton_of_flatStar hs]
  exact Set.finite_singleton seed

/-- The certificate is invariant under any periodic representative. -/
lemma flatStarAt_of_vertexMod_eq (n : ℕ) {h : TorusHeight n}
    {seed x : Lattice} (hx : vertexMod n x = vertexMod n seed)
    (hs : FlatStarAt h.1.1 seed) : FlatStarAt h.1.1 x := by
  have value {a b : Lattice} (hab : vertexMod n a = vertexMod n b) :
      h.1.1 a = h.1.1 b := torusHeight_apply_of_vertexMod_eq n hab
  have hadd (z : Lattice) : h.1.1 (x + z) = h.1.1 (seed + z) := by
    apply value
    simp only [vertexMod_add, hx]
  have hsub (z : Lattice) : h.1.1 (x - z) = h.1.1 (seed - z) := by
    apply value
    simp only [vertexMod_sub, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hs.1 with hs1 | hs1
    · left; rw [value hx, hs1]
    · right; rw [value hx, hs1]
  · rw [hadd, hs.add_x]
  · rw [hsub, hs.sub_x]
  · rw [hadd, hs.add_y]
  · rw [hsub, hs.sub_y]

lemma flatStar_residue_ne_of_eq_zero (n : ℕ) {h : TorusHeight n}
    {seed u : Lattice} (hs : FlatStarAt h.1.1 seed) (hu : h.1.1 u = 0) :
    vertexMod n u ≠ vertexMod n seed := by
  intro heq
  have hval := torusHeight_apply_of_vertexMod_eq n (h := h) heq
  rcases hs.1 with hs1 | hs1 <;> rw [← hval, hu] at hs1 <;> norm_num at hs1

lemma flatStar_residue_ne_of_adjacent (n : ℕ) {h : TorusHeight n}
    {seed u : Lattice} (hs : FlatStarAt h.1.1 seed) (hu : Adjacent u seed) :
    vertexMod n u ≠ vertexMod n seed :=
  flatStar_residue_ne_of_eq_zero n hs (hs.zero_left_of_adjacent hu)

/-- Negation of one odd residue class of a raw periodic height. -/
noncomputable def negateResidue (n : ℕ) (seed : Lattice)
    (h : TorusHeight n) (x : Lattice) : ℤ :=
  if vertexMod n x = vertexMod n seed then -h.1.1 x else h.1.1 x

lemma vertexMod_add_horizontal_period (n : ℕ) (x : Lattice) :
    vertexMod n (x + ((n : ℤ), 0)) = vertexMod n x := by
  simp [vertexMod]

lemma vertexMod_add_vertical_period (n : ℕ) (x : Lattice) :
    vertexMod n (x + (0, (n : ℤ))) = vertexMod n x := by
  simp [vertexMod]

/-- Residue-class negation preserves the flat certificate at that class. -/
lemma flatStarAt_negateResidue (n : ℕ) {h : TorusHeight n} {seed : Lattice}
    (hs : FlatStarAt h.1.1 seed) :
    FlatStarAt (negateResidue n seed h) seed := by
  have outside_zero {u : Lattice} (hu : h.1.1 u = 0) :
      negateResidue n seed h u = 0 := by
    have hne := flatStar_residue_ne_of_eq_zero n hs hu
    simp [negateResidue, hne, hu]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show negateResidue n seed h seed = -h.1.1 seed by
      simp [negateResidue]]
    rcases hs.1 with hs1 | hs1 <;> simp [hs1]
  · exact outside_zero hs.add_x
  · exact outside_zero hs.sub_x
  · exact outside_zero hs.add_y
  · exact outside_zero hs.sub_y

/-- Negation at one residue class leaves a flat star at a different residue
class unchanged. -/
lemma flatStarAt_negateResidue_of_ne (n : ℕ) {h : TorusHeight n}
    {seed other : Lattice} (hs : FlatStarAt h.1.1 seed)
    (hne : vertexMod n other ≠ vertexMod n seed)
    (ho : FlatStarAt h.1.1 other) :
    FlatStarAt (negateResidue n seed h) other := by
  have outside_zero {u : Lattice} (hu : h.1.1 u = 0) :
      negateResidue n seed h u = 0 := by
    have hn := flatStar_residue_ne_of_eq_zero n hs hu
    simp [negateResidue, hn, hu]
  have hother : negateResidue n seed h other = h.1.1 other := by
    simp [negateResidue, hne]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hother]; exact ho.1
  · exact outside_zero ho.add_x
  · exact outside_zero ho.sub_x
  · exact outside_zero ho.add_y
  · exact outside_zero ho.sub_y

/-- A flat star makes residue-class negation a normalized periodic height. -/
noncomputable def negateAtOfFlatStar (n : ℕ) {h : TorusHeight n} {seed : Lattice}
    (hs : FlatStarAt h.1.1 seed) : TorusHeight n where
  val :=
    { val := negateResidue n seed h
      property := by
        constructor
        · have hne := flatStar_residue_ne_of_eq_zero n hs h.1.2.1
          simp [negateResidue, hne, h.1.2.1]
        · intro x y hxy
          by_cases hx : vertexMod n x = vertexMod n seed
          · by_cases hy : vertexMod n y = vertexMod n seed
            · have hstep := h.1.2.2 x y hxy
              simp only [negateResidue, if_pos hx, if_pos hy]
              rw [show -h.1.1 x - -h.1.1 y = -(h.1.1 x - h.1.1 y) by ring,
                abs_neg, hstep]
            · have hsx := flatStarAt_of_vertexMod_eq n hx hs
              have hy0 := hsx.zero_right_of_adjacent hxy
              simp only [negateResidue, if_pos hx, if_neg hy]
              rw [hy0, sub_zero]
              rcases hsx.1 with hsx1 | hsx1 <;> simp [hsx1]
          · by_cases hy : vertexMod n y = vertexMod n seed
            · have hsy := flatStarAt_of_vertexMod_eq n hy hs
              have hx0 := hsy.zero_left_of_adjacent hxy
              simp only [negateResidue, if_neg hx, if_pos hy]
              rw [hx0, zero_sub, abs_neg]
              rcases hsy.1 with hsy1 | hsy1 <;> simp [hsy1]
            · simpa only [negateResidue, if_neg hx, if_neg hy] using
                h.1.2.2 x y hxy }
  property := by
    intro x
    constructor
    · have hc := vertexMod_add_horizontal_period n x
      simp [negateResidue, hc, (h.2 x).1]
    · have hc := vertexMod_add_vertical_period n x
      simp [negateResidue, hc, (h.2 x).2]

@[simp] lemma negateAtOfFlatStar_apply (n : ℕ) {h : TorusHeight n}
    {seed : Lattice} (hs : FlatStarAt h.1.1 seed) (x : Lattice) :
    (negateAtOfFlatStar n hs).1.1 x = negateResidue n seed h x := rfl

lemma negateAtOfFlatStar_involutive (n : ℕ) {h : TorusHeight n} {seed : Lattice}
    (hs : FlatStarAt h.1.1 seed) :
    negateAtOfFlatStar n (h := negateAtOfFlatStar n hs)
      (flatStarAt_negateResidue n hs) = h := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : vertexMod n x = vertexMod n seed <;>
    simp [negateAtOfFlatStar, negateResidue, hx]

/-- Reversing a flat component reverses its actual odd spin. -/
theorem oddSpin_negateAtOfFlatStar (n : ℕ) {h : TorusHeight n} {seed : Lattice}
    (hs : FlatStarAt h.1.1 seed) :
    oddSpin (negateAtOfFlatStar n hs).1.1 seed = -oddSpin h.1.1 seed := by
  rcases hs.1 with hs1 | hs1 <;>
    simp [negateAtOfFlatStar, negateResidue, oddSpin, signPow, hs1]

lemma oddSpin_negateAtOfFlatStar_of_ne (n : ℕ) {h : TorusHeight n}
    {seed other : Lattice} (hs : FlatStarAt h.1.1 seed)
    (hne : vertexMod n other ≠ vertexMod n seed) :
    oddSpin (negateAtOfFlatStar n hs).1.1 other = oddSpin h.1.1 other := by
  have hv := (negateAtOfFlatStar_apply n hs other).trans (if_neg hne)
  exact congrArg (fun k : ℤ => signPow ((k - 1) / 2)) hv

lemma flatStarAt_negateAtOfFlatStar (n : ℕ) {h : TorusHeight n}
    {seed : Lattice} (hs : FlatStarAt h.1.1 seed) :
    FlatStarAt (negateAtOfFlatStar n hs).1.1 seed :=
  flatStarAt_negateResidue n hs

lemma flatStarAt_negateAtOfFlatStar_of_ne (n : ℕ) {h : TorusHeight n}
    {seed other : Lattice} (hs : FlatStarAt h.1.1 seed)
    (hne : vertexMod n other ≠ vertexMod n seed)
    (ho : FlatStarAt h.1.1 other) :
    FlatStarAt (negateAtOfFlatStar n hs).1.1 other :=
  flatStarAt_negateResidue_of_ne n hs hne ho

/-- The two marked flat-star configurations on a zero-winding torus, with two
distinct torus residue classes so the local reversals are independent. -/
abbrev TwoFlatStarEnvironment (n : ℕ) [NeZero n] (x y : Lattice) :=
  {ω : ZeroWindingEnvironment n //
    FlatStarAt (zeroWindingHeight ω).1.1 x ∧
      FlatStarAt (zeroWindingHeight ω).1.1 y ∧ vertexMod n x ≠ vertexMod n y}

/-- Negate the first physical component sign on the actual zero-winding
sector, using the height/environment equivalence rather than a new law. -/
noncomputable def flipFirst (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) : TwoFlatStarEnvironment n x y := by
  let h := negateAtOfFlatStar n ω.2.1
  have hh : FlatStarAt h.1.1 y :=
    flatStarAt_negateResidue_of_ne n ω.2.1 (Ne.symm ω.2.2.2) ω.2.2.1
  exact ⟨zeroWindingEnvironmentOfHeight n h,
    by simpa only [zeroWindingHeight_environmentOfHeight] using
      flatStarAt_negateAtOfFlatStar n ω.2.1,
    by simpa only [zeroWindingHeight_environmentOfHeight] using hh,
    ω.2.2.2⟩

/-- Negate the second physical component sign on the same actual sector. -/
noncomputable def flipSecond (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) : TwoFlatStarEnvironment n x y := by
  let h := negateAtOfFlatStar n ω.2.2.1
  have hh : FlatStarAt h.1.1 x :=
    flatStarAt_negateResidue_of_ne n ω.2.2.1 ω.2.2.2 ω.2.1
  exact ⟨zeroWindingEnvironmentOfHeight n h,
    by simpa only [zeroWindingHeight_environmentOfHeight] using hh,
    by simpa only [zeroWindingHeight_environmentOfHeight] using
      flatStarAt_negateAtOfFlatStar n ω.2.2.1,
    ω.2.2.2⟩

lemma zeroWindingHeight_flipFirst (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    zeroWindingHeight (flipFirst n ω).1 = negateAtOfFlatStar n ω.2.1 :=
  zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.1)

lemma zeroWindingHeight_flipSecond (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    zeroWindingHeight (flipSecond n ω).1 = negateAtOfFlatStar n ω.2.2.1 :=
  zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.2.1)

lemma flipFirst_involutive (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) : flipFirst n (flipFirst n ω) = ω := by
  apply Subtype.ext
  apply (zeroWindingHeightEquiv n).injective
  change zeroWindingHeight (flipFirst n (flipFirst n ω)).1 = zeroWindingHeight ω.1
  simp only [zeroWindingHeight_flipFirst]
  exact negateAtOfFlatStar_involutive n (h := zeroWindingHeight ω.1)
    (seed := x) ω.2.1

lemma flipSecond_involutive (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) : flipSecond n (flipSecond n ω) = ω := by
  apply Subtype.ext
  apply (zeroWindingHeightEquiv n).injective
  change zeroWindingHeight (flipSecond n (flipSecond n ω)).1 = zeroWindingHeight ω.1
  simp only [zeroWindingHeight_flipSecond]
  exact negateAtOfFlatStar_involutive n (h := zeroWindingHeight ω.1)
    (seed := y) ω.2.2.1

/-- The actual physical odd-spin vector; no auxiliary Rademacher variables. -/
noncomputable def physicalSign (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) : Bool → Bool :=
  fun i => HeightEnsemble.spinBool (oddSpin (zeroWindingHeight ω.1).1.1
    (if i then x else y))

lemma spinBool_oddSpin_neg {h : Lattice → ℤ} {seed : Lattice} :
    HeightEnsemble.spinBool (-oddSpin h seed) =
      !HeightEnsemble.spinBool (oddSpin h seed) :=
  HeightEnsemble.spinBool_neg (oddSpin_eq_or h seed)

lemma physicalSign_flipFirst_true (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    physicalSign n (flipFirst n ω) true = !(physicalSign n ω true) := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipFirst n ω).1).1.1 x) = _
  rw [show zeroWindingHeight (flipFirst n ω).1 = negateAtOfFlatStar n ω.2.1 from
    zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.1)]
  rw [oddSpin_negateAtOfFlatStar]
  exact spinBool_oddSpin_neg

lemma physicalSign_flipFirst_false (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    physicalSign n (flipFirst n ω) false = physicalSign n ω false := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipFirst n ω).1).1.1 y) = _
  rw [show zeroWindingHeight (flipFirst n ω).1 = negateAtOfFlatStar n ω.2.1 from
    zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.1)]
  rw [oddSpin_negateAtOfFlatStar_of_ne n ω.2.1 (Ne.symm ω.2.2.2)]
  rfl

lemma physicalSign_flipSecond_true (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    physicalSign n (flipSecond n ω) true = physicalSign n ω true := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipSecond n ω).1).1.1 x) = _
  rw [show zeroWindingHeight (flipSecond n ω).1 = negateAtOfFlatStar n ω.2.2.1 from
    zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.2.1)]
  rw [oddSpin_negateAtOfFlatStar_of_ne n ω.2.2.1 ω.2.2.2]
  rfl

lemma physicalSign_flipSecond_false (n : ℕ) [NeZero n] {x y : Lattice}
    (ω : TwoFlatStarEnvironment n x y) :
    physicalSign n (flipSecond n ω) false = !(physicalSign n ω false) := by
  change HeightEnsemble.spinBool (oddSpin
    (zeroWindingHeight (flipSecond n ω).1).1.1 y) = _
  rw [show zeroWindingHeight (flipSecond n ω).1 = negateAtOfFlatStar n ω.2.2.1 from
    zeroWindingHeight_environmentOfHeight n (negateAtOfFlatStar n ω.2.2.1)]
  rw [oddSpin_negateAtOfFlatStar]
  exact spinBool_oddSpin_neg

/-- Both periodized component reversals form a finite Boolean action on the
actual flat-star configurations. -/
noncomputable def twoFlatStarSignData (n : ℕ) [NeZero n] (x y : Lattice) :
    FiniteSignAction.Data Bool (TwoFlatStarEnvironment n x y) where
  sign := physicalSign n
  flip i := if i then
    ⟨flipFirst n, flipFirst n, flipFirst_involutive n, flipFirst_involutive n⟩
  else
    ⟨flipSecond n, flipSecond n, flipSecond_involutive n, flipSecond_involutive n⟩
  flip_sign i j ω := by
    cases i <;> cases j
    · exact physicalSign_flipSecond_false n ω
    · exact physicalSign_flipSecond_true n ω
    · exact physicalSign_flipFirst_false n ω
    · exact physicalSign_flipFirst_true n ω

/-- The physical two-spin observable on any full or periodic height. -/
def PhysicalSignsAt (h : Lattice → ℤ) (x y : Lattice) : Bool → Bool :=
  fun i => HeightEnsemble.spinBool (oddSpin h (if i then x else y))

/-- The complete finite-torus flat-star certificate. -/
def FlatPairCertificateAt (n : ℕ) (h : Lattice → ℤ) (x y : Lattice) : Prop :=
  FlatStarAt h x ∧ FlatStarAt h y ∧ vertexMod n x ≠ vertexMod n y

/-- A flat-star certificate together with one prescribed pair of physical odd
spins. -/
def FlatSignedCertificateAt (n : ℕ) (h : Lattice → ℤ)
    (x y : Lattice) (s : Bool → Bool) : Prop :=
  FlatPairCertificateAt n h x y ∧ PhysicalSignsAt h x y = s

/-- All four physical odd-spin fibres of the actual marked sector have equal
finite cardinality. -/
theorem card_twoFlatStar_eq_four_mul_signFiber (n : ℕ) [NeZero n]
    (x y : Lattice) (s : Bool → Bool) :
    Fintype.card (TwoFlatStarEnvironment n x y) =
      4 * Fintype.card {ω : TwoFlatStarEnvironment n x y //
        (twoFlatStarSignData n x y).sign ω = s} := by
  classical
  simpa using FiniteSignAction.card_eq_two_pow_mul_sign_fiber
    (twoFlatStarSignData n x y) s

/-- The same four-to-one decomposition written in the original zero-winding
state space. In particular it also holds when the flat-star sector is empty. -/
theorem card_zeroWinding_flatPair_eq_four_mul_flatSigned
    (n : ℕ) [NeZero n] (x y : Lattice) (s : Bool → Bool) :
    Fintype.card (TwoFlatStarEnvironment n x y) =
      4 * Fintype.card {ω : ZeroWindingEnvironment n //
        FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s} := by
  classical
  let P : ZeroWindingEnvironment n → Prop := fun ω =>
    FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y
  let Q : ZeroWindingEnvironment n → Prop := fun ω =>
    PhysicalSignsAt (zeroWindingHeight ω).1.1 x y = s
  let e : {ω : TwoFlatStarEnvironment n x y //
      (twoFlatStarSignData n x y).sign ω = s} ≃
      {ω : ZeroWindingEnvironment n //
        FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s} :=
    Equiv.subtypeSubtypeEquivSubtypeInter P Q
  rw [card_twoFlatStar_eq_four_mul_signFiber]
  exact congrArg (fun k : ℕ => 4 * k) (Fintype.card_congr e)

lemma sum_ite_one_eq_card_subtype {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (1 : ℝ) else 0) =
      (Fintype.card {a : α // P a} : ℝ) := by
  rw [Fintype.card_subtype]
  simp

/-- Unnormalized four-state fair law in the literal uniform zero-winding
counting sector. -/
theorem sum_zeroWinding_flatSigned_eq_quarter_flatPair
    (n : ℕ) [NeZero n] (x y : Lattice) (s : Bool → Bool) :
    (∑ ω : ZeroWindingEnvironment n,
      if FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s then
        (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * ∑ _ω : TwoFlatStarEnvironment n x y, (1 : ℝ) := by
  classical
  rw [sum_ite_one_eq_card_subtype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hc := card_zeroWinding_flatPair_eq_four_mul_flatSigned n x y s
  have hc' : (Fintype.card (TwoFlatStarEnvironment n x y) : ℝ) =
      4 * (Fintype.card {ω : ZeroWindingEnvironment n //
        FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s} : ℝ) := by
    exact_mod_cast hc
  linarith

/-- The flat odd realization is a flat star at every odd face. -/
lemma flatStarAt_flatOddHeight {seed : Lattice} (hseed : OddFace seed) :
    FlatStarAt flatOddHeight seed := by
  have hn (u : Lattice) (hu : Adjacent u seed) : flatOddHeight u = 0 := by
    have he := evenFace_of_odd_adjacent hu hseed
    rw [flatOddHeight_apply, if_pos he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · left
    rw [flatOddHeight_apply, if_neg (not_evenFace_of_oddFace hseed)]
  · exact hn _ (Or.inr (Or.inl rfl))
  · exact hn _ (Or.inl (by abel))
  · exact hn _ (Or.inr (Or.inr (Or.inr rfl)))
  · exact hn _ (Or.inr (Or.inr (Or.inl (by abel))))

/-- Concrete nonemptiness of the actual two-component flat-star sector on an
even torus. This supplies no lower bound for its limiting probability. -/
theorem nonempty_twoFlatStarEnvironment_flatOdd (m : ℕ) [NeZero (2 * m)]
    {x y : Lattice} (hx : OddFace x) (hy : OddFace y)
    (hne : vertexMod (2 * m) x ≠ vertexMod (2 * m) y) :
    Nonempty (TwoFlatStarEnvironment (2 * m) x y) := by
  let ω₀ := zeroWindingEnvironmentOfHeight (2 * m) (flatOddTorusHeight m)
  have hx' : FlatStarAt (zeroWindingHeight ω₀).1.1 x := by
    rw [zeroWindingHeight_environmentOfHeight]
    exact flatStarAt_flatOddHeight hx
  have hy' : FlatStarAt (zeroWindingHeight ω₀).1.1 y := by
    rw [zeroWindingHeight_environmentOfHeight]
    exact flatStarAt_flatOddHeight hy
  exact ⟨⟨ω₀, hx', hy', hne⟩⟩

lemma sum_ite_one_eq_sum_subtype_one {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (1 : ℝ) else 0) =
      ∑ _a : {a : α // P a}, (1 : ℝ) := by
  rw [← Finset.sum_filter]
  apply Finset.sum_subtype
  simp

/-- The finite four-state identity with both sums written directly in the
original ambient state space. -/
theorem sum_zeroWinding_flatSigned_eq_quarter_flatPair_ambient
    (n : ℕ) [NeZero n] (x y : Lattice) (s : Bool → Bool) :
    (∑ ω : ZeroWindingEnvironment n,
      if FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s then
        (1 : ℝ) else 0) =
      (1 / 4 : ℝ) * ∑ ω : ZeroWindingEnvironment n,
        if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y then
          (1 : ℝ) else 0 := by
  classical
  rw [sum_zeroWinding_flatSigned_eq_quarter_flatPair]
  let P : ZeroWindingEnvironment n → Prop := fun ω =>
    FlatStarAt (zeroWindingHeight ω).1.1 x ∧
      FlatStarAt (zeroWindingHeight ω).1.1 y ∧ vertexMod n x ≠ vertexMod n y
  have hnorm := sum_ite_one_eq_sum_subtype_one P
  have hnorm' : (∑ _ω : TwoFlatStarEnvironment n x y, (1 : ℝ)) =
      ∑ ω : ZeroWindingEnvironment n,
        if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y then
          (1 : ℝ) else 0 := by
    symm
    calc
      (∑ ω : ZeroWindingEnvironment n,
        if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y then
          (1 : ℝ) else 0) =
          ∑ ω : ZeroWindingEnvironment n, if P ω then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro ω hω
            by_cases hP : P ω
            · rw [if_pos hP, if_pos (show FlatPairCertificateAt n
                (zeroWindingHeight ω).1.1 x y from hP)]
            · rw [if_neg hP, if_neg (show ¬ FlatPairCertificateAt n
                (zeroWindingHeight ω).1.1 x y from hP)]
      _ = _ := hnorm
  rw [hnorm']

/-- Coordinates used by one flat-star certificate. -/
def StarCoordinates (seed : Lattice) : Finset Lattice :=
  {seed, seed + (1, 0), seed - (1, 0), seed + (0, 1), seed - (0, 1)}

/-- Coordinates used by two certificates and their physical signs. -/
def PairCoordinates (x y : Lattice) : Finset Lattice :=
  StarCoordinates x ∪ StarCoordinates y

lemma flatStarAt_congr_of_eqOn_stars {ω η : Environment} (seed : Lattice)
    (h : ∀ z ∈ StarCoordinates seed, normalizedHeight η z = normalizedHeight ω z) :
    (FlatStarAt (normalizedHeight η) seed ↔ FlatStarAt (normalizedHeight ω) seed) := by
  have h0 := h seed (by simp [StarCoordinates])
  have h1 := h (seed + (1, 0)) (by simp [StarCoordinates])
  have h2 := h (seed - (1, 0)) (by simp [StarCoordinates])
  have h3 := h (seed + (0, 1)) (by simp [StarCoordinates])
  have h4 := h (seed - (0, 1)) (by simp [StarCoordinates])
  unfold FlatStarAt
  simp only [h0, h1, h2, h3, h4]

lemma physicalSignsAt_congr_of_eqOn_pair {ω η : Environment} (x y : Lattice)
    (h : ∀ z ∈ PairCoordinates x y, normalizedHeight η z = normalizedHeight ω z) :
    PhysicalSignsAt (normalizedHeight η) x y =
      PhysicalSignsAt (normalizedHeight ω) x y := by
  have hx := h x (by simp [PairCoordinates, StarCoordinates])
  have hy := h y (by simp [PairCoordinates, StarCoordinates])
  unfold PhysicalSignsAt oddSpin
  funext i
  cases i
  · exact congrArg (fun k : ℤ => HeightEnsemble.spinBool (signPow ((k - 1) / 2))) hy
  · exact congrArg (fun k : ℤ => HeightEnsemble.spinBool (signPow ((k - 1) / 2))) hx

/-- A predicate determined by finitely many integer height coordinates is
clopen in the genuine arrow-cylinder topology. -/
lemma isClopen_of_fixedOn_heights (I : Finset Lattice) (P : Environment → Prop)
    (hP : ∀ ω η, (∀ z ∈ I, normalizedHeight η z = normalizedHeight ω z) →
      (P η ↔ P ω)) : IsClopen {ω | P ω} := by
  have hp : ComponentBandBridge.HeightLocallyPersistent P := by
    intro ω hω
    exact ⟨I, fun η hη => (hP ω η hη).mpr hω⟩
  have hn : ComponentBandBridge.HeightLocallyPersistent (fun ω => ¬ P ω) := by
    intro ω hω
    exact ⟨I, fun η hη => fun hηP => hω ((hP ω η hη).mp hηP)⟩
  refine ⟨?_, ComponentBandBridge.isOpen_of_heightLocallyPersistent hp⟩
  rw [← isOpen_compl_iff]
  change IsOpen {ω | ¬ P ω}
  exact ComponentBandBridge.isOpen_of_heightLocallyPersistent hn

/-- The two flat stars, without any winding or residue condition. -/
def FlatPairAtHeight (h : Lattice → ℤ) (x y : Lattice) : Prop :=
  FlatStarAt h x ∧ FlatStarAt h y

/-- The two flat stars and a complete prescribed pair of actual odd spins. -/
def FlatSignedAtHeight (h : Lattice → ℤ) (x y : Lattice) (s : Bool → Bool) : Prop :=
  FlatPairAtHeight h x y ∧ PhysicalSignsAt h x y = s

/-- The corresponding full-plane events. -/
def FlatPairEvent (x y : Lattice) : Set Environment :=
  {ω | FlatPairAtHeight (normalizedHeight ω) x y}

def FlatSignedEvent (x y : Lattice) (s : Bool → Bool) : Set Environment :=
  {ω | FlatSignedAtHeight (normalizedHeight ω) x y s}

/-- Finite-torus variants: the marked centres must also have distinct residue
classes. This is a changing condition and is removed only eventually. -/
def FiniteFlatPairEvent (n : ℕ) (x y : Lattice) : Set Environment :=
  {ω | FlatPairAtHeight (normalizedHeight ω) x y ∧ vertexMod n x ≠ vertexMod n y}

def FiniteFlatSignedEvent (n : ℕ) (x y : Lattice) (s : Bool → Bool) : Set Environment :=
  {ω | FlatSignedAtHeight (normalizedHeight ω) x y s ∧ vertexMod n x ≠ vertexMod n y}

lemma isClopen_flatPairEvent (x y : Lattice) : IsClopen (FlatPairEvent x y) := by
  apply isClopen_of_fixedOn_heights (PairCoordinates x y)
  intro ω η h
  constructor
  · intro hω
    exact ⟨(flatStarAt_congr_of_eqOn_stars x
      (fun z hz => h z (Finset.mem_union_left _ hz))).mp hω.1,
      (flatStarAt_congr_of_eqOn_stars y
        (fun z hz => h z (Finset.mem_union_right _ hz))).mp hω.2⟩
  · intro hη
    exact ⟨(flatStarAt_congr_of_eqOn_stars x
      (fun z hz => h z (Finset.mem_union_left _ hz))).mpr hη.1,
      (flatStarAt_congr_of_eqOn_stars y
        (fun z hz => h z (Finset.mem_union_right _ hz))).mpr hη.2⟩

lemma isClopen_flatSignedEvent (x y : Lattice) (s : Bool → Bool) :
    IsClopen (FlatSignedEvent x y s) := by
  apply isClopen_of_fixedOn_heights (PairCoordinates x y)
  intro ω η h
  have hx := flatStarAt_congr_of_eqOn_stars x
    (fun z hz => h z (Finset.mem_union_left _ hz))
  have hy := flatStarAt_congr_of_eqOn_stars y
    (fun z hz => h z (Finset.mem_union_right _ hz))
  have hs := physicalSignsAt_congr_of_eqOn_pair x y h
  unfold FlatSignedAtHeight FlatPairAtHeight
  simp only [hx, hy, hs]

lemma isClopen_finiteFlatPairEvent (n : ℕ) (x y : Lattice) :
    IsClopen (FiniteFlatPairEvent n x y) := by
  classical
  by_cases hne : vertexMod n x ≠ vertexMod n y
  · rw [show FiniteFlatPairEvent n x y = FlatPairEvent x y by
      ext ω; simp [FiniteFlatPairEvent, FlatPairEvent, hne]]
    exact isClopen_flatPairEvent x y
  · rw [show FiniteFlatPairEvent n x y = ∅ by
      ext ω; simp [FiniteFlatPairEvent, hne]]
    exact isClopen_empty

lemma isClopen_finiteFlatSignedEvent (n : ℕ) (x y : Lattice) (s : Bool → Bool) :
    IsClopen (FiniteFlatSignedEvent n x y s) := by
  classical
  by_cases hne : vertexMod n x ≠ vertexMod n y
  · rw [show FiniteFlatSignedEvent n x y s = FlatSignedEvent x y s by
      ext ω; simp [FiniteFlatSignedEvent, FlatSignedEvent, hne]]
    exact isClopen_flatSignedEvent x y s
  · rw [show FiniteFlatSignedEvent n x y s = ∅ by
      ext ω; simp [FiniteFlatSignedEvent, hne]]
    exact isClopen_empty

/-- Exact finite/full-plane dictionary on the original periodic lift. -/
lemma normalizedHeight_periodicLift_eq_zeroWindingHeight (n : ℕ) [NeZero n]
    (ω : ZeroWindingEnvironment n) :
    normalizedHeight (periodicLift ω.1) = (zeroWindingHeight ω).1.1 := by
  funext z
  exact (zeroWindingHeight_apply ω z).symm

lemma periodicLift_mem_finiteFlatPairEvent_iff (n : ℕ) [NeZero n]
    (x y : Lattice) (ω : ZeroWindingEnvironment n) :
    periodicLift ω.1 ∈ FiniteFlatPairEvent n x y ↔
      FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y := by
  have hh := normalizedHeight_periodicLift_eq_zeroWindingHeight n ω
  simp only [FiniteFlatPairEvent, Set.mem_ofPred_eq, FlatPairAtHeight,
    FlatPairCertificateAt, hh]
  tauto

lemma periodicLift_mem_finiteFlatSignedEvent_iff (n : ℕ) [NeZero n]
    (x y : Lattice) (s : Bool → Bool) (ω : ZeroWindingEnvironment n) :
    periodicLift ω.1 ∈ FiniteFlatSignedEvent n x y s ↔
      FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s := by
  have hh := normalizedHeight_periodicLift_eq_zeroWindingHeight n ω
  simp only [FiniteFlatSignedEvent, Set.mem_ofPred_eq, FlatSignedAtHeight,
    FlatSignedCertificateAt, FlatPairAtHeight, FlatPairCertificateAt, hh]
  tauto

/-- Bounded continuous indicators of the finite and full events. -/
noncomputable def finiteFlatPairObservable (n : ℕ) (x y : Lattice) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _ (isClopen_finiteFlatPairEvent n x y)

noncomputable def finiteFlatSignedObservable (n : ℕ) (x y : Lattice)
    (s : Bool → Bool) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _ (isClopen_finiteFlatSignedEvent n x y s)

noncomputable def flatPairObservable (x y : Lattice) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _ (isClopen_flatPairEvent x y)

noncomputable def flatSignedObservable (x y : Lattice)
    (s : Bool → Bool) : Environment →ᵇ ℝ :=
  BoundedContinuousFunction.indicator _ (isClopen_flatSignedEvent x y s)

lemma finiteFlatPairObservable_lift (n : ℕ) [NeZero n] (x y : Lattice)
    (ω : ZeroWindingEnvironment n) :
    finiteFlatPairObservable n x y (periodicLift ω.1) =
      if FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y then 1 else 0 := by
  classical
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatPairEvent n x y
  · have hc := (periodicLift_mem_finiteFlatPairEvent_iff n x y ω).mp hP
    simp [finiteFlatPairObservable, hP, hc]
  · have hc : ¬ FlatPairCertificateAt n (zeroWindingHeight ω).1.1 x y := by
      intro hc
      exact hP ((periodicLift_mem_finiteFlatPairEvent_iff n x y ω).mpr hc)
    simp [finiteFlatPairObservable, hP, hc]

lemma finiteFlatSignedObservable_lift (n : ℕ) [NeZero n]
    (x y : Lattice) (s : Bool → Bool) (ω : ZeroWindingEnvironment n) :
    finiteFlatSignedObservable n x y s (periodicLift ω.1) =
      if FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s then 1 else 0 := by
  classical
  by_cases hP : periodicLift ω.1 ∈ FiniteFlatSignedEvent n x y s
  · have hc := (periodicLift_mem_finiteFlatSignedEvent_iff n x y s ω).mp hP
    simp [finiteFlatSignedObservable, hP, hc]
  · have hc : ¬ FlatSignedCertificateAt n (zeroWindingHeight ω).1.1 x y s := by
      intro hc
      exact hP ((periodicLift_mem_finiteFlatSignedEvent_iff n x y s ω).mpr hc)
    simp [finiteFlatSignedObservable, hP, hc]

/-- The exact four-state law under every actual uniform zero-winding torus
measure, including the zero-measure convention on an empty marked sector. -/
theorem measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair
    (n : ℕ) [NeZero n] [Nonempty (ZeroWindingEnvironment n)]
    (x y : Lattice) (s : Bool → Bool) :
    (zeroWindingFiniteVolumeMeasure n).real (FiniteFlatSignedEvent n x y s) =
      (1 / 4 : ℝ) * (zeroWindingFiniteVolumeMeasure n).real
        (FiniteFlatPairEvent n x y) := by
  have hi : (∫ ω, finiteFlatSignedObservable n x y s ω
      ∂zeroWindingFiniteVolumeMeasure n) =
      (1 / 4 : ℝ) * ∫ ω, finiteFlatPairObservable n x y ω
        ∂zeroWindingFiniteVolumeMeasure n := by
    rw [integral_zeroWindingFiniteVolumeMeasure_eq_average n _
      (finiteFlatSignedObservable n x y s).continuous.measurable,
      integral_zeroWindingFiniteVolumeMeasure_eq_average n _
      (finiteFlatPairObservable n x y).continuous.measurable]
    simp_rw [finiteFlatSignedObservable_lift, finiteFlatPairObservable_lift]
    rw [sum_zeroWinding_flatSigned_eq_quarter_flatPair_ambient]
    ring
  simpa only [finiteFlatSignedObservable, finiteFlatPairObservable,
    BoundedContinuousFunction.indicator_apply, Pi.one_apply,
    integral_indicator_one (isClopen_finiteFlatSignedEvent n x y s).1.measurableSet,
    integral_indicator_one (isClopen_finiteFlatPairEvent n x y).1.measurableSet] using hi

/-- Coordinate bound sufficient to keep two fixed points in different residue
classes. -/
def ResidueDifferenceBound (x y : Lattice) : ℕ :=
  max (x.1 - y.1).natAbs (x.2 - y.2).natAbs

lemma vertexMod_ne_of_residueDifferenceBound_lt {n : ℕ} {x y : Lattice}
    (hxy : x ≠ y) (hn : ResidueDifferenceBound x y < n) :
    vertexMod n x ≠ vertexMod n y := by
  intro heq
  have hfst : ((x.1 : ZMod n) = (y.1 : ZMod n)) := congrArg Prod.fst heq
  have hsnd : ((x.2 : ZMod n) = (y.2 : ZMod n)) := congrArg Prod.snd heq
  have hdvdx : (n : ℤ) ∣ y.1 - x.1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x.1 y.1 n).mp hfst
  have hnatx : n ∣ (y.1 - x.1).natAbs := Int.natCast_dvd.mp hdvdx
  have hdivy : (n : ℤ) ∣ y.2 - x.2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub x.2 y.2 n).mp hsnd
  have hnaty : n ∣ (y.2 - x.2).natAbs := Int.natCast_dvd.mp hdivy
  by_cases hcx : x.1 = y.1
  · have hcy : x.2 ≠ y.2 := by
      intro hcy
      exact hxy (Prod.ext hcx hcy)
    have hne : y.2 - x.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hcy)
    have hpos : 0 < (y.2 - x.2).natAbs := Int.natAbs_pos.mpr hne
    have hle := Nat.le_of_dvd hpos hnaty
    unfold ResidueDifferenceBound at hn
    omega
  · have hne : y.1 - x.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hcx)
    have hpos : 0 < (y.1 - x.1).natAbs := Int.natAbs_pos.mpr hne
    have hle := Nat.le_of_dvd hpos hnatx
    unfold ResidueDifferenceBound at hn
    omega

lemma eventually_vertexMod_ne (x y : Lattice) (hxy : x ≠ y) :
    ∀ᶠ k : ℕ in atTop, vertexMod (2 * (k + 1)) x ≠ vertexMod (2 * (k + 1)) y := by
  filter_upwards [eventually_ge_atTop (ResidueDifferenceBound x y)] with k hk
  apply vertexMod_ne_of_residueDifferenceBound_lt hxy
  omega

/-- **Conditional independent fair signs at a full-plane flat-star sector.**
Along a zero-winding weak cluster sequence with cofinal indices, every one of
the four physical odd-spin assignments has exactly one quarter of the flat-star
measure. The two signs are actual odd spins of singleton DKKLM complementary
components, not projective auxiliary labels. -/
theorem measureReal_flatSigned_eq_quarter_flatPair_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hxy : x ≠ y) (s : Bool → Bool) :
    (π : Measure Environment).real (FlatSignedEvent x y s) =
      (1 / 4 : ℝ) * (π : Measure Environment).real (FlatPairEvent x y) := by
  have hne : ∀ᶠ k in atTop,
      vertexMod (2 * (φ k + 1)) x ≠ vertexMod (2 * (φ k + 1)) y :=
    hφ.eventually (eventually_vertexMod_ne x y hxy)
  have hweakS := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (flatSignedObservable x y s)
  have hweakP := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim)
    (flatPairObservable x y)
  have hS : Tendsto (fun k => ((zeroWindingProbability (φ k) : Measure Environment).real
      (FlatSignedEvent x y s))) atTop
      (𝓝 ((π : Measure Environment).real (FlatSignedEvent x y s))) := by
    simpa only [Function.comp_def, flatSignedObservable,
      BoundedContinuousFunction.indicator_apply, Pi.one_apply,
      integral_indicator_one (isClopen_flatSignedEvent x y s).1.measurableSet] using hweakS
  have hP : Tendsto (fun k => ((zeroWindingProbability (φ k) : Measure Environment).real
      (FlatPairEvent x y))) atTop
      (𝓝 ((π : Measure Environment).real (FlatPairEvent x y))) := by
    simpa only [Function.comp_def, flatPairObservable,
      BoundedContinuousFunction.indicator_apply, Pi.one_apply,
      integral_indicator_one (isClopen_flatPairEvent x y).1.measurableSet] using hweakP
  have hfour : (fun k => ((zeroWindingProbability (φ k) : Measure Environment).real
      (FlatSignedEvent x y s))) =ᶠ[atTop]
      (fun k => (1 / 4 : ℝ) * ((zeroWindingProbability (φ k) : Measure Environment).real
        (FlatPairEvent x y))) := by
    filter_upwards [hne] with k hk
    have heS : FiniteFlatSignedEvent (2 * (φ k + 1)) x y s = FlatSignedEvent x y s := by
      ext ω
      simp [FiniteFlatSignedEvent, FlatSignedEvent, hk]
    have heP : FiniteFlatPairEvent (2 * (φ k + 1)) x y = FlatPairEvent x y := by
      ext ω
      simp [FiniteFlatPairEvent, FlatPairEvent, hk]
    change (zeroWindingFiniteVolumeMeasure (2 * (φ k + 1))).real
      (FlatSignedEvent x y s) = _
    rw [← heS, ← heP]
    exact measureReal_zeroWinding_finiteFlatSigned_eq_quarter_flatPair
      (2 * (φ k + 1)) x y s
  have hscaled : Tendsto (fun k => (1 / 4 : ℝ) *
      ((zeroWindingProbability (φ k) : Measure Environment).real (FlatPairEvent x y)))
      atTop (𝓝 ((1 / 4 : ℝ) * (π : Measure Environment).real (FlatPairEvent x y))) :=
    hP.const_mul (1 / 4 : ℝ)
  exact tendsto_nhds_unique (hS.congr' hfour) hscaled

/-- Ratio form when the explicit flat-star sector has positive mass. No
positivity assumption is hidden in the unnormalized theorem. -/
theorem measureReal_flatSigned_div_flatPair_of_zeroWinding_cluster
    {π : ProbabilityMeasure Environment} {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (zeroWindingProbability ∘ φ) atTop (𝓝 π))
    {x y : Lattice} (hxy : x ≠ y) (s : Bool → Bool)
    (hpos : 0 < (π : Measure Environment).real (FlatPairEvent x y)) :
    (π : Measure Environment).real (FlatSignedEvent x y s) /
        (π : Measure Environment).real (FlatPairEvent x y) = (1 / 4 : ℝ) := by
  rw [measureReal_flatSigned_eq_quarter_flatPair_of_zeroWinding_cluster
    hφ hlim hxy s]
  have hne : (π : Measure Environment).real (FlatPairEvent x y) ≠ 0 := ne_of_gt hpos
  field_simp

/-- Balanced-cluster form through the existing exact winding/local-mixing gate.
The balanced limit, winding positivity and fixed-cylinder mixing are genuine
remaining inputs; none is proved by the component-flip argument. -/
theorem measureReal_flatSigned_eq_quarter_flatPair_of_balanced_mixing
    {π : ProbabilityMeasure Environment}
    (hbal : Tendsto balancedProbability atTop (𝓝 π))
    {p : ℝ} (hp : Tendsto balancedHorizontalPeriodProbability atTop (𝓝 p))
    (hp0 : p ≠ 0)
    (hmix : ∀ C ∈ finiteArrowCylinders,
      Tendsto (fun k => balancedHorizontalPeriodIntersectionProbability k C -
        (balancedProbability k : Measure Environment).real C *
          balancedHorizontalPeriodProbability k) atTop (𝓝 0))
    {x y : Lattice} (hxy : x ≠ y) (s : Bool → Bool) :
    (π : Measure Environment).real (FlatSignedEvent x y s) =
      (1 / 4 : ℝ) * (π : Measure Environment).real (FlatPairEvent x y) := by
  have hz := zeroWinding_tendsto_of_balanced_mixing π hbal hp hp0 hmix
  have hz' : Tendsto (zeroWindingProbability ∘ id) atTop (𝓝 π) := by
    simpa only [Function.comp_id] using hz
  exact measureReal_flatSigned_eq_quarter_flatPair_of_zeroWinding_cluster
    (φ := id) tendsto_id hz' hxy s

end
end SquareIce.TorusLimit.FlatStar
