import SquareIce.TorusLimit.WiredRadiusSignProjectivity

/-!
# Duplicate-free rooted shell moments on actual wired square ice

A finite set of odd seeds is quotiented by equality of actual complementary
components. Thus two seeds of one component contribute only once. Activity uses
the literal zero-on-infinite component potential and `componentRadiusTop`, with
strict lower and closed upper radius bounds. The candidate box contains a
representative of every finite component active at the root.

The main identities are finite-volume `2^k`-weighted laws for moments of this
rooted count and its squared-potential (`S_j`) energy. No exponential arm tail,
scale-uniform moment bound, or `{0,1,2}` potential-value theorem is asserted.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume ComponentBandBridge

noncomputable section

set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false

local instance rootedShellPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- Equal finite component sets have the same canonical exterior anchor,
regardless of the seeds or spins used to present them. -/
lemma exterior_anchor_eq_of_finite_set_eq {s : ℤ} {sigma tau : Lattice → ℤ}
    {C D : Set Lattice} (hC : C.Finite) (hD : D.Finite) (hCD : C = D) :
    (exteriorGeometryOfFinite (s := s) (sigma := sigma) hC).anchor =
      (exteriorGeometryOfFinite (s := s) (sigma := tau) hD).anchor := by
  subst D
  rfl

/-- The actual component potential is constant on an absolute-height sign
fiber, including its finite-support exterior normalization. -/
theorem componentPotential_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed : Lattice) (hC : (complementComponent h.1.1 seed).Finite)
    (hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite)
    (z : Lattice) :
    componentPotential (torusHeightAbs h).1.1 seed hCA z =
      componentPotential h.1.1 seed hC z := by
  have hcomp : complementComponent (torusHeightAbs h).1.1 seed =
      complementComponent h.1.1 seed := complementComponent_torusHeightAbs h seed
  have hedge {u v : Lattice} (_huv : Adjacent u v) :
      componentForm 1 (evenSpin h.1.1) (complementComponent h.1.1 seed) u v =
        componentForm 1 (evenSpin (torusHeightAbs h).1.1)
          (complementComponent (torusHeightAbs h).1.1 seed) u v := by
    rw [componentForm_torusHeightAbs]
  have hp := oneFormPotential_eq_of_adjacent hedge
  have ha := exterior_anchor_eq_of_component_eq hC hCA hcomp
  unfold componentPotential
  rw [← hp, ha]

/-- Two seeds with exactly the same actual complementary component have the
same actual component primitive. -/
theorem componentPotential_eq_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed)
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent h seed').Finite) (z : Lattice) :
    componentPotential h seed hC z = componentPotential h seed' hC' z := by
  have hedge {u v : Lattice} (_huv : Adjacent u v) :
      componentForm 1 (evenSpin h) (complementComponent h seed) u v =
        componentForm 1 (evenSpin h) (complementComponent h seed') u v := by
    rw [hcomp]
  have hp := oneFormPotential_eq_of_adjacent hedge
  have ha := exterior_anchor_eq_of_finite_set_eq (s := 1)
    (sigma := evenSpin h) (tau := evenSpin h) hC' hC hcomp
  unfold componentPotential
  rw [← hp, ha]

/-- The zero-on-infinite potential extension is independent of a seed chosen
within one actual component. -/
theorem componentPotentialOrZero_eq_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed)
    (x : Lattice) :
    componentPotentialOrZero h seed x = componentPotentialOrZero h seed' x := by
  by_cases hC : (complementComponent h seed).Finite
  · have hC' : (complementComponent h seed').Finite := by rwa [hcomp]
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hC',
      componentPotential_eq_of_complementComponent_eq hcomp hC hC']
  · have hC' : ¬ (complementComponent h seed').Finite := by rwa [hcomp]
    rw [componentPotentialOrZero_of_infinite hC,
      componentPotentialOrZero_of_infinite hC']

/-- The actual finite dual fill depends only on the actual component. -/
theorem dualFill_eq_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed)
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent h seed').Finite) :
    dualFill h seed hC = dualFill h seed' hC' := by
  have hedge {u v : Lattice} (_huv : Adjacent u v) :
      componentForm 1 (evenSpin h) (complementComponent h seed) u v =
        componentForm 1 (evenSpin h) (complementComponent h seed') u v := by
    rw [hcomp]
  have ha := exterior_anchor_eq_of_finite_set_eq (s := 1)
    (sigma := evenSpin h) (tau := evenSpin h) hC' hC hcomp
  ext z
  change (¬ ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h seed)) z
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC).anchor) ↔
    (¬ ZeroConnected (componentForm 1 (evenSpin h)
      (complementComponent h seed')) z
    (exteriorGeometryOfFinite (s := 1) (sigma := evenSpin h) hC').anchor)
  rw [(zeroConnected_iff_of_adjacent hedge z _).symm, ha]

/-- The actual dual radius depends only on the actual component. -/
theorem dualRadius_eq_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed)
    (hC : (complementComponent h seed).Finite)
    (hC' : (complementComponent h seed').Finite) :
    dualRadius h seed hC = dualRadius h seed' hC' := by
  unfold dualRadius planeFill
  rw [dualFill_eq_of_complementComponent_eq hcomp hC hC']

/-- The top-valued actual radius depends only on the actual component. -/
theorem componentRadiusTop_eq_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed) :
    componentRadiusTop h seed = componentRadiusTop h seed' := by
  by_cases hC : (complementComponent h seed).Finite
  · have hC' : (complementComponent h seed').Finite := by rwa [hcomp]
    rw [componentRadiusTop_of_finite hC, componentRadiusTop_of_finite hC',
      dualRadius_eq_of_complementComponent_eq hcomp hC hC']
  · have hC' : ¬ (complementComponent h seed').Finite := by rwa [hcomp]
    rw [componentRadiusTop_of_infinite hC, componentRadiusTop_of_infinite hC']

/-- A rooted source component is active when its literal potential is nonzero
at the root and its top-valued literal radius lies in `(R,L]`. -/
def RootedActive (h : Lattice → ℤ) (seed x : Lattice) (R L : ℝ) : Prop :=
  componentPotentialOrZero h seed x ≠ 0 ∧
    ENNReal.ofReal R < componentRadiusTop h seed ∧
    componentRadiusTop h seed ≤ ENNReal.ofReal L

/-- Expanded source form: activity is a finite component with nonzero primitive
at the root and exactly `R < dualRadius ≤ L`. -/
theorem rootedActive_iff {h : Lattice → ℤ} {seed x : Lattice} {R L : ℝ} :
    RootedActive h seed x R L ↔ ∃ hC : (complementComponent h seed).Finite,
      componentPotential h seed hC x ≠ 0 ∧
      R < dualRadius h seed hC ∧ dualRadius h seed hC ≤ L := by
  have hrpos (hC : (complementComponent h seed).Finite) :
      0 < dualRadius h seed hC :=
    lt_of_lt_of_le zero_lt_one (one_le_dualRadius _ _ _)
  constructor
  · rintro ⟨hp, hlow, hupp⟩
    have hC := finite_of_componentPotentialOrZero_ne_zero hp
    rw [componentPotentialOrZero_of_finite hC] at hp
    rw [componentRadiusTop_of_finite hC] at hlow hupp
    have hlow' : R < dualRadius h seed hC :=
      (ENNReal.ofReal_lt_ofReal_iff (hrpos hC)).mp hlow
    have hL0 : 0 ≤ L := by
      have hpos : 0 < ENNReal.ofReal L :=
        (ENNReal.ofReal_pos.mpr (hrpos hC)).trans_le hupp
      exact (ENNReal.ofReal_pos.mp hpos).le
    have hupp' : dualRadius h seed hC ≤ L :=
      (ENNReal.ofReal_le_ofReal_iff hL0).mp hupp
    exact ⟨hC, hp, hlow', hupp'⟩
  · rintro ⟨hC, hp, hlow, hupp⟩
    rw [RootedActive, componentPotentialOrZero_of_finite hC,
      componentRadiusTop_of_finite hC,
      ENNReal.ofReal_lt_ofReal_iff (hrpos hC),
      ENNReal.ofReal_le_ofReal_iff ((hrpos hC).le.trans hupp)]
    exact ⟨hp, hlow, hupp⟩

/-- Activity is independent of the odd representative of an actual component. -/
theorem rootedActive_of_complementComponent_eq {h : Lattice → ℤ}
    {seed seed' : Lattice}
    (hcomp : complementComponent h seed' = complementComponent h seed)
    (x : Lattice) (R L : ℝ) :
    RootedActive h seed x R L ↔ RootedActive h seed' x R L := by
  unfold RootedActive
  rw [componentPotentialOrZero_eq_of_complementComponent_eq hcomp,
    componentRadiusTop_eq_of_complementComponent_eq hcomp]

/-- The zero-on-infinite actual potential is constant on an absolute-height
sign fiber, including infinite components. -/
theorem componentPotentialOrZero_torusHeightAbs {n : ℕ} (h : TorusHeight n)
    (seed x : Lattice) :
    componentPotentialOrZero (torusHeightAbs h).1.1 seed x =
      componentPotentialOrZero h.1.1 seed x := by
  by_cases hC : (complementComponent h.1.1 seed).Finite
  · have hCA : (complementComponent (torusHeightAbs h).1.1 seed).Finite := by
      rw [complementComponent_torusHeightAbs]
      exact hC
    rw [componentPotentialOrZero_of_finite hC,
      componentPotentialOrZero_of_finite hCA,
      componentPotential_torusHeightAbs]
  · have hCA : ¬ (complementComponent (torusHeightAbs h).1.1 seed).Finite := by
      rw [complementComponent_torusHeightAbs]
      exact hC
    rw [componentPotentialOrZero_of_infinite hC,
      componentPotentialOrZero_of_infinite hCA]

/-- The actual periodic-lift potential agrees with its absolute profile. -/
theorem componentPotentialOrZero_periodicLift_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed x : Lattice) :
    componentPotentialOrZero (normalizedHeight (periodicLift ω.1.1)) seed x =
      componentPotentialOrZero (positiveBoundaryAbsoluteHeight ω).1.1.1 seed x := by
  exact (componentPotentialOrZero_torusHeightAbs (zeroWindingHeight ω.1) seed x).symm

/-- Rooted activity on the actual periodic lift is exactly rooted activity on
its nonnegative absolute profile. -/
theorem rootedActive_periodicLift_iff_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed x : Lattice) (R L : ℝ) :
    RootedActive (normalizedHeight (periodicLift ω.1.1)) seed x R L ↔
      RootedActive (positiveBoundaryAbsoluteHeight ω).1.1.1 seed x R L := by
  unfold RootedActive
  rw [componentPotentialOrZero_periodicLift_eq_absolute,
    componentRadiusTop_periodicLift_eq_absolute]

/-- Seeds are identified precisely when they name the same actual component. -/
def rootedSeedSetoid (h : Lattice → ℤ) (s : Finset Lattice) : Setoid (↥s) where
  r a b := complementComponent h a.1 = complementComponent h b.1
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }

/-- The finite duplicate-free component classes represented by `s`. -/
abbrev RootedComponentClass (h : Lattice → ℤ) (s : Finset Lattice) :=
  Quotient (rootedSeedSetoid h s)

/-- The selected odd-seed representative of a rooted component class. -/
noncomputable def rootedClassRepresentative {h : Lattice → ℤ} {s : Finset Lattice}
    (c : RootedComponentClass h s) : Lattice := (Quotient.out c).1

/-- Exact component relation between a class representative and its generator. -/
theorem rootedClassRepresentative_mk_component {h : Lattice → ℤ}
    {s : Finset Lattice} (a : ↥s) :
    complementComponent h
        (rootedClassRepresentative (Quotient.mk (rootedSeedSetoid h s) a)) =
      complementComponent h a.1 := by
  exact Quotient.exact
    (Quotient.out_eq (Quotient.mk (rootedSeedSetoid h s) a))

/-- Agreement of components on a marked family induces the identity-on-seeds
equivalence of its duplicate-free component classes. -/
noncomputable def rootedComponentClassEquiv {h k : Lattice → ℤ} (s : Finset Lattice)
    (hcomp : ∀ a ∈ s, complementComponent h a = complementComponent k a) :
    RootedComponentClass h s ≃ RootedComponentClass k s :=
  Quotient.congr (Equiv.refl _) (fun a b => by
    change complementComponent h a.1 = complementComponent h b.1 ↔
      complementComponent k a.1 = complementComponent k b.1
    rw [hcomp a.1 a.2, hcomp b.1 b.2])

/-- A class is active when its representative's actual component is active. -/
def RootedClassActive (h : Lattice → ℤ) (s : Finset Lattice)
    (c : RootedComponentClass h s) (x : Lattice) (R L : ℝ) : Prop :=
  RootedActive h (rootedClassRepresentative c) x R L

/-- Activity of a generated class is exactly activity of its generating seed. -/
theorem rootedClassActive_mk {h : Lattice → ℤ} {s : Finset Lattice}
    (a : ↥s) (x : Lattice) (R L : ℝ) :
    RootedClassActive h s (Quotient.mk (rootedSeedSetoid h s) a) x R L ↔
      RootedActive h a.1 x R L := by
  exact rootedActive_of_complementComponent_eq
    (rootedClassRepresentative_mk_component a).symm x R L

/-- **Source-rooted count:** distinct actual represented components with
nonzero potential at `x` and radius in `(R,L]`, not `card (FreeComponent ...)`. -/
noncomputable def rootedShellCount (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) : ℕ := by
  classical
  exact Fintype.card {c : RootedComponentClass h s // RootedClassActive h s c x R L}

/-- **Source-rooted squared-potential energy:** one square per distinct actual
component class. This is the finite `S_j` shape. -/
noncomputable def rootedShellEnergy (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) : ℝ :=
  ∑ c : RootedComponentClass h s,
    if RootedClassActive h s c x R L then
      (componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ) ^ 2
    else 0

/-- The duplicate-free count is at most the finite marked seed cardinality. -/
theorem rootedShellCount_le_card_seeds (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) :
    rootedShellCount h s x R L ≤ s.card := by
  classical
  unfold rootedShellCount
  calc
    Fintype.card {c : RootedComponentClass h s // RootedClassActive h s c x R L} ≤
        Fintype.card (RootedComponentClass h s) := Fintype.card_subtype_le _
    _ ≤ Fintype.card (↥s) := Fintype.card_quotient_le _
    _ = s.card := Fintype.card_coe s

/-- Squared potentials are nonnegative, so rooted shell energy is nonnegative. -/
theorem rootedShellEnergy_nonneg (h : Lattice → ℤ) (s : Finset Lattice)
    (x : Lattice) (R L : ℝ) : 0 ≤ rootedShellEnergy h s x R L := by
  unfold rootedShellEnergy
  apply Finset.sum_nonneg
  intro c _hc
  split_ifs <;> positivity

/-- Equality of actual components and activity on the marked seeds transports
rooted counts without casting any quotient `Fintype` instance. -/
theorem rootedShellCount_eq_of_equiv {h k : Lattice → ℤ} (s : Finset Lattice)
    (hcomp : ∀ a ∈ s, complementComponent h a = complementComponent k a)
    {x : Lattice} {R L : ℝ}
    (hactive : ∀ a ∈ s, RootedActive h a x R L ↔ RootedActive k a x R L) :
    rootedShellCount h s x R L = rootedShellCount k s x R L := by
  let e := rootedComponentClassEquiv s hcomp
  unfold rootedShellCount
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv e
  intro c
  refine Quotient.inductionOn c (motive := fun c =>
    RootedClassActive h s c x R L ↔ RootedClassActive k s (e c) x R L) ?_
  intro a
  change RootedClassActive h s (Quotient.mk (rootedSeedSetoid h s) a) x R L ↔
    RootedClassActive k s (Quotient.mk (rootedSeedSetoid k s) a) x R L
  exact (rootedClassActive_mk a x R L).trans
    ((hactive a.1 a.2).trans (rootedClassActive_mk a x R L).symm)

/-- Agreement of actual components, activity and potentials on marked seeds
transports rooted squared-potential energies. -/
theorem rootedShellEnergy_eq_of_equiv {h k : Lattice → ℤ} (s : Finset Lattice)
    (hcomp : ∀ a ∈ s, complementComponent h a = complementComponent k a)
    {x : Lattice} {R L : ℝ}
    (hactive : ∀ a ∈ s, RootedActive h a x R L ↔ RootedActive k a x R L)
    (hpot : ∀ a ∈ s, componentPotentialOrZero h a x =
      componentPotentialOrZero k a x) :
    rootedShellEnergy h s x R L = rootedShellEnergy k s x R L := by
  let e := rootedComponentClassEquiv s hcomp
  unfold rootedShellEnergy
  apply Finset.sum_equiv e (by simp)
  intro c _hc
  refine Quotient.inductionOn c (motive := fun c =>
    (if RootedClassActive h s c x R L then
      (componentPotentialOrZero h (rootedClassRepresentative c) x : ℝ) ^ 2 else 0) =
    (if RootedClassActive k s (e c) x R L then
      (componentPotentialOrZero k (rootedClassRepresentative (e c)) x : ℝ) ^ 2 else 0)) ?_
  intro a
  change _ = (if RootedClassActive k s (Quotient.mk (rootedSeedSetoid k s) a)
      x R L then (componentPotentialOrZero k (rootedClassRepresentative
        (Quotient.mk (rootedSeedSetoid k s) a)) x : ℝ) ^ 2 else 0)
  have ha : RootedClassActive h s (Quotient.mk (rootedSeedSetoid h s) a) x R L ↔
      RootedClassActive k s (Quotient.mk (rootedSeedSetoid k s) a) x R L :=
    (rootedClassActive_mk a x R L).trans
      ((hactive a.1 a.2).trans (rootedClassActive_mk a x R L).symm)
  have hp : componentPotentialOrZero h (rootedClassRepresentative
        (Quotient.mk (rootedSeedSetoid h s) a)) x =
      componentPotentialOrZero k (rootedClassRepresentative
        (Quotient.mk (rootedSeedSetoid k s) a)) x := by
    calc
      componentPotentialOrZero h (rootedClassRepresentative
          (Quotient.mk (rootedSeedSetoid h s) a)) x =
          componentPotentialOrZero h a.1 x :=
        componentPotentialOrZero_eq_of_complementComponent_eq
          (rootedClassRepresentative_mk_component a).symm x
      _ = componentPotentialOrZero k a.1 x := hpot a.1 a.2
      _ = componentPotentialOrZero k (rootedClassRepresentative
          (Quotient.mk (rootedSeedSetoid k s) a)) x :=
        (componentPotentialOrZero_eq_of_complementComponent_eq
          (rootedClassRepresentative_mk_component a).symm x).symm
  by_cases ha' : RootedClassActive h s
      (Quotient.mk (rootedSeedSetoid h s) a) x R L
  · rw [if_pos ha', if_pos (ha.mp ha'), hp]
  · rw [if_neg ha', if_neg (fun hk => ha' (ha.mpr hk))]

/-- The finite odd-seed box of radius `⌈L-1⌉₊` centered at the root. -/
noncomputable def rootedSeedCandidates (x : Lattice) (L : ℝ) : Finset Lattice :=
  (centeredFaceBox x ⌈L - 1⌉₊).filter OddFace

@[simp] theorem mem_rootedSeedCandidates {x seed : Lattice} {L : ℝ} :
    seed ∈ rootedSeedCandidates x L ↔
      seed ∈ centeredFaceBox x ⌈L - 1⌉₊ ∧ OddFace seed := by
  simp [rootedSeedCandidates]

/-- Every source component active in `(R,L]` has one candidate class. This is
the finite-search/faithfulness step for source `N_t(x)`. -/
theorem exists_rooted_candidate_class_of_active {h : Lattice → ℤ}
    {seed x : Lattice} {R L : ℝ} (hseed : OddFace seed)
    (hactive : RootedActive h seed x R L) :
    ∃ a : ↥(rootedSeedCandidates x L),
      complementComponent h (rootedClassRepresentative
        (Quotient.mk (rootedSeedSetoid h (rootedSeedCandidates x L)) a)) =
          complementComponent h seed ∧
      RootedClassActive h (rootedSeedCandidates x L)
        (Quotient.mk (rootedSeedSetoid h (rootedSeedCandidates x L)) a) x R L := by
  obtain ⟨hC, hp, hlow, hupp⟩ := rootedActive_iff.mp hactive
  have hn : L - 1 ≤ (⌈L - 1⌉₊ : ℝ) := Nat.le_ceil _
  have hbox : seed ∈ centeredFaceBox x ⌈L - 1⌉₊ :=
    seed_mem_centeredFaceBox_of_active_of_dualRadius_le hseed hC hp (by linarith)
  let a : ↥(rootedSeedCandidates x L) := ⟨seed, mem_rootedSeedCandidates.mpr ⟨hbox, hseed⟩⟩
  refine ⟨a, rootedClassRepresentative_mk_component a, ?_⟩
  exact (rootedClassActive_mk a x R L).mpr hactive

/-- The source `N_t(x)` finite candidate realization. -/
noncomputable def sourceSameScaleCount (h : Lattice → ℤ) (x : Lattice) (t : ℝ) : ℕ :=
  rootedShellCount h (rootedSeedCandidates x (2 * t)) x t (2 * t)

/-- The source `S_j` finite candidate realization. At `j = 0`, `0 < r`
together with the proved `1 ≤ r` represents the closed source interval `[1,2]`;
at positive `j` the endpoint convention is `(2^j,2^(j+1)]`. -/
noncomputable def sourceDyadicEnergy (h : Lattice → ℤ) (x : Lattice) (j : ℕ) : ℝ :=
  if j = 0 then rootedShellEnergy h (rootedSeedCandidates x 2) x 0 2
  else rootedShellEnergy h (rootedSeedCandidates x (2 ^ (j + 1))) x
    (2 ^ j) (2 ^ (j + 1))

/-- The zero dyadic shell includes the closed lower endpoint by using only
`r > 0`; the missing `1 ≤ r` conjunct is automatic for every actual radius. -/
theorem sourceInitialDyadic_active_iff {h : Lattice → ℤ} {seed x : Lattice} :
    RootedActive h seed x 0 2 ↔ ∃ hC : (complementComponent h seed).Finite,
      componentPotential h seed hC x ≠ 0 ∧
      1 ≤ dualRadius h seed hC ∧ dualRadius h seed hC ≤ 2 := by
  rw [rootedActive_iff]
  constructor
  · rintro ⟨hC, hp, hlow, hupp⟩
    exact ⟨hC, hp, one_le_dualRadius _ _ _, hupp⟩
  · rintro ⟨hC, hp, hone, hupp⟩
    exact ⟨hC, hp, lt_of_lt_of_le zero_lt_one hone, hupp⟩

@[simp] theorem sourceDyadicEnergy_zero (h : Lattice → ℤ) (x : Lattice) :
    sourceDyadicEnergy h x 0 = rootedShellEnergy h (rootedSeedCandidates x 2) x 0 2 := by
  simp [sourceDyadicEnergy]

/-- Actual complementary components on a periodic lift agree with those on its
nonnegative absolute profile. -/
theorem complementComponent_periodicLift_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (seed : Lattice) :
    complementComponent (normalizedHeight (periodicLift ω.1.1)) seed =
      complementComponent (positiveBoundaryAbsoluteHeight ω).1.1.1 seed := by
  exact (complementComponent_torusHeightAbs (zeroWindingHeight ω.1) seed).symm

/-- The duplicate-free rooted count on an actual periodic lift is exactly the
count on its absolute profile. -/
theorem rootedShellCount_periodicLift_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (s : Finset Lattice) (x : Lattice) (R L : ℝ) :
    rootedShellCount (normalizedHeight (periodicLift ω.1.1)) s x R L =
      rootedShellCount (positiveBoundaryAbsoluteHeight ω).1.1.1 s x R L := by
  apply rootedShellCount_eq_of_equiv s
    (fun a _ha => complementComponent_periodicLift_eq_absolute ω a)
  intro a _ha
  exact rootedActive_periodicLift_iff_absolute ω a x R L

/-- The squared-potential rooted energy on an actual periodic lift is exactly
that on its absolute profile. -/
theorem rootedShellEnergy_periodicLift_eq_absolute {n : ℕ} [NeZero n]
    {B : Set (Vertex n)} (ω : PositiveBoundaryZeroWindingEnvironment n B)
    (s : Finset Lattice) (x : Lattice) (R L : ℝ) :
    rootedShellEnergy (normalizedHeight (periodicLift ω.1.1)) s x R L =
      rootedShellEnergy (positiveBoundaryAbsoluteHeight ω).1.1.1 s x R L := by
  apply rootedShellEnergy_eq_of_equiv s
    (fun a _ha => complementComponent_periodicLift_eq_absolute ω a)
    (fun a _ha => rootedActive_periodicLift_iff_absolute ω a x R L)
  intro a _ha
  exact componentPotentialOrZero_periodicLift_eq_absolute ω a x

/-- **Exact rooted count moments on the actual `2^k`-wired measure.**  The
count on the left is taken on the normalized periodic-lift height. -/
theorem integral_positiveBoundaryZeroWinding_rootedShellCount_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset Lattice) (x : Lattice) (R L : ℝ) (p : ℕ) :
    (∫ ω, (rootedShellCount (normalizedHeight (periodicLift ω.1.1))
        s x R L : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (rootedShellCount ξ.1.1.1.1 s x R L : ℝ) ^ p) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  simp_rw [rootedShellCount_periodicLift_eq_absolute]
  exact integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => (rootedShellCount ξ.1.1.1 s x R L : ℝ) ^ p)

/-- **Exact rooted count tilts on the actual `2^k`-wired measure.** -/
theorem integral_positiveBoundaryZeroWinding_rootedShellCount_tilt
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset Lattice) (x : Lattice) (R L q : ℝ) :
    (∫ ω, q ^ rootedShellCount (normalizedHeight (periodicLift ω.1.1))
        s x R L ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        q ^ rootedShellCount ξ.1.1.1.1 s x R L) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  simp_rw [rootedShellCount_periodicLift_eq_absolute]
  exact integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => q ^ rootedShellCount ξ.1.1.1 s x R L)

/-- Scalar-exponential form of the rooted count tilt, with the same exact
normalization and no asserted volume-uniform bound. -/
theorem integral_positiveBoundaryZeroWinding_rootedShellCount_exp
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset Lattice) (x : Lattice) (R L t : ℝ) :
    (∫ ω, Real.exp (t * (rootedShellCount
        (normalizedHeight (periodicLift ω.1.1)) s x R L : ℝ))
        ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (Real.exp t) ^ rootedShellCount ξ.1.1.1.1 s x R L) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  have hexp (k : ℕ) : Real.exp (t * (k : ℝ)) = (Real.exp t) ^ k := by
    calc
      Real.exp (t * (k : ℝ)) = Real.exp ((k : ℝ) * t) := by congr 1; ring
      _ = (Real.exp t) ^ k := Real.exp_nat_mul t k
  simp_rw [hexp]
  exact integral_positiveBoundaryZeroWinding_rootedShellCount_tilt
    (R := R) (L := L) (q := Real.exp t) n B s x

/-- **Exact rooted squared-potential energy moments on the actual wired law.**
This is the finite `S_j` calculation with one term per actual component. -/
theorem integral_positiveBoundaryZeroWinding_rootedShellEnergy_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (s : Finset Lattice) (x : Lattice) (R L : ℝ) (p : ℕ) :
    (∫ ω, (rootedShellEnergy (normalizedHeight (periodicLift ω.1.1))
        s x R L) ^ p ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (rootedShellEnergy ξ.1.1.1.1 s x R L) ^ p) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  simp_rw [rootedShellEnergy_periodicLift_eq_absolute]
  exact integral_positiveBoundaryZeroWinding_abs n B
    (fun ξ => (rootedShellEnergy ξ.1.1.1 s x R L) ^ p)

/-- Exact moment formula specialized to the literal source `N_t(x)` candidate
construction, retaining its `t` and `2*t` radii verbatim. -/
theorem integral_positiveBoundaryZeroWinding_sourceSameScaleCount_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (t : ℝ) (p : ℕ) :
    (∫ ω, (sourceSameScaleCount (normalizedHeight (periodicLift ω.1.1))
        x t : ℝ) ^ p ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (sourceSameScaleCount ξ.1.1.1.1 x t : ℝ) ^ p) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  exact integral_positiveBoundaryZeroWinding_rootedShellCount_moment
    n B (rootedSeedCandidates x (2 * t)) x t (2 * t) p

/-- Exact squared-potential moment formula specialized to source `S_j` for
all `j`, including the closed exceptional interval `[1,2]`. -/
theorem integral_positiveBoundaryZeroWinding_sourceDyadicEnergy_moment
    (n : ℕ) [NeZero n] (B : Set (Vertex n))
    [Nonempty (PositiveBoundaryZeroWindingEnvironment n B)]
    (x : Lattice) (j p : ℕ) :
    (∫ ω, (sourceDyadicEnergy (normalizedHeight (periodicLift ω.1.1))
        x j) ^ p ∂positiveBoundaryZeroWindingMeasure n B) =
      (∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ *
        (sourceDyadicEnergy ξ.1.1.1.1 x j) ^ p) /
        ∑ ξ : PositiveBoundaryProfile n B, positiveBoundaryWeight ξ := by
  by_cases hj : j = 0
  · subst j
    exact integral_positiveBoundaryZeroWinding_rootedShellEnergy_moment
      n B (rootedSeedCandidates x 2) x 0 2 p
  · simpa only [sourceDyadicEnergy, hj, if_false] using
      (integral_positiveBoundaryZeroWinding_rootedShellEnergy_moment
        n B (rootedSeedCandidates x (2 ^ (j + 1))) x (2 ^ j) (2 ^ (j + 1)) p)

end
end SquareIce.TorusLimit
