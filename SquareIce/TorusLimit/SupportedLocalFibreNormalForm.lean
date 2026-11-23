import SquareIce.TorusLimit.AdaptedRawSupportedTwoPointAssembly
import SquareIce.TorusLimit.AdaptedProfileConnectivity

/-!
# Extraction of actual sampled local fibres

An arbitrary nonnegative profile, supported or not, has one of the following
one-site geometries at a centre with a neighbour: a two-point insertion or
common-neighbour fibre, or a singleton caused by unequal neighbours, common
zero neighbours, or the normalized origin.  The two-point branch is the
literal `SampledTwoPointFibre` from the supported assembly.  Its two candidates
are constructed from the actual profile, without replacing its exterior.

The supported version starts with an `AdaptedProfile`.  Every branch has an
exact raw `adaptedRawWeight` heat-bath kernel at the original sampled point.
No ordered coupling, convergence, or global CBC assertion is made.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance supportedLocalFibrePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Raise one non-origin centre by two when every neighbour is one above its
old value.  Unlike `raisedNonnegativeTorusHeight`, the old centre value need
not be zero.  This is the companion operation for a lower common-neighbour
sample. -/
def raisedByTwoTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (h0 : v ≠ vertexMod n 0)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) : TorusHeight n where
  val :=
    { val := raisedHeightValue ξ v
      property := by
        constructor
        · simp [raisedHeightValue, Ne.symm h0, ξ.1.1.2.1]
        · intro x y hxy
          have hstep := ξ.1.1.2.2 x y hxy
          by_cases hx : vertexMod n x = v
          · by_cases hy : vertexMod n y = v
            · simpa only [raisedHeightValue, if_pos hx, if_pos hy,
                add_sub_add_right_eq_sub] using hstep
            · have hxval : ξ.1.1.1 x = torusHeightAt ξ.1 v := by
                rw [← torusHeightAt_vertexMod ξ.1 x, hx]
              have hyval : ξ.1.1.1 y = torusHeightAt ξ.1 v + 1 := by
                rw [← torusHeightAt_vertexMod ξ.1 y]
                apply hnbr (vertexMod n y)
                exact ⟨hy, y, x, adjacent_swap hxy, rfl, hx⟩
              simp [raisedHeightValue, hx, hy, hxval, hyval]
          · by_cases hy : vertexMod n y = v
            · have hyval : ξ.1.1.1 y = torusHeightAt ξ.1 v := by
                rw [← torusHeightAt_vertexMod ξ.1 y, hy]
              have hxval : ξ.1.1.1 x = torusHeightAt ξ.1 v + 1 := by
                rw [← torusHeightAt_vertexMod ξ.1 x]
                apply hnbr (vertexMod n x)
                exact ⟨hx, x, y, hxy, rfl, hy⟩
              simp [raisedHeightValue, hx, hy, hxval, hyval]
            · simpa [raisedHeightValue, hx, hy] using hstep }
  property x := by
    constructor
    · apply raisedHeightValue_period
      simp [vertexMod]
    · apply raisedHeightValue_period
      simp [vertexMod]

/-- The generic one-site raise as a nonnegative profile. -/
def raisedByTwoNonnegativeTorusHeight {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (h0 : v ≠ vertexMod n 0)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) :
    NonnegativeTorusHeight n :=
  ⟨raisedByTwoTorusHeight ξ v h0 hnbr, fun x => by
    exact add_nonneg (ξ.2 x) (by split <;> norm_num)⟩

@[simp] lemma raisedByTwoNonnegativeTorusHeight_at {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v u : Vertex n)
    (h0 : v ≠ vertexMod n 0)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) :
    torusHeightAt (raisedByTwoNonnegativeTorusHeight ξ v h0 hnbr).1 u =
      torusHeightAt ξ.1 u + if u = v then 2 else 0 := by
  change raisedHeightValue ξ v (planeRepresentative u) = _
  simp [raisedHeightValue, torusHeightAt]

@[simp] lemma raisedByTwoNonnegativeTorusHeight_at_self {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v : Vertex n)
    (h0 : v ≠ vertexMod n 0)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) :
    torusHeightAt (raisedByTwoNonnegativeTorusHeight ξ v h0 hnbr).1 v =
      torusHeightAt ξ.1 v + 2 := by simp

lemma raisedByTwoNonnegativeTorusHeight_at_of_ne {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) (v u : Vertex n) (hu : u ≠ v)
    (h0 : v ≠ vertexMod n 0)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ξ.1 w = torusHeightAt ξ.1 v + 1) :
    torusHeightAt (raisedByTwoNonnegativeTorusHeight ξ v h0 hnbr).1 u =
      torusHeightAt ξ.1 u := by simp [hu]

/-- A positive centre cannot be the normalized origin. -/
lemma vertex_ne_origin_of_positive {n : ℕ} [NeZero n]
    (ξ : NonnegativeTorusHeight n) {v : Vertex n}
    (hv : 0 < torusHeightAt ξ.1 v) : v ≠ vertexMod n 0 := by
  intro hv0
  have hz : torusHeightAt ξ.1 v = 0 := by
    rw [hv0, torusHeightAt_vertexMod]
    exact ξ.1.1.2.1
  omega

namespace SampledTwoPointFibre

variable {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}

/-- The lower candidate, without rebasing the sample. -/
def lowerCandidate (F : SampledTwoPointFibre s v) : NonnegativeTorusHeight n :=
  match F with
  | .insertion F => F.oldProfile
  | .common F => F.lower

/-- The upper candidate, without rebasing the sample. -/
def upperCandidate (F : SampledTwoPointFibre s v) : NonnegativeTorusHeight n :=
  match F with
  | .insertion F => F.newProfile
  | .common F => F.upper

lemma lowerCandidate_ne_upperCandidate (F : SampledTwoPointFibre s v) :
    F.lowerCandidate ≠ F.upperCandidate := by
  cases F with
  | insertion F => exact F.new_ne_old
  | common F => exact F.lower_ne_upper

lemma sample_eq (F : SampledTwoPointFibre s v) :
    s = F.lowerCandidate ∨ s = F.upperCandidate := by
  cases F with
  | insertion F => exact F.sample
  | common F => exact F.sample

/-- The lower candidate lies in the actual fibre at the sampled point. -/
lemma lowerOutside (F : SampledTwoPointFibre s v) :
    AdaptedSameOutside v s F.lowerCandidate := by
  cases F with
  | insertion F => exact F.outside
  | common F => exact F.outside

/-- The upper candidate also lies in the actual fibre at the sampled point. -/
lemma upperOutside (F : SampledTwoPointFibre s v) :
    AdaptedSameOutside v s F.upperCandidate := by
  intro w hw
  cases F with
  | insertion F =>
      exact (F.outside w hw).trans (F.hins.eq_of_ne w hw).symm
  | common F =>
      exact (F.outside w hw).trans (F.upper_eq w hw).symm

lemma lowerRelation (F : SampledTwoPointFibre s v) :
    AdaptedSameOutside v F.lowerCandidate s :=
  adaptedSameOutside_symm F.lowerOutside

/-- Exact membership classification at the actual sampled point. -/
theorem mem_iff (F : SampledTwoPointFibre s v) (ζ : NonnegativeTorusHeight n) :
    AdaptedSameOutside v s ζ ↔ ζ = F.lowerCandidate ∨ ζ = F.upperCandidate := by
  cases F with
  | insertion F =>
      constructor
      · intro h
        exact (adaptedSameOutside_insertion_iff F.hins F.hnbr ⟨F.u, F.huv⟩ ζ).mp
          (adaptedSameOutside_trans F.relation h)
      · rintro (rfl | rfl)
        · exact F.outside
        · exact (SampledTwoPointFibre.upperOutside (.insertion F))
  | common F =>
      constructor
      · intro h
        apply (agree_off_iff_eq_lower_or_upper_of_commonNeighbours_ge_two
          F.hnbr F.huv F.lower_v F.upper_v F.upper_eq ζ).mp
        intro w hw
        exact (h w hw).symm.trans (F.outside w hw)
      · rintro (rfl | rfl)
        · exact F.outside
        · exact (SampledTwoPointFibre.upperOutside (.common F))

/-- The supported sample makes at least one of its actual two candidates
admissible. -/
lemma support (F : SampledTwoPointFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) :
    AbsoluteAdaptedCondition D F.lowerCandidate ∨
      AbsoluteAdaptedCondition D F.upperCandidate := by
  cases F with
  | insertion F => exact F.support D hsD
  | common F => exact F.support D hsD

/-- The lower mass in the exact two-point raw kernel. -/
def lowerMass {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}
    (D : AdaptedBoundaryData n) (F : SampledTwoPointFibre s v) : ℝ :=
  match F with
  | .insertion F => adaptedRawLowerRatio D F.oldProfile F.newProfile
  | .common F => optionalLowerMass (AbsoluteAdaptedCondition D F.lower)
      (AbsoluteAdaptedCondition D F.upper)

/-- The exact raw heat-bath kernel, rebased only by its proved exterior
relation and evaluated at the original supported sample. -/
theorem kernel (F : SampledTwoPointFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) s ζ =
      if ζ = F.lowerCandidate then F.lowerMass D
      else if ζ = F.upperCandidate then 1 - F.lowerMass D else 0 := by
  have hsymm : ∀ {a b : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b a :=
    fun h => adaptedSameOutside_symm h
  have htrans : ∀ {a b c : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b c →
        AdaptedSameOutside v a c :=
    fun hab hbc => adaptedSameOutside_trans hab hbc
  cases F with
  | insertion F =>
      have hrebase := congrFun (fiberKernel_congr_of_equiv
        (w := adaptedRawWeight D) (outside := AdaptedSameOutside v)
        hsymm htrans F.relation) ζ
      rw [← hrebase]
      exact F.kernel D (F.support D hsD) ζ
  | common F =>
      have hrebase := congrFun (fiberKernel_congr_of_equiv
        (w := adaptedRawWeight D) (outside := AdaptedSameOutside v)
        hsymm htrans F.relation) ζ
      rw [← hrebase]
      exact F.kernel D (F.support D hsD) ζ

end SampledTwoPointFibre

/-- Pack an arbitrary supplied insertion pair around any actual sample in its
fibre.  The supplied profiles, neighbour witness and exterior equalities are
retained definitionally. -/
def sampledInsertionOfSameOutside {n : ℕ} [NeZero n]
    (s ξ η : NonnegativeTorusHeight n) (v u : Vertex n)
    (hins : ProfileInsertion ξ η v) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = 1)
    (hs : AdaptedSameOutside v ξ s) : SampledTwoPointFibre s v :=
  .insertion
    { oldProfile := ξ
      newProfile := η
      u := u
      huv := huv
      hins := hins
      hnbr := hnbr
      sample := (adaptedSameOutside_insertion_iff hins hnbr ⟨u, huv⟩ s).mp hs }

/-- Pack an arbitrary supplied common-neighbour pair around any actual sample
in its fibre.  Neither candidate is required to be admissible; support is an
additional fact of the sampled profile, proved separately. -/
def sampledCommonOfSameOutside {n : ℕ} [NeZero n]
    (s ξ η : NonnegativeTorusHeight n) (v u : Vertex n) {m : ℤ}
    (hm : 2 ≤ m) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hs : AdaptedSameOutside v ξ s) : SampledTwoPointFibre s v :=
  .common
    { lower := ξ
      upper := η
      m := m
      u := u
      hm := hm
      huv := huv
      hnbr := hnbr
      lower_v := hξv
      upper_v := hηv
      upper_eq := hη
      sample := by
        apply (agree_off_iff_eq_lower_or_upper_of_commonNeighbours_ge_two
          hnbr huv hξv hηv hη s).mp
        intro w hw
        exact (hs w hw).symm }

/-- Construct an insertion normal form from the actual old/zero sample. -/
def sampledInsertionOfLower {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v u : Vertex n)
    (h0 : v ≠ vertexMod n 0) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 1)
    (hsv : torusHeightAt s.1 v = 0) : SampledTwoPointFibre s v := by
  have hr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt s.1 w = torusHeightAt s.1 v + 1 := by
    intro w hw
    rw [hnbr w hw, hsv]
    norm_num
  let t := raisedByTwoNonnegativeTorusHeight s v h0 hr
  have htv : torusHeightAt t.1 v = 2 := by simp [t, hsv]
  have ht : ∀ w : Vertex n, w ≠ v → torusHeightAt t.1 w = torusHeightAt s.1 w := by
    intro w hw
    exact raisedByTwoNonnegativeTorusHeight_at_of_ne s v w hw h0 hr
  exact .insertion
    { oldProfile := s
      newProfile := t
      u := u
      huv := huv
      hins := { old_zero := hsv, new_pos := by omega, eq_of_ne := ht }
      hnbr := hnbr
      sample := Or.inl rfl }

/-- Construct an insertion normal form from the actual new/two sample. -/
def sampledInsertionOfUpper {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v u : Vertex n) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 1)
    (hsv : torusHeightAt s.1 v = 2) : SampledTwoPointFibre s v := by
  have hv : 2 ≤ torusHeightAt s.1 v := by omega
  have hr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt s.1 w = torusHeightAt s.1 v - 1 := by
    intro w hw
    rw [hnbr w hw, hsv]
    norm_num
  let t := loweredNonnegativeTorusHeight s v hv hr
  have htv : torusHeightAt t.1 v = 0 := by simp [t, hsv]
  have ht : ∀ w : Vertex n, w ≠ v → torusHeightAt s.1 w = torusHeightAt t.1 w := by
    intro w hw
    symm
    exact loweredNonnegativeTorusHeight_at_of_ne s v w hw hv hr
  have htnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt t.1 w = 1 := by
    intro w hw
    rw [loweredNonnegativeTorusHeight_at_of_ne s v w hw.ne hv hr]
    exact hnbr w hw
  exact .insertion
    { oldProfile := t
      newProfile := s
      u := u
      huv := huv
      hins := { old_zero := htv, new_pos := by omega, eq_of_ne := ht }
      hnbr := htnbr
      sample := Or.inr rfl }

/-- Construct a common-neighbour normal form from the actual lower sample. -/
def sampledCommonOfLower {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v u : Vertex n) {m : ℤ}
    (hm : 2 ≤ m) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = m)
    (hsv : torusHeightAt s.1 v = m - 1) : SampledTwoPointFibre s v := by
  have h0 : v ≠ vertexMod n 0 := vertex_ne_origin_of_positive s (by omega)
  have hr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt s.1 w = torusHeightAt s.1 v + 1 := by
    intro w hw
    rw [hnbr w hw, hsv]
    omega
  let t := raisedByTwoNonnegativeTorusHeight s v h0 hr
  have htv : torusHeightAt t.1 v = m + 1 := by
    simp [t, hsv]
    omega
  have ht : ∀ w : Vertex n, w ≠ v → torusHeightAt t.1 w = torusHeightAt s.1 w := by
    intro w hw
    exact raisedByTwoNonnegativeTorusHeight_at_of_ne s v w hw h0 hr
  exact .common
    { lower := s
      upper := t
      m := m
      u := u
      hm := hm
      huv := huv
      hnbr := hnbr
      lower_v := hsv
      upper_v := htv
      upper_eq := ht
      sample := Or.inl rfl }

/-- Construct a common-neighbour normal form from the actual upper sample. -/
def sampledCommonOfUpper {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v u : Vertex n) {m : ℤ}
    (hm : 2 ≤ m) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = m)
    (hsv : torusHeightAt s.1 v = m + 1) : SampledTwoPointFibre s v := by
  have hv : 2 ≤ torusHeightAt s.1 v := by omega
  have hr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt s.1 w = torusHeightAt s.1 v - 1 := by
    intro w hw
    rw [hnbr w hw, hsv]
    omega
  let t := loweredNonnegativeTorusHeight s v hv hr
  have htv : torusHeightAt t.1 v = m - 1 := by
    simp [t, hsv]
    omega
  have ht : ∀ w : Vertex n, w ≠ v → torusHeightAt s.1 w = torusHeightAt t.1 w := by
    intro w hw
    symm
    exact loweredNonnegativeTorusHeight_at_of_ne s v w hw hv hr
  have htnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt t.1 w = m := by
    intro w hw
    rw [loweredNonnegativeTorusHeight_at_of_ne s v w hw.ne hv hr]
    exact hnbr w hw
  exact .common
    { lower := t
      upper := s
      m := m
      u := u
      hm := hm
      huv := huv
      hnbr := htnbr
      lower_v := htv
      upper_v := hsv
      upper_eq := ht
      sample := Or.inr rfl }

/-- The three deterministic local geometries outside the two-point normal
form.  The origin case is a normalization degeneracy, not an extra heat-bath
law. -/
inductive SampledDeterministicGeometry {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v : Vertex n) : Type
  | unequalNeighbours (u w : Vertex n) (huv : (torusGraph n).Adj u v)
      (hwv : (torusGraph n).Adj w v)
      (hne : torusHeightAt s.1 u ≠ torusHeightAt s.1 w) :
      SampledDeterministicGeometry s v
  | commonZero (u : Vertex n) (huv : (torusGraph n).Adj u v)
      (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0) :
      SampledDeterministicGeometry s v
  | pinnedOrigin (h0 : v = vertexMod n 0) : SampledDeterministicGeometry s v

namespace SampledDeterministicGeometry

variable {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}

/-- Every exceptional geometry really is a singleton actual fibre. -/
theorem mem_iff (G : SampledDeterministicGeometry s v)
    (ζ : NonnegativeTorusHeight n) :
    AdaptedSameOutside v s ζ ↔ ζ = s := by
  cases G with
  | unequalNeighbours u w huv hwv hne =>
      have hc := agree_off_iff_eq_of_neighbour_ne huv hwv hne ζ
      constructor
      · intro h
        apply hc.mp
        intro z hz
        exact (h z hz).symm
      · rintro rfl
        exact fun _ _ => rfl
  | commonZero u huv hnbr =>
      have hc := agree_off_iff_eq_of_commonNeighbours_eq_zero hnbr huv (ζ := ζ)
      constructor
      · intro h
        apply hc.mp
        intro z hz
        exact (h z hz).symm
      · rintro rfl
        exact fun _ _ => rfl
  | pinnedOrigin h0 =>
      have hz (a : NonnegativeTorusHeight n) : torusHeightAt a.1 v = 0 := by
        rw [h0, torusHeightAt_vertexMod]
        exact a.1.1.2.1
      constructor
      · intro h
        apply nonnegativeProfile_ext_of_eq_at v ((hz ζ).trans (hz s).symm)
        intro w hw
        exact (h w hw).symm
      · rintro rfl
        exact fun _ _ => rfl

/-- Exact singleton raw heat-bath kernel at the supported sample. -/
theorem kernel (G : SampledDeterministicGeometry s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) s ζ =
      if ζ = s then (1 : ℝ) else 0 := by
  exact fiberKernel_eq_singleton (adaptedRawWeight D) (AdaptedSameOutside v) s
    (ne_of_gt ((adaptedRawWeight_pos_iff D s).mpr hsD)) G.mem_iff ζ

end SampledDeterministicGeometry

/-- A deterministic singleton cannot also satisfy the two-point normal form. -/
theorem no_sampledTwoPointFibre_of_singleton {n : ℕ} [NeZero n]
    {s : NonnegativeTorusHeight n} {v : Vertex n}
    (hsingle : ∀ ζ, AdaptedSameOutside v s ζ ↔ ζ = s)
    (F : SampledTwoPointFibre s v) : False := by
  have hl : F.lowerCandidate = s := (hsingle _).mp F.lowerOutside
  have hu : F.upperCandidate = s := (hsingle _).mp F.upperOutside
  exact F.lowerCandidate_ne_upperCandidate (hl.trans hu.symm)

/-- A complete actual sampled local normal form. -/
inductive SampledLocalFibre {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v : Vertex n) : Type
  | twoPoint (F : SampledTwoPointFibre s v) : SampledLocalFibre s v
  | deterministic (G : SampledDeterministicGeometry s v) : SampledLocalFibre s v

namespace SampledLocalFibre

variable {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}

/-- The common RHS of the exact raw kernel formula on either branch. -/
def kernelFormula (D : AdaptedBoundaryData n) (L : SampledLocalFibre s v)
    (ζ : NonnegativeTorusHeight n) : ℝ :=
  match L with
  | .twoPoint F => if ζ = F.lowerCandidate then F.lowerMass D
      else if ζ = F.upperCandidate then 1 - F.lowerMass D else 0
  | .deterministic _ => if ζ = s then 1 else 0

/-- Every extracted branch gives the literal raw heat-bath kernel at the
original supported sample, with no canonical exterior substitution. -/
theorem kernel (L : SampledLocalFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) s ζ = L.kernelFormula D ζ := by
  cases L with
  | twoPoint F => exact F.kernel D hsD ζ
  | deterministic G => exact G.kernel D hsD ζ

/-- In the deterministic branch no `SampledTwoPointFibre` exists at the same
actual sample and centre. -/
theorem deterministic_not_twoPoint (G : SampledDeterministicGeometry s v) :
    SampledTwoPointFibre s v → False :=
  no_sampledTwoPointFibre_of_singleton G.mem_iff

end SampledLocalFibre

/-- Exhaustive extraction from an arbitrary profile at a centre with a
neighbour.  Deciding equality of neighbour values is classical; no finiteness
or admissibility premise is used in the geometric construction. -/
def classifySampledLocalFibre {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v u : Vertex n) (huv : (torusGraph n).Adj u v) :
    SampledLocalFibre s v := by
  classical
  by_cases h0 : v = vertexMod n 0
  · exact .deterministic (.pinnedOrigin h0)
  by_cases hne : ∃ a b : Vertex n, (torusGraph n).Adj a v ∧ (torusGraph n).Adj b v ∧
      torusHeightAt s.1 a ≠ torusHeightAt s.1 b
  · let a : Vertex n := Classical.choose hne
    have ha : ∃ b : Vertex n, (torusGraph n).Adj a v ∧ (torusGraph n).Adj b v ∧
        torusHeightAt s.1 a ≠ torusHeightAt s.1 b := Classical.choose_spec hne
    let b : Vertex n := Classical.choose ha
    have hb := Classical.choose_spec ha
    exact .deterministic (.unequalNeighbours a b hb.1 hb.2.1 hb.2.2)
  let m : ℤ := torusHeightAt s.1 u
  have hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = m := by
    intro w hw
    by_contra hvalue
    exact hne ⟨u, w, huv, hw, fun huw => hvalue huw.symm⟩
  have hm0 : 0 ≤ m := by
    rw [← hnbr u huv]
    exact s.2 (planeRepresentative u)
  have hval : torusHeightAt s.1 v = m - 1 ∨ torusHeightAt s.1 v = m + 1 :=
    localValue_eq_sub_one_or_add_one hnbr huv (fun _ _ => rfl)
  by_cases hmz : m = 0
  · have hnbr0 : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0 := by
      intro w hw
      rw [hnbr w hw, hmz]
    exact .deterministic (.commonZero u huv hnbr0)
  by_cases hmo : m = 1
  · have hnbr1 : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 1 := by
      intro w hw
      rw [hnbr w hw, hmo]
    rw [hmo] at hval
    norm_num at hval
    by_cases hsv : torusHeightAt s.1 v = 0
    · exact .twoPoint (sampledInsertionOfLower s v u h0 huv hnbr1 hsv)
    · have hsv2 : torusHeightAt s.1 v = 2 := hval.resolve_left hsv
      exact .twoPoint (sampledInsertionOfUpper s v u huv hnbr1 hsv2)
  have hm : 2 ≤ m := by omega
  by_cases hsv : torusHeightAt s.1 v = m - 1
  · exact .twoPoint (sampledCommonOfLower s v u hm huv hnbr hsv)
  · have hsv2 : torusHeightAt s.1 v = m + 1 := hval.resolve_left hsv
    exact .twoPoint (sampledCommonOfUpper s v u hm huv hnbr hsv2)

/-- Literal supported-profile interface.  The sampled point, centre,
neighbour data, exterior values and admissibility proof are all retained. -/
def classifyAdaptedSampledLocalFibre {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    (s : AdaptedProfile n D) (v u : Vertex n) (huv : (torusGraph n).Adj u v) :
    SampledLocalFibre s.1 v :=
  classifySampledLocalFibre s.1 v u huv

/-- Supported coverage in kernel form: the arbitrary adapted sample has the
exact kernel of its extracted branch. -/
theorem classifyAdaptedSampledLocalFibre_kernel {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (s : AdaptedProfile n D)
    (v u : Vertex n) (huv : (torusGraph n).Adj u v) (ζ : NonnegativeTorusHeight n) :
    fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) s.1 ζ =
      (classifyAdaptedSampledLocalFibre D s v u huv).kernelFormula D ζ := by
  exact (classifyAdaptedSampledLocalFibre D s v u huv).kernel D s.2 ζ

/-- A supplied insertion/common geometry is also recovered without changing
its two candidate profiles.  This is the direct bridge to the existing
assembly: packing is not recanonicalization. -/
def SampledTwoPointFibre.toLocal {n : ℕ} [NeZero n]
    {s : NonnegativeTorusHeight n} {v : Vertex n} (F : SampledTwoPointFibre s v) :
    SampledLocalFibre s v :=
  .twoPoint F

end
end SquareIce.TorusLimit
