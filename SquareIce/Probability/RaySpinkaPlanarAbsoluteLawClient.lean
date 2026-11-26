import SquareIce.Probability.RaySpinkaPlanarAbsoluteLaw

/-!
# A connected planar multicluster client

The nine-point horizontal path has absolute profile
`2,1,0,1,2,1,0,1,2`.  Thus its positive support has three components.
The first vertex is positively wired to `2`; every other absolute value is
fixed by symmetric boundary data.  The full `Hom` type is finite via an exact
Boolean sign-code injection.  The general fibre theorem therefore sees an
actual source boundary condition, not a torus model or an ad hoc finite PMF.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce SquareIce.RaySpinka

namespace SquareIce.RaySpinkaPlanarAbsolute.Client

open SquareIce.RaySpinkaGeneralHeight
open SquareIce.RaySpinkaPlanarAbsolute

local instance coloringAdjacentDecidable (v w : ℤ × ℤ) :
    Decidable (ColoringAdjacent v w) := by
  unfold ColoringAdjacent east north
  infer_instance

local instance evenVertexDecidable (v : ℤ × ℤ) : Decidable (EvenVertex v) := by
  unfold EvenVertex
  infer_instance

/-- A connected nine-vertex path in the square lattice. -/
def vertices : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)}

/-- The absolute profile `2,1,0,1,2,1,0,1,2` on this path. -/
def profileValue (v : vertices) : ℤ := |v.1.1 % 4 - 2|

/-- The profile has unit jumps and the source parity. -/
def baseProfile : PlanarHeight vertices where
  value := profileValue
  unit := by
    unfold IsHeightOn
    decide
  parity := by
    unfold StandardParityOn
    decide

/-- The nonnegative absolute profile. -/
def profile : PlanarProfile vertices := ⟨baseProfile, by decide⟩

/-- The positively wired first vertex. -/
def zero : vertices := ⟨(0, 0), by decide⟩

/-- Mixed positive/symmetric boundary data pinning every absolute value. -/
def boundary : AdaptedBoundary vertices where
  κ v := if v = zero then {2} else {z | |z| = profileValue v}
  Bpos := {zero}
  Bsym := {v | v ≠ zero}
  disjoint := by
    rw [Set.disjoint_left]
    intro v hv hne
    exact hne hv
  positive := by
    intro v hv z hz
    have hvz : v = zero := hv
    subst v
    change z ∈ Set.Ici 0
    change z ∈ ({2} : Set ℤ) at hz
    simp only [Set.mem_singleton_iff] at hz
    simp [hz]
  symmetric := by
    intro v hv
    have hvz : v ≠ zero := hv
    simp only [hvz, ↓reduceIte]
    ext z
    simp only [Set.mem_neg, Set.mem_ofPred_eq, abs_neg]

/-- The selected profile satisfies the mixed boundary data. -/
def adaptedProfile : AdaptedProfile boundary := by
  refine ⟨profile, ?_⟩
  intro v hv
  by_cases hvz : v = zero
  · subst v
    change profileValue zero ∈ ({2} : Set ℤ)
    decide
  · simp only [boundary, hvz, ↓reduceIte]
    exact abs_of_nonneg (profile.2 v)

/-- Every vertex is in the constrained boundary. -/
lemma mem_boundary (v : vertices) : v ∈ boundary.boundary := by
  by_cases hvz : v = zero
  · exact Or.inl (by simpa [boundary] using hvz)
  · exact Or.inr hvz

lemma κ_of_ne_zero {v : vertices} (hv : v ≠ zero) :
    boundary.κ v = {z | |z| = profileValue v} := by
  simp [boundary, hv]

@[simp] lemma κ_zero : boundary.κ zero = {2} := by
  simp [boundary]

/-- An adapted height has the prescribed absolute value at every vertex. -/
lemma abs_value_of_hom (h : AdaptedHom boundary) (v : vertices) :
    |h.1.value v| = profileValue v := by
  have hv := h.2 v (mem_boundary v)
  by_cases hvz : v = zero
  · subst v
    have hnonneg := adaptedHom_nonneg h zero (by exact Set.mem_singleton zero)
    have hv' := hv
    simp only [κ_zero, Set.mem_singleton_iff] at hv'
    rw [abs_of_nonneg hnonneg, hv']
    decide
  · rw [κ_of_ne_zero hvz] at hv
    exact hv

/-- Boolean codes distinguish all adapted signed configurations. -/
def signCode (h : AdaptedHom boundary) : vertices → Bool :=
  fun v => decide (0 < h.1.value v)

lemma signCode_injective : Function.Injective signCode := by
  intro h k hcode
  apply Subtype.ext
  apply PlanarHeight.ext
  funext v
  have hc : decide (0 < h.1.value v) = decide (0 < k.1.value v) :=
    congrFun hcode v
  have hciff : (0 < h.1.value v) ↔ (0 < k.1.value v) :=
    (decide_eq_decide).mp hc
  have hh := abs_value_of_hom h v
  have hk := abs_value_of_hom k v
  by_cases hp : 0 < h.1.value v
  · have hq : 0 < k.1.value v := hciff.mp hp
    rw [abs_of_pos hp] at hh
    rw [abs_of_pos hq] at hk
    omega
  · have hp' : h.1.value v ≤ 0 := le_of_not_gt hp
    have hq : ¬0 < k.1.value v := fun hq => hp (hciff.mpr hq)
    have hq' : k.1.value v ≤ 0 := le_of_not_gt hq
    rw [abs_of_nonpos hp'] at hh
    rw [abs_of_nonpos hq'] at hk
    omega

/-- This concrete `Hom` space is finite, proved rather than assumed. -/
noncomputable instance homFinite : Finite (AdaptedHom boundary) :=
  Finite.of_injective signCode signCode_injective

/-- A distinguished adapted lift supplies nonemptiness of the source law. -/
noncomputable def someHom : AdaptedHom boundary :=
  let h := (adaptedFiberWiredEquiv boundary adaptedProfile).symm
    (wiredFiberOfSign profile boundary.Bpos (fun _ => true))
  h.1

noncomputable instance homNonempty : Nonempty (AdaptedHom boundary) := ⟨someHom⟩

/-- The source probability formula, instantiated at the explicit profile. -/
theorem absoluteLaw_at_profile : absoluteProfileLaw boundary adaptedProfile =
    (adaptedProfileWeight adaptedProfile : ℝ≥0∞) /
      (Fintype.card (AdaptedHom boundary) : ℝ≥0∞) := by
  exact absoluteProfileLaw_apply boundary adaptedProfile

/-- The real probability formula has the same actual denominator. -/
theorem absoluteLaw_at_profile_toReal :
    (absoluteProfileLaw boundary adaptedProfile).toReal =
      (adaptedProfileWeight adaptedProfile : ℝ) /
        (Fintype.card (AdaptedHom boundary) : ℝ) := by
  exact absoluteProfileLaw_apply_toReal boundary adaptedProfile

/-- The signed partition function is the sum of all component weights. -/
theorem partition_function : Fintype.card (AdaptedHom boundary) =
    ∑ ξ : AdaptedProfile boundary, adaptedProfileWeight ξ := by
  exact card_adaptedHom boundary

end SquareIce.RaySpinkaPlanarAbsolute.Client
