import SquareIce.TorusLimit.AdaptedAbsoluteBoundary
import SquareIce.TorusLimit.AbsoluteProfileGlobalFKG
import SquareIce.TorusLimit.FiniteMonotoneFKG

/-!
# Fixed-data FKG for adapted finite-torus absolute profiles

For each fixed `D : AdaptedBoundaryData n`, the compatible exterior absolute
profiles form a distributive sublattice: every `D.κ v` is an extended-integer
interval, hence is preserved by pointwise `min` and `max`.  The literal
`2^k` weights therefore satisfy the same Holley inequality as the strict
positive-wiring model.  No comparison between different boundary data is
claimed.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume

noncomputable section

local instance adaptedAbsoluteProfileFKGPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 800000

/-- The literal adapted interval constraints define a sublattice of
nonnegative torus heights.  In particular, upper bounds on both `Bpos` and
`Bsym` are retained at both lattice operations. -/
def adaptedProfileSublattice {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) : Sublattice (NonnegativeTorusHeight n) where
  carrier := {ξ | AbsoluteAdaptedCondition D ξ}
  supClosed' := by
    intro ξ hξ η hη v hv
    rw [torusHeightAt_sup_nonneg]
    have hξv := hξ v hv
    have hηv := hη v hv
    change D.lower v ≤ (max (torusHeightAt ξ.1 v) (torusHeightAt η.1 v) : EInt) ∧
      (max (torusHeightAt ξ.1 v) (torusHeightAt η.1 v) : EInt) ≤ D.upper v
    change D.lower v ≤ (torusHeightAt ξ.1 v : EInt) ∧
      (torusHeightAt ξ.1 v : EInt) ≤ D.upper v at hξv
    change D.lower v ≤ (torusHeightAt η.1 v : EInt) ∧
      (torusHeightAt η.1 v : EInt) ≤ D.upper v at hηv
    exact ⟨hξv.1.trans (le_max_left _ _), max_le hξv.2 hηv.2⟩
  infClosed' := by
    intro ξ hξ η hη v hv
    rw [torusHeightAt_inf_nonneg]
    have hξv := hξ v hv
    have hηv := hη v hv
    change D.lower v ≤ (min (torusHeightAt ξ.1 v) (torusHeightAt η.1 v) : EInt) ∧
      (min (torusHeightAt ξ.1 v) (torusHeightAt η.1 v) : EInt) ≤ D.upper v
    change D.lower v ≤ (torusHeightAt ξ.1 v : EInt) ∧
      (torusHeightAt ξ.1 v : EInt) ≤ D.upper v at hξv
    change D.lower v ≤ (torusHeightAt η.1 v : EInt) ∧
      (torusHeightAt η.1 v : EInt) ≤ D.upper v at hηv
    exact ⟨le_min hξv.1 hηv.1, (min_le_left _ _).trans hξv.2⟩

/-- The compatible adapted profiles inherit the pointwise distributive
lattice operations from `NonnegativeTorusHeight`. -/
noncomputable instance adaptedProfileDistribLattice {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) : DistribLattice (AdaptedProfile n D) :=
  inferInstanceAs (DistribLattice ↥(adaptedProfileSublattice D))

@[simp] lemma adaptedProfile_sup_apply {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} (ξ η : AdaptedProfile n D) (v : Vertex n) :
    torusHeightAt (ξ ⊔ η).1.1 v =
      max (torusHeightAt ξ.1.1 v) (torusHeightAt η.1.1 v) := rfl

@[simp] lemma adaptedProfile_inf_apply {n : ℕ} [NeZero n]
    {D : AdaptedBoundaryData n} (ξ η : AdaptedProfile n D) (v : Vertex n) :
    torusHeightAt (ξ ⊓ η).1.1 v =
      min (torusHeightAt ξ.1.1 v) (torusHeightAt η.1.1 v) := rfl

/-- Exact Holley inequality for the literal adapted `2^k` weights. -/
theorem adaptedProfileWeight_holley {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (ξ η : AdaptedProfile n D) :
    adaptedProfileWeight ξ * adaptedProfileWeight η ≤
      adaptedProfileWeight (ξ ⊓ η) * adaptedProfileWeight (ξ ⊔ η) := by
  have hfree := card_freeComponent_add_le_inf_sup ξ.1 η.1 D.Bpos
  unfold adaptedProfileWeight
  rw [← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) hfree

/-- Unnormalized FKG for the actual adapted absolute-profile weight. -/
theorem adaptedProfile_weighted_fkg {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (F G : AdaptedProfile n D → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    (∑ ξ, adaptedProfileWeight ξ * F ξ) *
        (∑ ξ, adaptedProfileWeight ξ * G ξ) ≤
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) *
        ∑ ξ, adaptedProfileWeight ξ * (F ξ * G ξ) :=
  fkg F G adaptedProfileWeight (fun ξ => (adaptedProfileWeight_pos ξ).le)
    hF₀ hG₀ hF hG (adaptedProfileWeight_holley D)

/-- Normalized FKG for the exact adapted exterior-profile law. -/
theorem adaptedProfile_normalized_fkg {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (F G : AdaptedProfile n D → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    ((∑ ξ, adaptedProfileWeight ξ * F ξ) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) *
      ((∑ ξ, adaptedProfileWeight ξ * G ξ) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) ≤
    (∑ ξ, adaptedProfileWeight ξ * (F ξ * G ξ)) /
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) := by
  let Z : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ
  let A : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ
  let C : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * G ξ
  let E : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * (F ξ * G ξ)
  have hZ : 0 < Z := adaptedProfileWeight_sum_pos n D
  have h : A * C ≤ Z * E := adaptedProfile_weighted_fkg D F G hF₀ hG₀ hF hG
  change (A / Z) * (C / Z) ≤ E / Z
  rw [div_mul_div_comm]
  refine (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2 ?_
  calc
    (A * C) * Z ≤ (Z * E) * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = E * (Z * Z) := by ring

/-- FKG for all nonnegative increasing absolute-height observables under the
actual uniform law on compatible zero-winding environments. -/
theorem adaptedZeroWinding_abs_fkg_integral {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    (F G : NonnegativeTorusHeight n → ℝ)
    (hF₀ : 0 ≤ F) (hG₀ : 0 ≤ G) (hF : Monotone F) (hG : Monotone G) :
    (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D) *
      (∫ ω, G (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D) ≤
    ∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) *
      G (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D := by
  letI : Nonempty (AdaptedHeight n D) :=
    (zeroWindingAdaptedEquiv n D).nonempty_congr.mp inferInstance
  letI : Nonempty (AdaptedProfile n D) :=
    (nonempty_adaptedHeight_iff n D).mp inferInstance
  rw [integral_adaptedZeroWinding_abs n D F,
    integral_adaptedZeroWinding_abs n D G,
    integral_adaptedZeroWinding_abs n D (fun ξ => F ξ * G ξ)]
  exact adaptedProfile_normalized_fkg D
    (fun ξ => F ξ.1) (fun ξ => G ξ.1) (fun ξ => hF₀ ξ.1) (fun ξ => hG₀ ξ.1)
    (fun _ _ hξη => hF hξη) (fun _ _ hξη => hG hξη)

/-- Arbitrary real increasing observables are covered too: on the finite
profile space, adding large constants reduces to the nonnegative form, and
all shift terms cancel. -/
theorem adaptedProfile_weighted_fkg_of_monotone {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (F G : AdaptedProfile n D → ℝ)
    (hF : Monotone F) (hG : Monotone G) :
    (∑ ξ, adaptedProfileWeight ξ * F ξ) *
        (∑ ξ, adaptedProfileWeight ξ * G ξ) ≤
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) *
        ∑ ξ, adaptedProfileWeight ξ * (F ξ * G ξ) :=
  weighted_fkg_of_monotone_of_nonneg_version adaptedProfileWeight
    (fun K L hK₀ hL₀ hK hL => adaptedProfile_weighted_fkg D K L hK₀ hL₀ hK hL)
    F G hF hG

/-- Normalized fixed-data FKG for arbitrary real increasing observables. -/
theorem adaptedProfile_normalized_fkg_of_monotone {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (F G : AdaptedProfile n D → ℝ) (hF : Monotone F) (hG : Monotone G) :
    ((∑ ξ, adaptedProfileWeight ξ * F ξ) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) *
      ((∑ ξ, adaptedProfileWeight ξ * G ξ) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ)) ≤
    (∑ ξ, adaptedProfileWeight ξ * (F ξ * G ξ)) /
      (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) := by
  let Z : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ
  let A : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ
  let C : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * G ξ
  let E : ℝ := ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * (F ξ * G ξ)
  have hZ : 0 < Z := adaptedProfileWeight_sum_pos n D
  have h : A * C ≤ Z * E := adaptedProfile_weighted_fkg_of_monotone D F G hF hG
  change (A / Z) * (C / Z) ≤ E / Z
  rw [div_mul_div_comm]
  refine (div_le_div_iff₀ (mul_pos hZ hZ) hZ).2 ?_
  calc
    (A * C) * Z ≤ (Z * E) * Z := mul_le_mul_of_nonneg_right h hZ.le
    _ = E * (Z * Z) := by ring

/-- Source-strength fixed-data FKG: all real increasing absolute-height
observables, with no extra nonnegativity assumption. -/
theorem adaptedZeroWinding_abs_fkg_integral_of_monotone {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    (F G : NonnegativeTorusHeight n → ℝ) (hF : Monotone F) (hG : Monotone G) :
    (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D) *
      (∫ ω, G (adaptedEnvironmentAbsoluteHeight ω)
        ∂adaptedZeroWindingMeasure n D) ≤
    ∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) *
      G (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D := by
  letI : Nonempty (AdaptedHeight n D) :=
    (zeroWindingAdaptedEquiv n D).nonempty_congr.mp inferInstance
  letI : Nonempty (AdaptedProfile n D) :=
    (nonempty_adaptedHeight_iff n D).mp inferInstance
  rw [integral_adaptedZeroWinding_abs n D F,
    integral_adaptedZeroWinding_abs n D G,
    integral_adaptedZeroWinding_abs n D (fun ξ => F ξ * G ξ)]
  exact adaptedProfile_normalized_fkg_of_monotone D
    (fun ξ => F ξ.1) (fun ξ => G ξ.1)
    (fun _ _ hξη => hF hξη) (fun _ _ hξη => hG hξη)

end
end SquareIce.TorusLimit
