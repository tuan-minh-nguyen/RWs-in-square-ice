import SquareIce.TorusLimit.AdaptedProfileNeighbourOneLocalCBC
import SquareIce.TorusLimit.AdaptedProfileHeatBathConvergence

/-!
# Ordered updates from adapted local fibre couplings

Two technical steps are made explicit here. Ordered pairs use a supplied
local ordered coupling; unordered pairs use the exact product coupling. For a
single adapted boundary condition, the normalized positive law on the adapted
subtype has literally the same fibre kernel as the common-ambient raw law.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

/- The canonical AdaptedProfileSameOutside and its equivalences are reused from AdaptedProfileHeatBathConvergence. -/

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedProfileOrderedUpdatePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

lemma fiberKernel_nonneg_of_weight_nonneg {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} {outside : Ω → Ω → Prop} (hw : ∀ x, 0 ≤ w x) (x y : Ω) :
    0 ≤ fiberKernel w outside x y := by
  unfold fiberKernel
  apply div_nonneg
  · unfold fiberWeight
    split_ifs
    · exact hw y
    · exact le_rfl
  · apply Finset.sum_nonneg
    intro z _
    unfold fiberWeight
    split_ifs
    · exact hw z
    · exact le_rfl

/-- Complete local ordered couplings to an `OrderedCoupledUpdate`. No choice
of ordered coupling is made on unordered source pairs: the actual product of
the two heat-bath kernels supplies their normalized margins. -/
def OrderedCoupledUpdate.of_local {Ω : Type*} [Fintype Ω] [LE Ω]
    (μ ν : PositiveFiniteLaw Ω) (outside : Ω → Ω → Prop)
    (hrefl : ∀ x, outside x x)
    (C : ∀ p : Ω × Ω, p.1 ≤ p.2 →
      LocalOrderedFiberCoupling μ.weight ν.weight outside outside p.1 p.2) :
    OrderedCoupledUpdate μ ν outside where
  weight p q := if h : p.1 ≤ p.2 then (C p h).weight q else
    fiberKernel μ.weight outside p.1 q.1 * fiberKernel ν.weight outside p.2 q.2
  nonneg p q := by
    by_cases hp : p.1 ≤ p.2
    · rw [dif_pos hp]
      exact (C p hp).nonneg q
    · rw [dif_neg hp]
      exact mul_nonneg
        (fiberKernel_nonneg_of_weight_nonneg (fun x => (μ.weight_pos x).le) _ _)
        (fiberKernel_nonneg_of_weight_nonneg (fun x => (ν.weight_pos x).le) _ _)
  sum_weight p := by
    by_cases hp : p.1 ≤ p.2
    · simp only [dif_pos hp]
      exact (C p hp).sum_weight
    · simp only [dif_neg hp, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [sum_fiberKernel ν hrefl]
      simpa only [mul_one] using sum_fiberKernel μ hrefl p.1
  fst_margin p x := by
    by_cases hp : p.1 ≤ p.2
    · simp only [dif_pos hp]
      exact (C p hp).fst_margin x
    · simp only [dif_neg hp]
      simp_rw [← Finset.mul_sum]
      rw [sum_fiberKernel ν hrefl, mul_one]
  snd_margin p y := by
    by_cases hp : p.1 ≤ p.2
    · simp only [dif_pos hp]
      exact (C p hp).snd_margin y
    · simp only [dif_neg hp]
      simp_rw [← Finset.sum_mul]
      rw [sum_fiberKernel μ hrefl, one_mul]
  ordered p q hp hq := by
    rw [dif_pos hp] at hq
    exact (C p hp).ordered q hq

/-- Normalization of the exact adapted subtype weight. -/
def adaptedProfileNormalization {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) : ℝ :=
  ∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ

lemma adaptedProfileNormalization_pos {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)] :
    0 < adaptedProfileNormalization D := by
  exact adaptedProfileWeight_sum_pos n D

/-- The actual normalized adapted law as a positive finite law. -/
def adaptedProfilePositiveLaw {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] : PositiveFiniteLaw (AdaptedProfile n D) where
  weight ξ := adaptedProfileWeight ξ / adaptedProfileNormalization D
  weight_pos ξ := div_pos (adaptedProfileWeight_pos ξ) (adaptedProfileNormalization_pos D)
  sum_weight := by
    change (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ /
      adaptedProfileNormalization D) = 1
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (adaptedProfileNormalization_pos D))

/-- The raw ambient fibre normalization is the adapted-subtype sum. -/
lemma adaptedRaw_fiberNorm_eq_subtype {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (v : Vertex n) (ξ : AdaptedProfile n D) :
    fiberNorm (adaptedRawWeight D) (AdaptedSameOutside v) ξ.1 =
      ∑ η : AdaptedProfile n D,
        if AdaptedProfileSameOutside D v ξ η then adaptedProfileWeight η else 0 := by
  have h := sum_adaptedRawWeight D
    (fun ζ => if AdaptedSameOutside v ξ.1 ζ then (1 : ℝ) else 0)
  convert h using 1 <;>
    simp only [fiberNorm, fiberWeight, AdaptedProfileSameOutside, mul_ite,
      mul_one, mul_zero]
  apply Finset.sum_congr
  · ext ζ
    simp
  · intro ζ _
    rfl

/-- Exact equality of the normalized adapted-subtype kernel and the common
ambient raw kernel at any adapted source. -/
theorem adaptedProfilePositiveLaw_fiberKernel {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (v : Vertex n) (ξ η : AdaptedProfile n D) :
    fiberKernel (adaptedProfilePositiveLaw D).weight (AdaptedProfileSameOutside D v) ξ η =
      fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ.1 η.1 := by
  change fiberKernel (fun ζ : AdaptedProfile n D => adaptedProfileWeight ζ /
    adaptedProfileNormalization D) (AdaptedProfileSameOutside D v) ξ η = _
  rw [fiberKernel_div_const adaptedProfileWeight (AdaptedProfileSameOutside D v)
    (adaptedProfileNormalization D) (ne_of_gt (adaptedProfileNormalization_pos D)) ξ η]
  unfold fiberKernel fiberNorm fiberWeight
  rw [← adaptedRaw_fiberNorm_eq_subtype D v ξ]
  rw [adaptedRawWeight_toSubtype D η]
  rfl


/-- Summing a function zero off adapted profiles is the same on the adapted
subtype and the common ambient type. -/
theorem sum_adaptedProfile_of_eq_zero {n : ℕ} [NeZero n]
    (D : AdaptedBoundaryData n) (F : NonnegativeTorusHeight n → ℝ)
    (hF : ∀ ξ, ¬ AbsoluteAdaptedCondition D ξ → F ξ = 0) :
    (∑ ξ : AdaptedProfile n D, F ξ.1) = ∑ ξ : NonnegativeTorusHeight n, F ξ := by
  classical
  let P : NonnegativeTorusHeight n → Prop := fun ξ => AbsoluteAdaptedCondition D ξ
  letI : Fintype (Subtype P) := adaptedProfileFintype n D
  have hsub := Finset.sum_subtype (p := P) (F := adaptedProfileFintype n D)
    (Finset.univ.filter P) (fun ξ => by simp only [Finset.mem_filter,
      Finset.mem_univ, true_and, P]) F
  change (∑ ξ : Subtype P, F ξ.1) = ∑ ξ : NonnegativeTorusHeight n, F ξ
  rw [← hsub, Finset.sum_filter]
  symm
  apply Finset.sum_congr rfl
  intro ξ _
  by_cases hξ : P ξ
  · simp [P, hξ]
  · have hz := hF ξ hξ
    simp [P, hξ, hz]

/-- A raw coupled row above a forbidden ambient profile vanishes. -/
lemma LocalOrderedFiberCoupling.weight_eq_zero_of_left
    {n : ℕ} [NeZero n]
    {outside : NonnegativeTorusHeight n → NonnegativeTorusHeight n → Prop}
    {x y : NonnegativeTorusHeight n} (D : AdaptedBoundaryData n)
    (C : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D)
      outside outside x y)
    {z : NonnegativeTorusHeight n} (hz : ¬ AbsoluteAdaptedCondition D z)
    (t : NonnegativeTorusHeight n) : C.weight (z, t) = 0 := by
  have hk : fiberKernel (adaptedRawWeight D) outside x z = 0 := by
    unfold fiberKernel fiberWeight
    rw [(adaptedRawWeight_eq_zero_iff D z).mpr hz]
    simp
  have hs : (∑ u, C.weight (z, u)) = 0 := (C.fst_margin z).trans hk
  have hle : C.weight (z, t) ≤ ∑ u, C.weight (z, u) :=
    Finset.single_le_sum (fun u _ => C.nonneg (z, u)) (Finset.mem_univ t)
  rw [hs] at hle
  exact le_antisymm hle (C.nonneg (z, t))

/-- A raw coupled column below a forbidden ambient profile vanishes. -/
lemma LocalOrderedFiberCoupling.weight_eq_zero_of_right
    {n : ℕ} [NeZero n]
    {outside : NonnegativeTorusHeight n → NonnegativeTorusHeight n → Prop}
    {x y : NonnegativeTorusHeight n} (D : AdaptedBoundaryData n)
    (C : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D)
      outside outside x y)
    {z : NonnegativeTorusHeight n} (hz : ¬ AbsoluteAdaptedCondition D z)
    (s : NonnegativeTorusHeight n) : C.weight (s, z) = 0 := by
  have hk : fiberKernel (adaptedRawWeight D) outside y z = 0 := by
    unfold fiberKernel fiberWeight
    rw [(adaptedRawWeight_eq_zero_iff D z).mpr hz]
    simp
  have hs : (∑ u, C.weight (u, z)) = 0 := (C.snd_margin z).trans hk
  have hle : C.weight (s, z) ≤ ∑ u, C.weight (u, z) :=
    Finset.single_le_sum (fun u _ => C.nonneg (u, z)) (Finset.mem_univ s)
  rw [hs] at hle
  exact le_antisymm hle (C.nonneg (s, z))

/-- Restrict a same-boundary raw local coupling to the actual normalized
adapted subtype law. The weight is unchanged pointwise on adapted pairs. -/
def LocalOrderedFiberCoupling.toAdaptedProfile
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (v : Vertex n) {ξ ρ : AdaptedProfile n D}
    (C : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D)
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ.1 ρ.1) :
    LocalOrderedFiberCoupling (adaptedProfilePositiveLaw D).weight
      (adaptedProfilePositiveLaw D).weight
      (AdaptedProfileSameOutside D v) (AdaptedProfileSameOutside D v) ξ ρ := by
  have hfst : ∀ z : AdaptedProfile n D,
      (∑ t : AdaptedProfile n D, C.weight (z.1, t.1)) =
        fiberKernel (adaptedProfilePositiveLaw D).weight
          (AdaptedProfileSameOutside D v) ξ z := by
    intro z
    calc
      (∑ t : AdaptedProfile n D, C.weight (z.1, t.1)) =
          ∑ t : NonnegativeTorusHeight n, C.weight (z.1, t) := by
        exact sum_adaptedProfile_of_eq_zero D (fun t => C.weight (z.1, t))
          (fun t ht => LocalOrderedFiberCoupling.weight_eq_zero_of_right D C ht z.1)
      _ = fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ξ.1 z.1 :=
        C.fst_margin z.1
      _ = fiberKernel (adaptedProfilePositiveLaw D).weight
          (AdaptedProfileSameOutside D v) ξ z :=
        (adaptedProfilePositiveLaw_fiberKernel D v ξ z).symm
  have hsnd : ∀ z : AdaptedProfile n D,
      (∑ s : AdaptedProfile n D, C.weight (s.1, z.1)) =
        fiberKernel (adaptedProfilePositiveLaw D).weight
          (AdaptedProfileSameOutside D v) ρ z := by
    intro z
    calc
      (∑ s : AdaptedProfile n D, C.weight (s.1, z.1)) =
          ∑ s : NonnegativeTorusHeight n, C.weight (s, z.1) := by
        exact sum_adaptedProfile_of_eq_zero D (fun s => C.weight (s, z.1))
          (fun s hs => LocalOrderedFiberCoupling.weight_eq_zero_of_left D C hs z.1)
      _ = fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) ρ.1 z.1 :=
        C.snd_margin z.1
      _ = fiberKernel (adaptedProfilePositiveLaw D).weight
          (AdaptedProfileSameOutside D v) ρ z :=
        (adaptedProfilePositiveLaw_fiberKernel D v ρ z).symm
  exact
    { weight := fun q => C.weight (q.1.1, q.2.1)
      nonneg := fun q => C.nonneg (q.1.1, q.2.1)
      sum_weight := by
        rw [Fintype.sum_prod_type]
        simp_rw [hfst]
        exact sum_fiberKernel (adaptedProfilePositiveLaw D)
          (AdaptedProfileSameOutside.refl D v) ξ
      fst_margin := hfst
      snd_margin := hsnd
      source_ordered := C.source_ordered
      ordered := by
        intro q hq
        exact C.ordered (q.1.1, q.2.1) hq }

/-- The actual `OrderedCoupledUpdate` for one adapted boundary condition,
given all its ordered raw local updates. The unordered product completion and
normalized subtype transport are proved above; no stationary comparison or
convergence is asserted. -/
def adaptedProfileOrderedUpdate_of_local
    {n : ℕ} [NeZero n] (D : AdaptedBoundaryData n) [Nonempty (AdaptedProfile n D)]
    (v : Vertex n)
    (C : ∀ p : AdaptedProfile n D × AdaptedProfile n D, p.1 ≤ p.2 →
      LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D)
        (AdaptedSameOutside v) (AdaptedSameOutside v) p.1.1 p.2.1) :
    OrderedCoupledUpdate (adaptedProfilePositiveLaw D) (adaptedProfilePositiveLaw D)
      (AdaptedProfileSameOutside D v) :=
  OrderedCoupledUpdate.of_local (adaptedProfilePositiveLaw D)
    (adaptedProfilePositiveLaw D) (AdaptedProfileSameOutside D v)
    (AdaptedProfileSameOutside.refl D v)
    (fun p hp => LocalOrderedFiberCoupling.toAdaptedProfile D v (C p hp))


end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.OrderedCoupledUpdate.of_local
#print axioms SquareIce.TorusLimit.adaptedProfilePositiveLaw
#print axioms SquareIce.TorusLimit.adaptedProfilePositiveLaw_fiberKernel
#print axioms SquareIce.TorusLimit.LocalOrderedFiberCoupling.toAdaptedProfile
#print axioms SquareIce.TorusLimit.adaptedProfileOrderedUpdate_of_local
