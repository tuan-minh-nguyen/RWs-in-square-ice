import SquareIce.Probability.RaySpinkaUnconditionedSignGroup

set_option warningAsError true

/-!
# Unconditioned joint sign cylinders on the genuine interior law

The integrated root reflection compares only complementary sign lists.  This
module lifts every admissible suffix reflection to the *whole* interior
carrier: depth-`n` survivors are reflected inside the appropriate stage
parent, and every shorter trace is fixed.  The resulting self-equivalences
preserve the complete nested-domain history and reverse the requested suffix
of actual signs.

Consequently, conditional on the full depth-`n` domain history (but with no
probabilistic conditioning or normalization in the statement), all prescribed
sign cylinders have the source's fair independent law under
`interiorUniformLaw`.  The only geometric premise is the already exposed
`StoppedHistoryGeometry`; no sign-law, positivity, independence, or tail
hypothesis is introduced.  This is a finite sign-resampling result, not a
proof of Proposition 4.1, of the stopped geometry, or of O1.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.UnconditionedSignIndependence

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.GenuineExplorationHistory
open SquareIce.RaySpinka.UnconditionedSignGroup
open LoopGeometry

noncomputable section

local instance unconditionedSignIndependencePropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- The number of genuinely realized transitions at the requested fuel. -/
def stageDepth (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (h : InteriorExtension γ a H) : ℕ :=
  (genuineEssentialTrace n (interiorRoot γ a H hH h)).length

/-- An actual sign on the full carrier, with a fallback used only outside the
realized list.  All probability statements below restrict to depth `n`. -/
def fullSignAt (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (h : InteriorExtension γ a H) (i : ℕ) : Bool :=
  (stageSigns γ a H hH n h).getD i false

/-- Products of arbitrary Boolean observables on the full carrier. -/
def fullRangeSignProduct (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (n k : ℕ) (F : ℕ → Bool → ℝ) (h : InteriorExtension γ a H) : ℝ :=
  ∏ i ∈ Finset.range k, F i (fullSignAt γ a H hH n h i)

/-- Restrict an observable to the exact depth-`n` event without normalizing
that event or removing any shorter trace from the sample space. -/
def depthWeighted (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (Q : InteriorExtension γ a H → ℝ) : InteriorExtension γ a H → ℝ :=
  fun h => if stageDepth γ a H hH n h = n then Q h else 0

/-- A suffix reflection defined on the entire interior carrier. -/
noncomputable def fullStageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) : InteriorExtension γ a H :=
  if hs : stageDepth γ a H hH n h = n then
    (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
      ⟨h, hs⟩).1
  else h

@[simp] lemma fullStageReflection_of_depth (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) (hs : stageDepth γ a H hH n h = n) :
    fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h =
      (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
        ⟨h, hs⟩).1 := by
  simp [fullStageReflection, hs]

@[simp] lemma fullStageReflection_of_not_depth (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) (hs : stageDepth γ a H hH n h ≠ n) :
    fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h = h := by
  simp [fullStageReflection, hs]

/-- The lifted reflection preserves the realized depth, including on traces
which terminate before the requested fuel. -/
theorem stageDepth_fullStageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) :
    stageDepth γ a H hH n
      (fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) =
        stageDepth γ a H hH n h := by
  by_cases hs : stageDepth γ a H hH n h = n
  · rw [fullStageReflection_of_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]
    exact (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
      ⟨h, hs⟩).2.trans hs.symm
  · rw [fullStageReflection_of_not_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]

/-- The lifted suffix reflection is an involution on the full carrier. -/
theorem fullStageReflection_involution (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) :
    fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix
      (fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) = h := by
  by_cases hs : stageDepth γ a H hH n h = n
  · let x : SurvivingExtension γ a H hH n := ⟨h, hs⟩
    have he := stageSurvivingReflection_involution
      γ a ha H hH n k hk hstrict hprefix hsuffix x
    calc
      fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix
          (fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) =
          fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix
            (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix x).1 := by
              rw [fullStageReflection_of_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]
      _ = (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix
            (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix x)).1 := by
              have hf := fullStageReflection_of_depth γ a ha H hH n k hk
                hstrict hprefix hsuffix (stageSurvivingReflection γ a ha H hH n k hk
                  hstrict hprefix hsuffix x).1
                (stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix x).2
              have heta : (⟨(stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix
                    hsuffix x).1, (stageSurvivingReflection γ a ha H hH n k hk hstrict
                    hprefix hsuffix x).2⟩ : SurvivingExtension γ a H hH n) =
                  stageSurvivingReflection γ a ha H hH n k hk hstrict hprefix hsuffix x := by
                apply Subtype.ext
                rfl
              rw [heta] at hf
              exact hf
      _ = h := congrArg Subtype.val he
  · rw [fullStageReflection_of_not_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs,
      fullStageReflection_of_not_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]

/-- The full-carrier suffix reflection as a self-equivalence. -/
noncomputable def fullStageReflectionEquiv (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k) :
    InteriorExtension γ a H ≃ InteriorExtension γ a H where
  toFun := fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix
  invFun := fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix
  left_inv := fullStageReflection_involution γ a ha H hH n k hk hstrict hprefix hsuffix
  right_inv := fullStageReflection_involution γ a ha H hH n k hk hstrict hprefix hsuffix

/-- The ordinary unconditioned uniform law is invariant under the lifted
suffix reflection, with no survival-law normalization in the statement. -/
theorem interiorUniformLaw_map_fullStageReflection (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)] :
    (interiorUniformLaw γ a H).map
      (fullStageReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix) =
        interiorUniformLaw γ a H := by
  classical
  apply PMF.ext
  intro b
  rw [PMF.map_apply, tsum_eq_single
    ((fullStageReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix).symm b)]
  · simp [interiorUniformLaw]
  · intro h hh
    have hne : b ≠ fullStageReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix h := by
      intro heq
      apply hh
      apply (fullStageReflectionEquiv γ a ha H hH n k hk hstrict hprefix hsuffix).injective
      simpa using heq.symm
    simp [hne]

/-- On a depth-`n` trace, suffix reflection fixes the complete nested-domain
history. -/
theorem stageHistory_fullStageReflection (B : Finset (ℤ × ℤ))
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (n k : ℕ) (hk : k ≤ n) (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) (hs : stageDepth γ a H hH n h = n) :
    stageHistory B γ a H hH n
      (fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) =
        stageHistory B γ a H hH n h := by
  rw [fullStageReflection_of_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]
  exact stageHistory_stageSurvivingReflection B γ a ha H hH n k hk
    hstrict hprefix hsuffix ⟨h, hs⟩

/-- On a depth-`n` trace, signs before the reflected suffix are fixed. -/
theorem fullSignAt_fullStageReflection_of_lt (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k ≤ n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) (hs : stageDepth γ a H hH n h = n)
    {i : ℕ} (hi : i < k) :
    fullSignAt γ a H hH n
      (fullStageReflection γ a ha H hH n k hk hstrict hprefix hsuffix h) i =
        fullSignAt γ a H hH n h i := by
  rw [fullStageReflection_of_depth γ a ha H hH n k hk hstrict hprefix hsuffix h hs]
  exact stageSignAt_stageReflection_of_lt γ a ha H hH n k hk
    hstrict hprefix hsuffix ⟨h, hs⟩ hi

/-- On a depth-`n` trace, the first sign in the reflected suffix is reversed. -/
theorem fullSignAt_fullStageReflection_self (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n k : ℕ) (hk : k < n)
    (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    (h : InteriorExtension γ a H) (hs : stageDepth γ a H hH n h = n) :
    fullSignAt γ a H hH n
      (fullStageReflection γ a ha H hH n k hk.le hstrict hprefix hsuffix h) k =
        !fullSignAt γ a H hH n h k := by
  rw [fullStageReflection_of_depth γ a ha H hH n k hk.le hstrict hprefix hsuffix h hs]
  exact stageSignAt_stageReflection_self γ a ha H hH n k hk
    hstrict hprefix hsuffix ⟨h, hs⟩

/-- Finite reflection pairing when the sign need reverse only on the support
of the invariant observable.  This accommodates terminal traces, which are
fixed and have weight zero in the subsequent application. -/
theorem expect_invariant_mul_sign_of_equiv_on_support {α : Type*}
    [Fintype α] [Nonempty α] (e : α ≃ α) (G : α → ℝ) (s : α → Bool)
    (hG : ∀ x, G (e x) = G x)
    (hs : ∀ x, G x ≠ 0 → s (e x) = !s x) (F : Bool → ℝ) :
    (𝔼 x : α, G x * F (s x)) = (𝔼 x : α, G x) * boolFairAverage F := by
  let A := ∑ x : α, G x * F (s x)
  let A' := ∑ x : α, G x * F (!s x)
  have hAA' : A = A' := by
    have hsum := Fintype.sum_equiv e
      (fun x : α => G (e x) * F (s (e x))) (fun x : α => G x * F (s x))
      (fun x => by
        by_cases hx : G x = 0
        · simp [hG, hx]
        · rw [hG, hs x hx])
    have hflip (x : α) : G (e x) * F (s (e x)) = G x * F (!s x) := by
      by_cases hx : G x = 0
      · have hex : G (e x) = 0 := by rw [hG, hx]
        simp [hx, hex]
      · rw [hG, hs x hx]
    have hflipSum : (∑ x : α, G (e x) * F (s (e x))) =
        ∑ x : α, G x * F (!s x) := by
      apply Finset.sum_congr rfl
      intro x _hx
      exact hflip x
    rw [hflipSum] at hsum
    exact hsum.symm
  have hpoint (b : Bool) : F b + F (!b) = F false + F true := by
    cases b <;> simp [add_comm]
  have hadd : A + A' = (F false + F true) * ∑ x : α, G x := by
    dsimp [A, A']
    rw [← Finset.sum_add_distrib]
    calc
      (∑ x : α, (G x * F (s x) + G x * F (!s x))) =
          ∑ x : α, G x * (F false + F true) := by
        apply Finset.sum_congr rfl
        intro x _hx
        rw [← mul_add, hpoint]
      _ = _ := by
        simpa [mul_comm] using
          (Finset.sum_mul Finset.univ (fun x : α => G x) (F false + F true)).symm
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  change A / (Fintype.card α : ℝ) = (∑ x : α, G x) / (Fintype.card α : ℝ) *
    ((F false + F true) / 2)
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance).ne'
  dsimp [A] at hAA'
  field_simp
  nlinarith

/-- One actual sign is fair against every depth-weighted invariant observable
on the original, unconditioned interior law. -/
theorem interiorUniformLaw_expect_depthWeighted_invariant_mul_sign
    (γ : LoopGeometry v) (a : (γ.enclosed : Set (ℤ × ℤ)))
    (ha : a.1 ∈ γ.circuit) (H : ℤ) (hH : H % 2 = 0)
    (n k : ℕ) (hk : k < n) (hstrict : StrictStageInterior γ a H hH n k)
    (hprefix : PrefixStageSaturation γ a ha H hH n k hstrict)
    (hsuffix : SuffixStageGeometry γ a H hH n k)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (Q : InteriorExtension γ a H → ℝ)
    (hQ : ∀ h, stageDepth γ a H hH n h = n →
      Q (fullStageReflection γ a ha H hH n k hk.le hstrict hprefix hsuffix h) = Q h)
    (F : Bool → ℝ) :
    Coupling.expect (interiorUniformLaw γ a H)
        (fun h => depthWeighted γ a H hH n Q h * F (fullSignAt γ a H hH n h k)) =
      Coupling.expect (interiorUniformLaw γ a H) (depthWeighted γ a H hH n Q) *
        boolFairAverage F := by
  let e := fullStageReflectionEquiv γ a ha H hH n k hk.le hstrict hprefix hsuffix
  rw [interiorUniformLaw, expect_uniformOfFintype, expect_uniformOfFintype]
  apply expect_invariant_mul_sign_of_equiv_on_support e
    (depthWeighted γ a H hH n Q) (fun h => fullSignAt γ a H hH n h k)
  · intro h
    change depthWeighted γ a H hH n Q
      (fullStageReflection γ a ha H hH n k hk.le hstrict hprefix hsuffix h) =
        depthWeighted γ a H hH n Q h
    rw [depthWeighted, depthWeighted, stageDepth_fullStageReflection]
    by_cases hs : stageDepth γ a H hH n h = n
    · simp only [hs, if_true]
      exact hQ h hs
    · simp only [hs, if_false]
  · intro h hne
    have hs : stageDepth γ a H hH n h = n := by
      by_contra hn
      simp [depthWeighted, hn] at hne
    exact fullSignAt_fullStageReflection_self γ a ha H hH n k hk
      hstrict hprefix hsuffix h hs

/-- **Unconditioned finite-history independence.**  On the complete native
interior law, the exact depth-`n` domain history and all products of the first
`n` genuine signs factor with fair independent averages.  Shorter traces are
present with weight zero; they are not removed and renormalized. -/
theorem interiorUniformLaw_expect_depthWeighted_history_signProducts
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (G : EssentialHistory B → ℝ) (F : ℕ → Bool → ℝ) :
    Coupling.expect (interiorUniformLaw γ a H)
        (depthWeighted γ a H hH n (fun h =>
          G (stageHistory B γ a H hH n h) * fullRangeSignProduct γ a H hH n n F h)) =
      Coupling.expect (interiorUniformLaw γ a H)
        (depthWeighted γ a H hH n (fun h => G (stageHistory B γ a H hH n h))) *
          ∏ i ∈ Finset.range n, boolFairAverage (F i) := by
  let μ := interiorUniformLaw γ a H
  have main : ∀ k : ℕ, k ≤ n →
      Coupling.expect μ
        (depthWeighted γ a H hH n (fun h =>
          G (stageHistory B γ a H hH n h) * fullRangeSignProduct γ a H hH n k F h)) =
        Coupling.expect μ
          (depthWeighted γ a H hH n (fun h => G (stageHistory B γ a H hH n h))) *
            ∏ i ∈ Finset.range k, boolFairAverage (F i) := by
    intro k
    induction k with
    | zero =>
        intro _hk
        simp [fullRangeSignProduct]
    | succ k ih =>
        intro hk
        have hklt : k < n := by omega
        obtain ⟨hstrict, hprefix, hsuffix⟩ := hgeom k hklt
        let Q : InteriorExtension γ a H → ℝ := fun h =>
          G (stageHistory B γ a H hH n h) * fullRangeSignProduct γ a H hH n k F h
        have hQ : ∀ h, stageDepth γ a H hH n h = n →
            Q (fullStageReflection γ a ha H hH n k hklt.le
              hstrict hprefix hsuffix h) = Q h := by
          intro h hs
          have hh := stageHistory_fullStageReflection B γ a ha H hH n k hklt.le
            hstrict hprefix hsuffix h hs
          have hp : fullRangeSignProduct γ a H hH n k F
              (fullStageReflection γ a ha H hH n k hklt.le
                hstrict hprefix hsuffix h) = fullRangeSignProduct γ a H hH n k F h := by
            apply Finset.prod_congr rfl
            intro i hi
            rw [fullSignAt_fullStageReflection_of_lt γ a ha H hH n k hklt.le
              hstrict hprefix hsuffix h hs (Finset.mem_range.mp hi)]
          dsimp [Q]
          rw [hh, hp]
        have hfactor := interiorUniformLaw_expect_depthWeighted_invariant_mul_sign
          γ a ha H hH n k hklt hstrict hprefix hsuffix Q hQ (F k)
        have hi := ih (by omega)
        have hpoint :
            depthWeighted γ a H hH n (fun h =>
              G (stageHistory B γ a H hH n h) *
                fullRangeSignProduct γ a H hH n (k + 1) F h) =
            fun h => depthWeighted γ a H hH n Q h * F k (fullSignAt γ a H hH n h k) := by
          funext h
          by_cases hs : stageDepth γ a H hH n h = n <;>
            simp [depthWeighted, Q, fullRangeSignProduct, hs,
              Finset.prod_range_succ, mul_assoc]
        rw [hpoint, hfactor, hi, Finset.prod_range_succ, mul_assoc]
  exact main n le_rfl

/-- The exact depth and complete domain-history event on the full carrier. -/
def stageDepthHistoryEvent (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (n : ℕ) (D : EssentialHistory B) : Set (InteriorExtension γ a H) :=
  {h | stageDepth γ a H hH n h = n ∧ stageHistory B γ a H hH n h = D}

/-- A prescribed joint sign cylinder with the same complete depth and domain
history. -/
def stageDepthHistorySignCylinder (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (n : ℕ) (D : EssentialHistory B) (t : ℕ → Bool) : Set (InteriorExtension γ a H) :=
  {h | h ∈ stageDepthHistoryEvent B γ a H hH n D ∧
    ∀ i ∈ Finset.range n, fullSignAt γ a H hH n h i = t i}

private lemma probability_eq_expect_indicator {α : Type*} [Fintype α]
    (μ : PMF α) (S : Set α) :
    Coupling.probability μ S = Coupling.expect μ (fun x => if x ∈ S then 1 else 0) := by
  classical
  unfold Coupling.probability Coupling.expect
  apply Finset.sum_congr rfl
  intro x _hx
  by_cases hx : x ∈ S <;> simp [hx]

/-- **Exact unconditioned joint sign-cylinder law.**  Conditional on any fixed
complete depth-`n` domain history, each prescribed sign vector has weight
`(1/2)^n`.  Both sides use the literal `interiorUniformLaw` on the full
`InteriorExtension`; neither side is a survival-fibre probability. -/
theorem probability_stageDepthHistorySignCylinder
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (t : ℕ → Bool) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageDepthHistorySignCylinder B γ a H hH n D t) =
      (1 / 2 : ℝ) ^ n * Coupling.probability (interiorUniformLaw γ a H)
        (stageDepthHistoryEvent B γ a H hH n D) := by
  classical
  let μ := interiorUniformLaw γ a H
  let S := stageDepthHistorySignCylinder B γ a H hH n D t
  let T := stageDepthHistoryEvent B γ a H hH n D
  let G : EssentialHistory B → ℝ := fun E => if E = D then 1 else 0
  let F : ℕ → Bool → ℝ := fun i b => if b = t i then 1 else 0
  have hfactor := interiorUniformLaw_expect_depthWeighted_history_signProducts
    B γ a ha H hH n hgeom G F
  have hleft : Coupling.probability μ S = Coupling.expect μ
      (depthWeighted γ a H hH n (fun h =>
        G (stageHistory B γ a H hH n h) * fullRangeSignProduct γ a H hH n n F h)) := by
    rw [probability_eq_expect_indicator]
    apply congrArg (Coupling.expect μ)
    funext h
    by_cases hd : stageDepth γ a H hH n h = n
    · by_cases hh : stageHistory B γ a H hH n h = D
      · by_cases hs : ∀ i ∈ Finset.range n, fullSignAt γ a H hH n h i = t i
        · have hmem : h ∈ S := ⟨⟨hd, hh⟩, hs⟩
          have hs' : ∀ i < n, fullSignAt γ a H hH n h i = t i := by
            intro i hi
            exact hs i (Finset.mem_range.mpr hi)
          simp [depthWeighted, fullRangeSignProduct, G, F, hd, hh, hmem,
            Finset.prod_boole]
          exact hs'
        · have hmem : h ∉ S := by
            intro hm
            exact hs hm.2
          have hprod : fullRangeSignProduct γ a H hH n n F h = 0 := by
            have heq : fullRangeSignProduct γ a H hH n n F h =
                if (∀ i ∈ Finset.range n, fullSignAt γ a H hH n h i = t i) then 1 else 0 := by
              simp [fullRangeSignProduct, F, Finset.prod_boole]
            rw [heq, if_neg hs]
          simp [depthWeighted, G, hd, hh, hmem, hprod]
      · have hmem : h ∉ S := by
          intro hm
          exact hh hm.1.2
        simp [depthWeighted, G, hd, hh, hmem]
    · have hmem : h ∉ S := by
        intro hm
        exact hd hm.1.1
      simp [depthWeighted, hd, hmem]
  have hright : Coupling.expect μ
        (depthWeighted γ a H hH n (fun h => G (stageHistory B γ a H hH n h))) =
      Coupling.probability μ T := by
    rw [probability_eq_expect_indicator]
    apply congrArg (Coupling.expect μ)
    funext h
    by_cases hd : stageDepth γ a H hH n h = n
    · by_cases hh : stageHistory B γ a H hH n h = D
      · have hmem : h ∈ T := ⟨hd, hh⟩
        simp [depthWeighted, G, hd, hh, hmem]
      · have hmem : h ∉ T := by
          intro hm
          exact hh hm.2
        simp [depthWeighted, G, hd, hh, hmem]
    · have hmem : h ∉ T := by
        intro hm
        exact hd hm.1
      simp [depthWeighted, hd, hmem]
  have havg (i : ℕ) : boolFairAverage (F i) = (1 / 2 : ℝ) := by
    cases ht : t i <;> simp [boolFairAverage, F, ht]
  have hprod : ∏ i ∈ Finset.range n, boolFairAverage (F i) = (1 / 2 : ℝ) ^ n := by
    simp_rw [havg]
    simp
  rw [hleft, hfactor, hright, hprod, mul_comm]

/-- For a list of the requested length, the integrated full-outcome event is
exactly the corresponding depth-history sign cylinder. -/
theorem stageOutcomeEvent_eq_stageDepthHistorySignCylinder
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (H : ℤ) (hH : H % 2 = 0)
    (n : ℕ) (D : EssentialHistory B) (w : List Bool) (hw : w.length = n) :
    stageOutcomeEvent B γ a H hH n D w =
      stageDepthHistorySignCylinder B γ a H hH n D (fun i => w.getD i false) := by
  classical
  ext h
  constructor
  · intro hh
    have hd : stageDepth γ a H hH n h = n := by
      change (genuineEssentialTrace n (interiorRoot γ a H hH h)).length = n
      rw [← stageSigns_length γ a H hH n h, hh.2, hw]
    refine ⟨⟨hd, hh.1⟩, ?_⟩
    intro i _hi
    exact congrArg (fun L : List Bool => L.getD i false) hh.2
  · intro hh
    refine ⟨hh.1.2, ?_⟩
    apply List.ext_getElem
    · calc
        (stageSigns γ a H hH n h).length = stageDepth γ a H hH n h :=
          stageSigns_length γ a H hH n h
        _ = n := hh.1.1
        _ = w.length := hw.symm
    · intro i hiSigns hiW
      have hiDepth : i < stageDepth γ a H hH n h := by
        change i < (genuineEssentialTrace n (interiorRoot γ a H hH h)).length
        rw [← stageSigns_length γ a H hH n h]
        exact hiSigns
      have hiN : i < n := by rwa [hh.1.1] at hiDepth
      have hi : i ∈ Finset.range n := Finset.mem_range.mpr hiN
      have hcoord := hh.2 i hi
      simpa only [fullSignAt, List.getD_eq_getElem _ _ hiSigns,
        List.getD_eq_getElem _ _ hiW] using hcoord

/-- The list-valued joint outcome law on the same unconditioned interior
measure used by the accepted `Z₂` comparison. -/
theorem probability_stageOutcomeEvent_of_length
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (w : List Bool) (hw : w.length = n) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) =
      (1 / 2 : ℝ) ^ n * Coupling.probability (interiorUniformLaw γ a H)
        (stageDepthHistoryEvent B γ a H hH n D) := by
  rw [stageOutcomeEvent_eq_stageDepthHistorySignCylinder B γ a H hH n D w hw]
  exact probability_stageDepthHistorySignCylinder B γ a ha H hH n hgeom D _

/-- Every two length-`n` sign outcomes with the same complete domain history
have exactly the same mass, not merely complementary outcomes. -/
theorem probability_stageOutcomeEvent_eq_of_length
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (w u : List Bool)
    (hw : w.length = n) (hu : u.length = n) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) =
      Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D u) := by
  rw [probability_stageOutcomeEvent_of_length B γ a ha H hH n hgeom D w hw,
    probability_stageOutcomeEvent_of_length B γ a ha H hH n hgeom D u hu]

/-- A quantitative finite-source tail for any prescribed complete sign list:
its unconditioned mass is at most `2^(-n)`, with no positivity assumption on
the history fibre. -/
theorem probability_stageOutcomeEvent_le_two_pow_neg
    (B : Finset (ℤ × ℤ)) (γ : LoopGeometry v)
    (a : (γ.enclosed : Set (ℤ × ℤ))) (ha : a.1 ∈ γ.circuit)
    (H : ℤ) (hH : H % 2 = 0) (n : ℕ)
    (hgeom : StoppedHistoryGeometry γ a ha H hH n)
    [Fintype (InteriorExtension γ a H)] [Nonempty (InteriorExtension γ a H)]
    (D : EssentialHistory B) (w : List Bool) (hw : w.length = n) :
    Coupling.probability (interiorUniformLaw γ a H)
        (stageOutcomeEvent B γ a H hH n D w) ≤ (1 / 2 : ℝ) ^ n := by
  rw [probability_stageOutcomeEvent_of_length B γ a ha H hH n hgeom D w hw]
  have hle := Coupling.probability_le_one (interiorUniformLaw γ a H)
    (stageDepthHistoryEvent B γ a H hH n D)
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hnonneg

end
end SquareIce.RaySpinka.UnconditionedSignIndependence
