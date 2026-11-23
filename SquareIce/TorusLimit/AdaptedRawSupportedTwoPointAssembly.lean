import SquareIce.TorusLimit.SupportedSampledCouplingDichotomy
import SquareIce.TorusLimit.AdaptedProfileMixedLocalCBC

/-!
# Supported two-point fibres in the raw adapted local coupling assembly

A normal form contains the actual sampled profile and its two local
candidates.  It never assumes that both candidates are admissible.  This file
proves three assembly steps beyond the common/common classifier supplied by
m7:

* insertion/insertion is unconditional under nonnegative adapted boundary
  order, including arbitrary supported lower or upper samples and the exact
  changing-component raw ratios;
* insertion/common is equivalent to `q ≤ p ∨ 3 ≤ r` at supported samples;
* common/insertion has no ordered supported sample, by a neighbour value
  contradiction (`m ≥ 2` would force `m ≤ 1`).

These are raw finite local statements, not global CBC or convergence.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance adaptedRawSupportedTwoPointPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- The actual sampled point is one of the old/new candidates in a
neighbour-one insertion fibre. -/
structure SampledInsertionFibre {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v : Vertex n) where
  oldProfile : NonnegativeTorusHeight n
  newProfile : NonnegativeTorusHeight n
  u : Vertex n
  huv : (torusGraph n).Adj u v
  hins : ProfileInsertion oldProfile newProfile v
  hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt oldProfile.1 w = 1
  sample : s = oldProfile ∨ s = newProfile

/-- The actual sampled point is one of the lower/upper candidates in a common
neighbour fibre of height at least two. -/
structure SampledCommonNeighbourFibre {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v : Vertex n) where
  lower : NonnegativeTorusHeight n
  upper : NonnegativeTorusHeight n
  m : ℤ
  u : Vertex n
  hm : 2 ≤ m
  huv : (torusGraph n).Adj u v
  hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt lower.1 w = m
  lower_v : torusHeightAt lower.1 v = m - 1
  upper_v : torusHeightAt upper.1 v = m + 1
  upper_eq : ∀ w : Vertex n, w ≠ v → torusHeightAt upper.1 w = torusHeightAt lower.1 w
  sample : s = lower ∨ s = upper

namespace SampledInsertionFibre

variable {n : ℕ} [NeZero n] {v : Vertex n} {s : NonnegativeTorusHeight n}

lemma outside (F : SampledInsertionFibre s v) (w : Vertex n) (hw : w ≠ v) :
    torusHeightAt s.1 w = torusHeightAt F.oldProfile.1 w := by
  rcases F.sample with h | h
  · exact congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 w) h
  · exact (congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 w) h).trans
      (F.hins.eq_of_ne w hw)

lemma relation (F : SampledInsertionFibre s v) :
    AdaptedSameOutside v F.oldProfile s := by
  intro w hw
  exact (F.outside w hw).symm

lemma support (F : SampledInsertionFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) :
    AbsoluteAdaptedCondition D F.oldProfile ∨ AbsoluteAdaptedCondition D F.newProfile := by
  rcases F.sample with h | h
  · exact Or.inl (h ▸ hsD)
  · exact Or.inr (h ▸ hsD)

lemma new_ne_old (F : SampledInsertionFibre s v) : F.oldProfile ≠ F.newProfile := by
  intro h
  have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
  rw [F.hins.old_zero] at hv
  exact (ne_of_gt F.hins.new_pos) hv.symm

end SampledInsertionFibre

namespace SampledCommonNeighbourFibre

variable {n : ℕ} [NeZero n] {v : Vertex n} {s : NonnegativeTorusHeight n}

lemma outside (F : SampledCommonNeighbourFibre s v) (w : Vertex n) (hw : w ≠ v) :
    torusHeightAt s.1 w = torusHeightAt F.lower.1 w := by
  rcases F.sample with h | h
  · exact congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 w) h
  · exact (congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 w) h).trans
      (F.upper_eq w hw)

lemma relation (F : SampledCommonNeighbourFibre s v) :
    AdaptedSameOutside v F.lower s := fun w hw => (F.outside w hw).symm

lemma support (F : SampledCommonNeighbourFibre s v) (D : AdaptedBoundaryData n)
    (hsD : AbsoluteAdaptedCondition D s) :
    AbsoluteAdaptedCondition D F.lower ∨ AbsoluteAdaptedCondition D F.upper := by
  rcases F.sample with h | h
  · exact Or.inl (h ▸ hsD)
  · exact Or.inr (h ▸ hsD)

lemma lower_ne_upper (F : SampledCommonNeighbourFibre s v) : F.lower ≠ F.upper := by
  intro h
  have hv := congrArg (fun z : NonnegativeTorusHeight n => torusHeightAt z.1 v) h
  rw [F.lower_v, F.upper_v] at hv
  omega

lemma lower_le_upper (F : SampledCommonNeighbourFibre s v) : F.lower ≤ F.upper :=
  commonNeighbours_lower_le_upper F.hm F.lower_v F.upper_v F.upper_eq

lemma kernel (F : SampledCommonNeighbourFibre s v) (D : AdaptedBoundaryData n)
    (hμ : AbsoluteAdaptedCondition D F.lower ∨ AbsoluteAdaptedCondition D F.upper) :
    ∀ z, fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) F.lower z =
      if z = F.lower then optionalLowerMass (AbsoluteAdaptedCondition D F.lower)
          (AbsoluteAdaptedCondition D F.upper)
      else if z = F.upper then 1 - optionalLowerMass (AbsoluteAdaptedCondition D F.lower)
          (AbsoluteAdaptedCondition D F.upper) else 0 :=
  adaptedRaw_fiberKernel_commonNeighbours_ge_two D F.hm F.hnbr F.huv
    F.lower_v F.upper_v F.upper_eq hμ

end SampledCommonNeighbourFibre

namespace SampledInsertionFibre

variable {n : ℕ} [NeZero n] {v : Vertex n} {s : NonnegativeTorusHeight n}

lemma new_v (F : SampledInsertionFibre s v) : torusHeightAt F.newProfile.1 v = 2 :=
  insertion_new_value_eq_two F.hins F.hnbr ⟨F.u, F.huv⟩

lemma kernel (F : SampledInsertionFibre s v) (D : AdaptedBoundaryData n)
    (hμ : AbsoluteAdaptedCondition D F.oldProfile ∨ AbsoluteAdaptedCondition D F.newProfile) :
    ∀ z, fiberKernel (adaptedRawWeight D) (AdaptedSameOutside v) F.oldProfile z =
      if z = F.oldProfile then adaptedRawLowerRatio D F.oldProfile F.newProfile
      else if z = F.newProfile then 1 - adaptedRawLowerRatio D F.oldProfile F.newProfile
      else 0 :=
  adaptedRaw_fiberKernel_of_twoPointClass D F.oldProfile F.newProfile F.new_ne_old
    (adaptedSameOutside_insertion_iff F.hins F.hnbr ⟨F.u, F.huv⟩) hμ

end SampledInsertionFibre

private lemma insertion_lower_le_lower {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledInsertionFibre s v) (G : SampledInsertionFibre t v)
    (hst : s ≤ t) : F.oldProfile ≤ G.oldProfile := by
  intro x
  change F.oldProfile.1.1.1 x ≤ G.oldProfile.1.1.1 x
  rw [← torusHeightAt_vertexMod F.oldProfile.1 x,
    ← torusHeightAt_vertexMod G.oldProfile.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, F.hins.old_zero, G.hins.old_zero]
  · have h := hst (planeRepresentative (vertexMod n x))
    change torusHeightAt s.1 (vertexMod n x) ≤
      torusHeightAt t.1 (vertexMod n x) at h
    rwa [F.outside _ hx, G.outside _ hx] at h

private lemma insertion_lower_le_common_lower {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledInsertionFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hst : s ≤ t) : F.oldProfile ≤ G.lower := by
  intro x
  change F.oldProfile.1.1.1 x ≤ G.lower.1.1.1 x
  rw [← torusHeightAt_vertexMod F.oldProfile.1 x, ← torusHeightAt_vertexMod G.lower.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, F.hins.old_zero]
    exact G.lower.2 (planeRepresentative v)
  · have h := hst (planeRepresentative (vertexMod n x))
    change torusHeightAt s.1 (vertexMod n x) ≤
      torusHeightAt t.1 (vertexMod n x) at h
    rwa [F.outside _ hx, G.outside _ hx] at h

/-- Supported insertion/insertion assembly, with the exact raw component-count
ratios on both fibres. -/
theorem nonempty_adaptedRaw_orderedCoupling_insertion_insertion
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledInsertionFibre s v) (G : SampledInsertionFibre t v)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  have hlow : F.oldProfile ≤ G.oldProfile := insertion_lower_le_lower F G hst
  have hμ := F.support D hsD
  have hν := G.support D' htD
  let C0 := adaptedRaw_orderedCoupling_of_nonnegativeOrder_neighbours_one
    D D' horder F.hins G.hins F.huv F.hnbr G.hnbr hlow hμ hν
  exact ⟨LocalOrderedFiberCoupling.rebaseSupportedSample
    (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
    (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
    (x := F.oldProfile) (y := G.oldProfile) (x' := s) (y' := t)
    (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
    (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
    C0 F.relation G.relation hst⟩

private lemma insertion_new_le_common_lower_of_three_le {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledInsertionFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hlow : F.oldProfile ≤ G.lower) (hm : 3 ≤ G.m) : F.newProfile ≤ G.lower := by
  intro x
  change F.newProfile.1.1.1 x ≤ G.lower.1.1.1 x
  rw [← torusHeightAt_vertexMod F.newProfile.1 x, ← torusHeightAt_vertexMod G.lower.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, F.new_v, G.lower_v]
    omega
  · rw [F.hins.eq_of_ne _ hx]
    exact hlow (planeRepresentative (vertexMod n x))

private lemma insertion_new_le_common_upper {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledInsertionFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hlow : F.oldProfile ≤ G.lower) : F.newProfile ≤ G.upper := by
  have hm := G.hm
  intro x
  change F.newProfile.1.1.1 x ≤ G.upper.1.1.1 x
  rw [← torusHeightAt_vertexMod F.newProfile.1 x, ← torusHeightAt_vertexMod G.upper.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, F.new_v, G.upper_v]
    omega
  · rw [F.hins.eq_of_ne _ hx, G.upper_eq _ hx]
    exact hlow (planeRepresentative (vertexMod n x))

/-- Exact supported insertion/common ordered-coupling criterion. -/
theorem nonempty_adaptedRaw_orderedCoupling_insertion_common_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledInsertionFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    optionalLowerMass (AbsoluteAdaptedCondition D' G.lower)
        (AbsoluteAdaptedCondition D' G.upper) ≤
      adaptedRawLowerRatio D F.oldProfile F.newProfile ∨ 3 ≤ G.m := by
  let p : ℝ := adaptedRawLowerRatio D F.oldProfile F.newProfile
  let q : ℝ := optionalLowerMass (AbsoluteAdaptedCondition D' G.lower)
    (AbsoluteAdaptedCondition D' G.upper)
  have hμ := F.support D hsD
  have hν := G.support D' htD
  have hlow : F.oldProfile ≤ G.lower := insertion_lower_le_common_lower F G hst
  have hkμ := F.kernel D hμ
  have hkν := G.kernel D' hν
  have hsymm : ∀ {a b : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b a :=
    fun h => adaptedSameOutside_symm h
  have htrans : ∀ {a b c : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b c → AdaptedSameOutside v a c :=
    fun hab hbc => adaptedSameOutside_trans hab hbc
  constructor
  · rintro ⟨C⟩
    by_contra hc
    have hpq : p < q := lt_of_not_ge (fun hqp => hc (Or.inl hqp))
    have hm : ¬ 3 ≤ G.m := fun hm => hc (Or.inr hm)
    have hnew : ¬ F.newProfile ≤ G.lower := by
      have hm2 := G.hm
      intro h
      have hv := h (planeRepresentative v)
      change torusHeightAt F.newProfile.1 v ≤ torusHeightAt G.lower.1 v at hv
      rw [F.new_v, G.lower_v] at hv
      omega
    have C0 : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) F.oldProfile G.lower :=
      LocalOrderedFiberCoupling.rebaseSupportedSample
        (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
        (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
        (x := s) (y := t) (x' := F.oldProfile) (y' := G.lower)
        hsymm htrans hsymm htrans C
        (adaptedSameOutside_symm F.relation) (adaptedSameOutside_symm G.relation) hlow
    exact (not_nonempty_twoPointCoupling_of_lt_of_not_le F.new_ne_old
      G.lower_ne_upper hpq hnew hkμ hkν) ⟨C0⟩
  · intro hc
    have hnewupper : F.newProfile ≤ G.upper := insertion_new_le_common_upper F G hlow
    have hcross : q ≤ p ∨ F.newProfile ≤ G.lower := by
      rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr (insertion_new_le_common_lower_of_three_le F G hlow h)
    have C0 := twoPointCoupling_of_tail_le_or_cross
      (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v)
      F.oldProfile F.newProfile G.lower G.upper p q F.new_ne_old G.lower_ne_upper
      (adaptedRawLowerRatio_nonneg D F.oldProfile F.newProfile)
      (adaptedRawLowerRatio_le_one D F.oldProfile F.newProfile hμ)
      optionalLowerMass_nonneg optionalLowerMass_le_one hlow
      (hlow.trans G.lower_le_upper) hnewupper hkμ hkν hcross
    exact ⟨LocalOrderedFiberCoupling.rebaseSupportedSample
      (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
      (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
      (x := F.oldProfile) (y := G.lower) (x' := s) (y' := t)
      hsymm htrans hsymm htrans C0 F.relation G.relation hst⟩

/-- No ordered supported common/insertion sample exists: its common neighbour
would force `m ≤ 1`. -/
theorem not_le_of_common_insertion_sample {n : ℕ} [NeZero n]
    {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledCommonNeighbourFibre s v) (G : SampledInsertionFibre t v) :
    ¬ s ≤ t := by
  have hm := F.hm
  intro hst
  have h := hst (planeRepresentative F.u)
  change torusHeightAt s.1 F.u ≤ torusHeightAt t.1 F.u at h
  rw [F.outside F.u F.huv.ne, F.hnbr F.u F.huv,
    G.outside F.u F.huv.ne, G.hnbr F.u F.huv] at h
  omega

/-- m7's supported common/common classifier, expressed using the normal-form
structure used in this assembly. -/
theorem nonempty_adaptedRaw_orderedCoupling_common_common_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledCommonNeighbourFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    optionalLowerMass (AbsoluteAdaptedCondition D' G.lower)
        (AbsoluteAdaptedCondition D' G.upper) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D F.lower)
        (AbsoluteAdaptedCondition D F.upper) ∨ F.m + 2 ≤ G.m :=
  nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    D D' F.hm G.hm F.huv F.hnbr F.lower_v F.upper_v F.upper_eq
    G.hnbr G.lower_v G.upper_v G.upper_eq F.sample G.sample hsD htD hst

/-- Exhaustive normal form for supported two-point fibres. -/
inductive SampledTwoPointFibre {n : ℕ} [NeZero n]
    (s : NonnegativeTorusHeight n) (v : Vertex n) : Type
  | insertion (F : SampledInsertionFibre s v) : SampledTwoPointFibre s v
  | common (F : SampledCommonNeighbourFibre s v) : SampledTwoPointFibre s v

/-- The exact additional case needed on each ordered supported two-point pair.
`False` is a proved geometric impossibility of the sampled order, not an
assertion that a constructor could not be found. -/
def SampledTwoPointCouplingCase {n : ℕ} [NeZero n]
    (D D' : AdaptedBoundaryData n) {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledTwoPointFibre s v) (G : SampledTwoPointFibre t v) : Prop :=
  match F, G with
  | .insertion _, .insertion _ => True
  | .common F, .common G =>
      optionalLowerMass (AbsoluteAdaptedCondition D' G.lower)
          (AbsoluteAdaptedCondition D' G.upper) ≤
        optionalLowerMass (AbsoluteAdaptedCondition D F.lower)
          (AbsoluteAdaptedCondition D F.upper) ∨ F.m + 2 ≤ G.m
  | .insertion F, .common G =>
      optionalLowerMass (AbsoluteAdaptedCondition D' G.lower)
          (AbsoluteAdaptedCondition D' G.upper) ≤
        adaptedRawLowerRatio D F.oldProfile F.newProfile ∨ 3 ≤ G.m
  | .common _, .insertion _ => False

/-- Raw all-pairs ordered local coupling on supported two-point normal forms,
with exact residual cases. Nested `Bpos` and ordered nonnegative intervals are
used only where the insertion/insertion component-count comparison needs them.
-/
theorem nonempty_adaptedRaw_orderedCoupling_supportedTwoPoint_iff
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledTwoPointFibre s v) (G : SampledTwoPointFibre t v)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) ↔
    SampledTwoPointCouplingCase D D' F G := by
  cases F with
  | insertion F =>
      cases G with
      | insertion G =>
          simp only [SampledTwoPointCouplingCase, iff_true]
          exact nonempty_adaptedRaw_orderedCoupling_insertion_insertion
            D D' F G horder hsD htD hst
      | common G =>
          exact nonempty_adaptedRaw_orderedCoupling_insertion_common_iff
            D D' F G hsD htD hst
  | common F =>
      cases G with
      | insertion G =>
          have hno := not_le_of_common_insertion_sample F G hst
          simp only [SampledTwoPointCouplingCase, iff_false]
          rintro ⟨C⟩
          exact hno.elim
      | common G =>
          exact nonempty_adaptedRaw_orderedCoupling_common_common_iff
            D D' F G hsD htD hst

end
end SquareIce.TorusLimit
