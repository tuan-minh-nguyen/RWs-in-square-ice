import SquareIce.TorusLimit.AdaptedRawSupportedResidualAssembly
import SquareIce.TorusLimit.AdaptedProfileSupportedCBC
import SquareIce.TorusLimit.AbsoluteProfileRootedHolley

/-!
# Complete supported all-pairs adapted local CBC assembly

The arbitrary-profile local normal forms are coupled in every ordered
supported pair, with no additional coupling or support-case premise.  Two
facts about the actual normalized torus heights discharge all the residual
cases in the earlier exact tables:

* at a fixed vertex all normalized heights have the same parity modulo two;
* ordered samples order their common-neighbour heights.

Consequently an insertion/common pair has target height at least three, while
a common/common pair has equal heights or a cross-gap of at least two.  The
former optional-mass counterexamples involving adjacent heights cannot occur.
The singleton cases follow from the established mixed tables or are excluded
by elementary geometry.  A profile itself supplies a torus neighbour, even in
degenerate moduli: an east-step loop would contradict its unit height jump.

The final definition constructs `SupportedAdaptedLocalCBC` from precisely the
literal `AdaptedBoundaryNonnegativeOrder`.  The round-robin raw/profile and
adapted zero-winding comparison theorems are then unconditional instantiations
of the existing local-to-global results.  No claim about the infinite-volume
stationary model or the paper's `thm:main` is made.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance supportedAllPairsPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- Transfer an order between sampled profiles to profiles having the same
respective exteriors, using only the stated centre comparison. -/
lemma nonnegativeProfile_le_of_sameOutside_sample_order
    {n : ℕ} [NeZero n] {s t a b : NonnegativeTorusHeight n} {v : Vertex n}
    (hsa : AdaptedSameOutside v s a) (htb : AdaptedSameOutside v t b)
    (hst : s ≤ t) (hc : torusHeightAt a.1 v ≤ torusHeightAt b.1 v) : a ≤ b := by
  intro x
  change a.1.1.1 x ≤ b.1.1.1 x
  rw [← torusHeightAt_vertexMod a.1 x, ← torusHeightAt_vertexMod b.1 x]
  by_cases hx : vertexMod n x = v
  · rwa [hx]
  · calc
      torusHeightAt a.1 (vertexMod n x) = torusHeightAt s.1 (vertexMod n x) :=
        (hsa _ hx).symm
      _ ≤ torusHeightAt t.1 (vertexMod n x) :=
        hst (planeRepresentative (vertexMod n x))
      _ = torusHeightAt b.1 (vertexMod n x) := htb _ hx

/-- Every actual profile at a centre supplies a torus neighbour.  If the
projected east edge were a loop, periodicity would contradict its unit jump.
In particular no extra nondegenerate-modulus hypothesis is needed. -/
lemma exists_adjacent_of_nonnegativeProfile
    {n : ℕ} [NeZero n] (ξ : NonnegativeTorusHeight n) (v : Vertex n) :
    ∃ u : Vertex n, (torusGraph n).Adj u v := by
  let x : Lattice := planeRepresentative v
  let y : Lattice := x + (1, 0)
  let u : Vertex n := vertexMod n y
  have hxy : Adjacent x y := Or.inl rfl
  have hstep : TorusStep n u v :=
    ⟨y, x, adjacent_swap hxy, rfl, vertexMod_planeRepresentative v⟩
  have huv : u ≠ v := by
    intro huv
    have hmod : vertexMod n x = vertexMod n y := by
      calc
        vertexMod n x = v := vertexMod_planeRepresentative v
        _ = u := huv.symm
        _ = vertexMod n y := rfl
    have heq : ξ.1.1.1 x = ξ.1.1.1 y :=
      torusHeight_apply_of_vertexMod_eq n hmod
    have hone := ξ.1.1.2.2 x y hxy
    rw [heq, sub_self, abs_zero] at hone
    norm_num at hone
  exact ⟨u, huv, hstep⟩

/-- Ordered insertion/common pairs have target common-neighbour height at
least three: order gives `1 ≤ r`, while checkerboard parity makes `r` odd. -/
lemma three_le_common_height_of_insertion_common_sample
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledInsertionFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hst : s ≤ t) : 3 ≤ G.m := by
  have hs : torusHeightAt s.1 F.u = 1 :=
    (F.outside F.u F.huv.ne).trans (F.hnbr F.u F.huv)
  have ht : torusHeightAt t.1 G.u = G.m :=
    (G.outside G.u G.huv.ne).trans (G.hnbr G.u G.huv)
  have hu : torusHeightAt s.1 G.u = 1 :=
    (F.outside G.u G.huv.ne).trans (F.hnbr G.u G.huv)
  have hle := hst (planeRepresentative G.u)
  change torusHeightAt s.1 G.u ≤ torusHeightAt t.1 G.u at hle
  rw [hu, ht] at hle
  have hpar := torusHeightAt_modEq_two s t G.u
  rw [hu, ht] at hpar
  change (1 : ℤ) % 2 = G.m % 2 at hpar
  have hm := G.hm
  omega

/-- Ordered common/common samples have either equal common-neighbour heights
or a gap of at least two.  The excluded adjacent case cannot occur in the
actual normalized torus-height lattice. -/
lemma common_height_eq_or_gap_of_ordered_sample
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (F : SampledCommonNeighbourFibre s v) (G : SampledCommonNeighbourFibre t v)
    (hst : s ≤ t) : F.m = G.m ∨ F.m + 2 ≤ G.m := by
  have hs : torusHeightAt s.1 F.u = F.m :=
    (F.outside F.u F.huv.ne).trans (F.hnbr F.u F.huv)
  have ht : torusHeightAt t.1 F.u = G.m :=
    (G.outside F.u F.huv.ne).trans (G.hnbr F.u F.huv)
  have hle := hst (planeRepresentative F.u)
  change torusHeightAt s.1 F.u ≤ torusHeightAt t.1 F.u at hle
  rw [hs, ht] at hle
  have hpar := torusHeightAt_modEq_two s t F.u
  rw [hs, ht] at hpar
  change F.m % 2 = G.m % 2 at hpar
  omega

/-- Complete supported ordered coupling in the two-point/two-point branch.
No optional-support alternative survives the actual sample order and parity. -/
theorem nonempty_adaptedRaw_orderedCoupling_twoPoint_of_ordered_sample
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledTwoPointFibre s v) (G : SampledTwoPointFibre t v)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  cases F with
  | insertion F =>
      cases G with
      | insertion G =>
          exact nonempty_adaptedRaw_orderedCoupling_insertion_insertion
            D D' F G horder hsD htD hst
      | common G =>
          apply (nonempty_adaptedRaw_orderedCoupling_insertion_common_iff
            D D' F G hsD htD hst).mpr
          exact Or.inr (three_le_common_height_of_insertion_common_sample F G hst)
  | common F =>
      cases G with
      | insertion G =>
          exact (not_le_of_common_insertion_sample F G hst).elim
      | common G =>
          rcases common_height_eq_or_gap_of_ordered_sample F G hst with heq | hgap
          · have hlow : F.lower ≤ G.lower := by
              apply nonnegativeProfile_le_of_sameOutside_sample_order
                (adaptedSameOutside_symm F.relation) (adaptedSameOutside_symm G.relation)
                hst
              rw [F.lower_v, G.lower_v, heq]
            have hμ := F.support D hsD
            have hν := G.support D' htD
            have hFhm : 2 ≤ G.m := by simpa only [← heq] using F.hm
            have hFnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
                torusHeightAt F.lower.1 w = G.m := by
              simpa only [← heq] using F.hnbr
            have hFlv : torusHeightAt F.lower.1 v = G.m - 1 := by
              simpa only [← heq] using F.lower_v
            have hFuv : torusHeightAt F.upper.1 v = G.m + 1 := by
              simpa only [← heq] using F.upper_v
            have C0 := adaptedRaw_orderedCoupling_of_nonnegativeOrder_commonNeighbours_ge_two
              D D' horder hFhm F.huv hFnbr hFlv hFuv F.upper_eq
              G.hnbr G.lower_v G.upper_v G.upper_eq hlow hμ hν
            exact ⟨LocalOrderedFiberCoupling.rebaseSupportedSample
              (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
              (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
              (x := F.lower) (y := G.lower) (x' := s) (y' := t)
              (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
              (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
              C0 F.relation G.relation hst⟩
          · exact (nonempty_adaptedRaw_orderedCoupling_common_common_iff
              D D' F G hsD htD hst).mpr (Or.inr hgap)

/-- Adapted-specialized rebasing shorthand used by the residual assembly. -/
def rebaseAdaptedOrderedCoupling
    {n : ℕ} [NeZero n] {D D' : AdaptedBoundaryData n}
    {s t x y : NonnegativeTorusHeight n} {v : Vertex n}
    (C : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) x y)
    (hx : AdaptedSameOutside v x s) (hy : AdaptedSameOutside v y t) (hst : s ≤ t) :
    LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t :=
  LocalOrderedFiberCoupling.rebaseSupportedSample
    (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
    (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
    (x := x) (y := y) (x' := s) (y' := t)
    (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
    (fun h => adaptedSameOutside_symm h) (fun hab hbc => adaptedSameOutside_trans hab hbc)
    C hx hy hst

/-- There is no two-point fibre at the normalized origin: its upper
candidate would have nonzero height there, contradicting normalization. -/
lemma no_sampledTwoPointFibre_at_pinnedOrigin
    {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v : Vertex n}
    (h0 : v = vertexMod n 0) (F : SampledTwoPointFibre s v) : False := by
  have hz (a : NonnegativeTorusHeight n) : torusHeightAt a.1 v = 0 := by
    rw [h0, torusHeightAt_vertexMod]
    exact a.1.1.2.1
  cases F with
  | insertion F =>
      have hv := F.new_v
      rw [hz F.newProfile] at hv
      norm_num at hv
  | common F =>
      have hv := F.upper_v
      rw [hz F.upper] at hv
      have hm := F.hm
      omega

/-- A common-zero geometry has centre value one. -/
lemma centre_eq_one_of_commonZero
    {n : ℕ} [NeZero n] {s : NonnegativeTorusHeight n} {v u : Vertex n}
    (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0) :
    torusHeightAt s.1 v = 1 := by
  rcases localValue_eq_sub_one_or_add_one hnbr huv (fun _ _ => rfl) with h | h
  · have hnonneg : 0 ≤ torusHeightAt s.1 v := s.2 (planeRepresentative v)
    omega
  · omega

/-- Common-zero and insertion geometries cannot occur at the same centre in
any pair of normalized profiles: their shared-neighbour values have opposite
checkerboard parity. -/
lemma no_commonZero_insertion_pair
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v u : Vertex n}
    (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0)
    (G : SampledInsertionFibre t v) : False := by
  have hs : torusHeightAt s.1 u = 0 := hnbr u huv
  have ht : torusHeightAt t.1 u = 1 :=
    (G.outside u huv.ne).trans (G.hnbr u huv)
  have hpar := torusHeightAt_modEq_two s t u
  rw [hs, ht] at hpar
  change (0 : ℤ) % 2 = (1 : ℤ) % 2 at hpar
  norm_num at hpar

/-- Unequal-neighbour singleton against a common-neighbour two-point fibre.
The two unequal neighbour inequalities put the fixed centre below the lower
candidate; there is no support guard. -/
theorem nonempty_adaptedRaw_orderedCoupling_unequal_common
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (hne : torusHeightAt s.1 u ≠ torusHeightAt s.1 w)
    (G : SampledCommonNeighbourFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  have htu : torusHeightAt t.1 u = G.m :=
    (G.outside u huv.ne).trans (G.hnbr u huv)
  have htw : torusHeightAt t.1 w = G.m :=
    (G.outside w hwv.ne).trans (G.hnbr w hwv)
  have hu := hst (planeRepresentative u)
  have hw := hst (planeRepresentative w)
  change torusHeightAt s.1 u ≤ torusHeightAt t.1 u at hu
  change torusHeightAt s.1 w ≤ torusHeightAt t.1 w at hw
  rw [htu] at hu
  rw [htw] at hw
  have hcenter : torusHeightAt s.1 v + 1 ≤ G.m := by
    rcases neighbour_values_of_ne huv hwv hne with h | h <;> omega
  have hlow : s ≤ G.lower := by
    apply nonnegativeProfile_le_of_sameOutside_sample_order
      (AdaptedSameOutside.refl v s) (adaptedSameOutside_symm G.relation) hst
    rw [G.lower_v]
    omega
  apply (nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
    D D' (.unequalNeighbours u w huv hwv hne) (.common G) hsD htD hst).mpr
  exact ⟨fun _ => hlow, fun _ => hlow.trans G.lower_le_upper⟩

/-- Common-zero singleton against a common-neighbour two-point fibre. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonZero_common
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v u : Vertex n}
    (D D' : AdaptedBoundaryData n) (huv : (torusGraph n).Adj u v)
    (hnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt s.1 w = 0)
    (G : SampledCommonNeighbourFibre t v)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  have hsone : torusHeightAt s.1 v = 1 := centre_eq_one_of_commonZero huv hnbr
  have hlow : s ≤ G.lower := by
    apply nonnegativeProfile_le_of_sameOutside_sample_order
      (AdaptedSameOutside.refl v s) (adaptedSameOutside_symm G.relation) hst
    rw [G.lower_v, hsone]
    have hm := G.hm
    omega
  apply (nonempty_adaptedRaw_orderedCoupling_residual_twoPoint_iff
    D D' (.commonZero u huv hnbr) (.common G) hsD htD hst).mpr
  exact ⟨fun _ => hlow, fun _ => hlow.trans G.lower_le_upper⟩

/-- Insertion two-point source against an unequal-neighbour deterministic
sample, rebased from the old candidate to the actual sample. -/
theorem nonempty_adaptedRaw_orderedCoupling_insertion_unequal
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (F : SampledInsertionFibre s v)
    (hne : torusHeightAt t.1 u ≠ torusHeightAt t.1 w)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  have hold : F.oldProfile ≤ t := by
    apply nonnegativeProfile_le_of_sameOutside_sample_order
      (adaptedSameOutside_symm F.relation) (AdaptedSameOutside.refl v t) hst
    rw [F.hins.old_zero]
    exact t.2 (planeRepresentative v)
  have C0 := adaptedRaw_orderedCoupling_of_neighbour_ne_right_neighbours_one
    D D' huv hwv F.hins F.hnbr (F.support D hsD) hne htD hold
  exact ⟨rebaseAdaptedOrderedCoupling C0 F.relation (AdaptedSameOutside.refl v t) hst⟩

/-- Common-neighbour two-point source against an unequal-neighbour
deterministic sample, rebased from the lower candidate. -/
theorem nonempty_adaptedRaw_orderedCoupling_common_unequal
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v u w : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (huv : (torusGraph n).Adj u v) (hwv : (torusGraph n).Adj w v)
    (F : SampledCommonNeighbourFibre s v)
    (hne : torusHeightAt t.1 u ≠ torusHeightAt t.1 w)
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  have hsu : torusHeightAt s.1 u = F.m :=
    (F.outside u huv.ne).trans (F.hnbr u huv)
  have hsw : torusHeightAt s.1 w = F.m :=
    (F.outside w hwv.ne).trans (F.hnbr w hwv)
  have hu := hst (planeRepresentative u)
  have hw := hst (planeRepresentative w)
  change torusHeightAt s.1 u ≤ torusHeightAt t.1 u at hu
  change torusHeightAt s.1 w ≤ torusHeightAt t.1 w at hw
  rw [hsu] at hu
  rw [hsw] at hw
  have hcenter : F.m + 1 ≤ torusHeightAt t.1 v := by
    rcases neighbour_values_of_ne huv hwv hne with h | h <;> omega
  have hlow : F.lower ≤ t := by
    apply nonnegativeProfile_le_of_sameOutside_sample_order
      (adaptedSameOutside_symm F.relation) (AdaptedSameOutside.refl v t) hst
    rw [F.lower_v]
    omega
  have C0 := adaptedRaw_orderedCoupling_of_neighbour_ne_right_commonNeighbours_ge_two
    D D' F.hm huv hwv F.hnbr F.lower_v F.upper_v F.upper_eq
    (F.support D hsD) hne htD hlow
  exact ⟨rebaseAdaptedOrderedCoupling C0 F.relation (AdaptedSameOutside.refl v t) hst⟩

/-- Complete supported ordered coupling for two already extracted actual local
normal forms.  Every deterministic/two-point geometry is covered. -/
theorem nonempty_adaptedRaw_orderedCoupling_of_localFibres
    {n : ℕ} [NeZero n] {s t : NonnegativeTorusHeight n} {v : Vertex n}
    (D D' : AdaptedBoundaryData n)
    (F : SampledLocalFibre s v) (G : SampledLocalFibre t v)
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (hsD : AbsoluteAdaptedCondition D s) (htD : AbsoluteAdaptedCondition D' t)
    (hst : s ≤ t) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) s t) := by
  cases F with
  | twoPoint F =>
      cases G with
      | twoPoint G =>
          exact nonempty_adaptedRaw_orderedCoupling_twoPoint_of_ordered_sample
            D D' F G horder hsD htD hst
      | deterministic G =>
          cases G with
          | unequalNeighbours u w huv hwv hne =>
              cases F with
              | insertion F =>
                  exact nonempty_adaptedRaw_orderedCoupling_insertion_unequal
                    D D' huv hwv F hne hsD htD hst
              | common F =>
                  exact nonempty_adaptedRaw_orderedCoupling_common_unequal
                    D D' huv hwv F hne hsD htD hst
          | commonZero u huv hnbr =>
              exact (not_le_of_twoPoint_commonZero_sample F u huv hnbr hst).elim
          | pinnedOrigin h0 =>
              exact (no_sampledTwoPointFibre_at_pinnedOrigin h0 F).elim
  | deterministic F =>
      cases G with
      | twoPoint G =>
          cases F with
          | unequalNeighbours u w huv hwv hne =>
              cases G with
              | insertion G =>
                  exact (not_le_of_unequalNeighbours_insertion_sample
                    huv hwv hne G hst).elim
              | common G =>
                  exact nonempty_adaptedRaw_orderedCoupling_unequal_common
                    D D' huv hwv hne G hsD htD hst
          | commonZero u huv hnbr =>
              cases G with
              | insertion G =>
                  exact (no_commonZero_insertion_pair huv hnbr G).elim
              | common G =>
                  exact nonempty_adaptedRaw_orderedCoupling_commonZero_common
                    D D' huv hnbr G hsD htD hst
          | pinnedOrigin h0 =>
              exact (no_sampledTwoPointFibre_at_pinnedOrigin h0 G).elim
      | deterministic G =>
          exact ⟨deterministicFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
            (AdaptedSameOutside v) (AdaptedSameOutside v) s t hst
            (F.kernel D hsD) (G.kernel D' htD)⟩

/-- The actual supported all-pairs local coupling under nested adapted
boundaries.  The exhaustive classifier is applied separately to the two real
samples at a neighbour supplied by the source profile. -/
def supportedAdaptedLocalCBC_of_nonnegativeOrder
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    (horder : AdaptedBoundaryNonnegativeOrder D D') :
    SupportedAdaptedLocalCBC D D' where
  order := horder
  coupling v s t hsD htD hst := by
    let u : Vertex n := Classical.choose (exists_adjacent_of_nonnegativeProfile s v)
    have huv : (torusGraph n).Adj u v :=
      Classical.choose_spec (exists_adjacent_of_nonnegativeProfile s v)
    exact Classical.choice (nonempty_adaptedRaw_orderedCoupling_of_localFibres
      D D' (classifySampledLocalFibre s v u huv) (classifySampledLocalFibre t v u huv)
      horder hsD htD hst)

/-- Unconditional normalized raw adapted CBC for the concrete round-robin
schedule, now that every supported local coupling has been constructed. -/
theorem adaptedRaw_normalized_sum_mul_le_vertexRoundRobin
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ, adaptedRawWeight D ξ * F ξ) / (∑ ξ, adaptedRawWeight D ξ) ≤
      (∑ ξ, adaptedRawWeight D' ξ * F ξ) / ∑ ξ, adaptedRawWeight D' ξ := by
  exact adaptedRaw_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
    D D' (supportedAdaptedLocalCBC_of_nonnegativeOrder D D' horder) x y hxy hF

/-- Unconditional comparison on the literal adapted-profile subtypes. -/
theorem adaptedProfile_normalized_sum_mul_le_vertexRoundRobin
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedProfile n D)] [Nonempty (AdaptedProfile n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : ∀ {a b}, a ≤ b → F a ≤ F b) :
    (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ * F ξ.1) /
        (∑ ξ : AdaptedProfile n D, adaptedProfileWeight ξ) ≤
      (∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ * F ξ.1) /
        ∑ ξ : AdaptedProfile n D', adaptedProfileWeight ξ := by
  exact adaptedProfile_normalized_sum_mul_le_vertexRoundRobin_of_supportedLocalCBC
    D D' (supportedAdaptedLocalCBC_of_nonnegativeOrder D D' horder) x y hxy hF

/-- Increasing-observable comparison for the normalized adapted zero-winding
uniform measures, with no remaining local-coupling premise. -/
theorem adaptedZeroWinding_abs_integral_le_vertexRoundRobin
    {n : ℕ} [NeZero n] (D D' : AdaptedBoundaryData n)
    [Nonempty (AdaptedZeroWindingEnvironment n D)]
    [Nonempty (AdaptedZeroWindingEnvironment n D')]
    (horder : AdaptedBoundaryNonnegativeOrder D D')
    (x : AdaptedProfile n D) (y : AdaptedProfile n D') (hxy : x.1 ≤ y.1)
    {F : NonnegativeTorusHeight n → ℝ} (hF : Monotone F) :
    (∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D) ≤
      ∫ ω, F (adaptedEnvironmentAbsoluteHeight ω) ∂adaptedZeroWindingMeasure n D' := by
  exact adaptedZeroWinding_abs_integral_le_vertexRoundRobin_of_supportedLocalCBC
    D D' (supportedAdaptedLocalCBC_of_nonnegativeOrder D D' horder) x y hxy
    (fun {a b} h => hF h)

end
end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.exists_adjacent_of_nonnegativeProfile
#print axioms SquareIce.TorusLimit.three_le_common_height_of_insertion_common_sample
#print axioms SquareIce.TorusLimit.common_height_eq_or_gap_of_ordered_sample
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_twoPoint_of_ordered_sample
#print axioms SquareIce.TorusLimit.no_sampledTwoPointFibre_at_pinnedOrigin
#print axioms SquareIce.TorusLimit.no_commonZero_insertion_pair
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_unequal_common
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonZero_common
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_insertion_unequal
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_common_unequal
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_of_localFibres
#print axioms SquareIce.TorusLimit.supportedAdaptedLocalCBC_of_nonnegativeOrder
#print axioms SquareIce.TorusLimit.adaptedRaw_normalized_sum_mul_le_vertexRoundRobin
#print axioms SquareIce.TorusLimit.adaptedProfile_normalized_sum_mul_le_vertexRoundRobin
#print axioms SquareIce.TorusLimit.adaptedZeroWinding_abs_integral_le_vertexRoundRobin
