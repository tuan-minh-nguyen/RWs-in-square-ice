import SquareIce.TorusLimit.AdaptedProfileLocalCaseCompletion

/-!
# Supported sampled-pair dichotomy for common-neighbour raw couplings

The exact lower-anchor criterion is rebased to either candidate on either
side. This is the sample-point distinction needed by an all-pairs supported
update: the sampled profile can be the upper member of its two-point fibre.
No global coupling, convergence, or CBC assertion is made.
-/

open scoped BigOperators ENNReal
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

local instance supportedSampledCouplingPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

set_option maxHeartbeats 1600000

/-- A heat-bath kernel depends only on the equivalence class of its anchor,
not on the representative of that class. -/
lemma fiberKernel_congr_of_equiv {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} {outside : Ω → Ω → Prop}
    (hsymm : ∀ {x y}, outside x y → outside y x)
    (htrans : ∀ {x y z}, outside x y → outside y z → outside x z)
    {x y : Ω} (hxy : outside x y) :
    fiberKernel w outside x = fiberKernel w outside y := by
  funext z
  have hnorm := fiberNorm_congr (w := w) (outside := outside) hsymm htrans hxy
  by_cases hxz : outside x z
  · have hyz : outside y z := htrans (hsymm hxy) hxz
    simp [fiberKernel, fiberWeight, hxz, hyz, hnorm]
  · have hyz : ¬ outside y z := fun hyz => hxz (htrans hxy hyz)
    simp [fiberKernel, fiberWeight, hxz, hyz, hnorm]

lemma adaptedSameOutside_symm {n : ℕ} [NeZero n] {v : Vertex n}
    {a b : NonnegativeTorusHeight n} (h : AdaptedSameOutside v a b) :
    AdaptedSameOutside v b a := fun w hw => (h w hw).symm

lemma adaptedSameOutside_trans {n : ℕ} [NeZero n] {v : Vertex n}
    {a b c : NonnegativeTorusHeight n}
    (hab : AdaptedSameOutside v a b) (hbc : AdaptedSameOutside v b c) :
    AdaptedSameOutside v a c := fun w hw => (hab w hw).trans (hbc w hw)

/-- Rebase an ordered fibre coupling at equivalent representatives. The
joint law is unchanged; only the two margin anchors and their pointwise order
are replaced. -/
def LocalOrderedFiberCoupling.rebaseSupportedSample {Ω : Type*} [Fintype Ω] [LE Ω]
    {wμ wν : Ω → ℝ} {outsideμ outsideν : Ω → Ω → Prop}
    (hsymmμ : ∀ {x y}, outsideμ x y → outsideμ y x)
    (htransμ : ∀ {x y z}, outsideμ x y → outsideμ y z → outsideμ x z)
    (hsymmν : ∀ {x y}, outsideν x y → outsideν y x)
    (htransν : ∀ {x y z}, outsideν x y → outsideν y z → outsideν x z)
    {x y x' y' : Ω}
    (C : LocalOrderedFiberCoupling wμ wν outsideμ outsideν x y)
    (hxx' : outsideμ x x') (hyy' : outsideν y y') (hx'y' : x' ≤ y') :
    LocalOrderedFiberCoupling wμ wν outsideμ outsideν x' y' where
  weight := C.weight
  nonneg := C.nonneg
  sum_weight := C.sum_weight
  fst_margin z := by
    rw [← fiberKernel_congr_of_equiv (w := wμ) (outside := outsideμ)
      hsymmμ htransμ hxx']
    exact C.fst_margin z
  snd_margin z := by
    rw [← fiberKernel_congr_of_equiv (w := wν) (outside := outsideν)
      hsymmν htransν hyy']
    exact C.snd_margin z
  source_ordered := hx'y'
  ordered := C.ordered

/-- Two common-neighbour fibres agree outside their centre. Consequently
order at *any* choice of sampled candidates implies order of their two lower
representatives. A neighbour supplies the missing centre inequality. -/
lemma commonNeighbours_lower_le_lower_of_ordered_sample
    {n : ℕ} [NeZero n]
    {ξ ρ σ ϖ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hσnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt σ.1 w = m)
    (hϖnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ϖ.1 w = r)
    (hσξ : ∀ w : Vertex n, w ≠ v → torusHeightAt σ.1 w = torusHeightAt ξ.1 w)
    (hϖρ : ∀ w : Vertex n, w ≠ v → torusHeightAt ϖ.1 w = torusHeightAt ρ.1 w)
    (hsource : σ ≤ ϖ) : ξ ≤ ρ := by
  have hmr : m ≤ r := by
    have h := hsource (planeRepresentative u)
    change torusHeightAt σ.1 u ≤ torusHeightAt ϖ.1 u at h
    rwa [hσnbr u huv, hϖnbr u huv] at h
  intro x
  change ξ.1.1.1 x ≤ ρ.1.1.1 x
  rw [← torusHeightAt_vertexMod ξ.1 x, ← torusHeightAt_vertexMod ρ.1 x]
  by_cases hx : vertexMod n x = v
  · rw [hx, hξv, hρv]
    omega
  · rw [← hσξ _ hx, ← hϖρ _ hx]
    exact hsource (planeRepresentative (vertexMod n x))

/-- If the upper source candidate is below the lower target candidate, the
cross-gap branch is automatic. -/
lemma commonNeighbours_gap_of_upper_le_lower
    {n : ℕ} [NeZero n] {η ρ : NonnegativeTorusHeight n} {v : Vertex n} {m r : ℤ}
    (hηv : torusHeightAt η.1 v = m + 1)
    (hρv : torusHeightAt ρ.1 v = r - 1) (hsource : η ≤ ρ) : m + 2 ≤ r := by
  have h := hsource (planeRepresentative v)
  change torusHeightAt η.1 v ≤ torusHeightAt ρ.1 v at h
  omega

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

/-- With both sampled lower candidates admissible, failure of the lower-tail
inequality is exactly `source upper valid` together with `target upper
invalid`. -/
lemma optionalLowerMass_target_le_source_iff_of_lower_lower
    {lower upper lower' upper' : Prop} (hl : lower) (hl' : lower') :
    optionalLowerMass lower' upper' ≤ optionalLowerMass lower upper ↔
      (upper → upper') := by
  by_cases hu : upper <;> by_cases hu' : upper' <;>
    simp [optionalLowerMass, hl, hl', hu, hu'] <;> norm_num

/-- A supported lower source and supported upper target always satisfy the
lower-tail comparison, including all forbidden-candidate cases. -/
lemma optionalLowerMass_target_le_source_of_lower_upper
    {lower upper lower' upper' : Prop} (hl : lower) (hu' : upper') :
    optionalLowerMass lower' upper' ≤ optionalLowerMass lower upper := by
  by_cases hu : upper <;> by_cases hl' : lower' <;>
    simp [optionalLowerMass, hl, hl', hu, hu'] <;> norm_num

/-- With both sampled upper candidates admissible, the lower-tail comparison
is exactly the reverse optional-lower implication. -/
lemma optionalLowerMass_target_le_source_iff_of_upper_upper
    {lower upper lower' upper' : Prop} (hu : upper) (hu' : upper') :
    optionalLowerMass lower' upper' ≤ optionalLowerMass lower upper ↔
      (lower' → lower) := by
  by_cases hl : lower <;> by_cases hl' : lower' <;>
    simp [optionalLowerMass, hl, hl', hu, hu'] <;> norm_num

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

/-- The exact common-neighbour dichotomy at either supported sampled
candidate on either side. The lower/lower and upper/upper profiles are only
normal forms for the same two fibres; the returned coupling is anchored at
`σ, ϖ`, not at artificial replacement profiles. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    {n : ℕ} [NeZero n]
    {ξ η ρ τ σ ϖ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hσ : σ = ξ ∨ σ = η) (hϖ : ϖ = ρ ∨ ϖ = τ)
    (hσD : AbsoluteAdaptedCondition D σ)
    (hϖD : AbsoluteAdaptedCondition D' ϖ)
    (hsource : σ ≤ ϖ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) σ ϖ) ↔
    optionalLowerMass (AbsoluteAdaptedCondition D' ρ)
        (AbsoluteAdaptedCondition D' τ) ≤
      optionalLowerMass (AbsoluteAdaptedCondition D ξ)
        (AbsoluteAdaptedCondition D η) ∨ m + 2 ≤ r := by
  have hμ : AbsoluteAdaptedCondition D ξ ∨ AbsoluteAdaptedCondition D η := by
    rcases hσ with h | h
    · exact Or.inl (h ▸ hσD)
    · exact Or.inr (h ▸ hσD)
  have hν : AbsoluteAdaptedCondition D' ρ ∨ AbsoluteAdaptedCondition D' τ := by
    rcases hϖ with h | h
    · exact Or.inl (h ▸ hϖD)
    · exact Or.inr (h ▸ hϖD)
  have hσnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt σ.1 w = m := by
    intro w hw
    rcases hσ with h | h
    · rw [h]
      exact hξnbr w hw
    · rw [h, hη w hw.ne]
      exact hξnbr w hw
  have hϖnbr : ∀ w : Vertex n, (torusGraph n).Adj w v →
      torusHeightAt ϖ.1 w = r := by
    intro w hw
    rcases hϖ with h | h
    · rw [h]
      exact hρnbr w hw
    · rw [h, hτ w hw.ne]
      exact hρnbr w hw
  have hσξ : ∀ w : Vertex n, w ≠ v →
      torusHeightAt σ.1 w = torusHeightAt ξ.1 w := by
    intro w hw
    rcases hσ with h | h
    · rw [h]
    · rw [h]
      exact hη w hw
  have hϖρ : ∀ w : Vertex n, w ≠ v →
      torusHeightAt ϖ.1 w = torusHeightAt ρ.1 w := by
    intro w hw
    rcases hϖ with h | h
    · rw [h]
    · rw [h]
      exact hτ w hw
  have hξσ : AdaptedSameOutside v ξ σ := by
    intro w hw
    rcases hσ with h | h
    · rw [h]
    · rw [h]
      exact (hη w hw).symm
  have hρϖ : AdaptedSameOutside v ρ ϖ := by
    intro w hw
    rcases hϖ with h | h
    · rw [h]
    · rw [h]
      exact (hτ w hw).symm
  have hlow : ξ ≤ ρ := commonNeighbours_lower_le_lower_of_ordered_sample
    huv hξv hρv hσnbr hϖnbr hσξ hϖρ hsource
  have hsymm : ∀ {a b : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b a :=
    fun h => adaptedSameOutside_symm h
  have htrans : ∀ {a b c : NonnegativeTorusHeight n},
      AdaptedSameOutside v a b → AdaptedSameOutside v b c →
        AdaptedSameOutside v a c :=
    fun hab hbc => adaptedSameOutside_trans hab hbc
  constructor
  · rintro ⟨C⟩
    have C0 : LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
        (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ :=
      LocalOrderedFiberCoupling.rebaseSupportedSample
        (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
        (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
        (x := σ) (y := ϖ) (x' := ξ) (y' := ρ)
        hsymm htrans hsymm htrans C hσξ hϖρ hlow
    exact (nonempty_adaptedRaw_orderedCoupling_commonNeighbours_iff D D' hm hr huv
      hξnbr hξv hηv hη hρnbr hρv hτv hτ hlow hμ hν).mp ⟨C0⟩
  · intro hcase
    have C0 := adaptedRaw_orderedCoupling_commonNeighbours_of_tail_le_or_gap
      D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ hlow hμ hν hcase
    exact ⟨LocalOrderedFiberCoupling.rebaseSupportedSample
      (wμ := adaptedRawWeight D) (wν := adaptedRawWeight D')
      (outsideμ := AdaptedSameOutside v) (outsideν := AdaptedSameOutside v)
      (x := ξ) (y := ρ) (x' := σ) (y' := ϖ)
      hsymm htrans hsymm htrans C0 hξσ hρϖ hsource⟩

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

open InfiniteVolume PositiveFiniteLaw

noncomputable section

/-- Lower-source/lower-target: the only bad supported pattern is a valid
source upper candidate together with an invalid target upper candidate,
unless the cross-gap supplies the south-east coupling. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_lower_lower_iff
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hρD : AbsoluteAdaptedCondition D' ρ) (hsource : ξ ≤ ρ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ ρ) ↔
    (AbsoluteAdaptedCondition D η → AbsoluteAdaptedCondition D' τ) ∨ m + 2 ≤ r := by
  exact (nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    (σ := ξ) (ϖ := ρ) D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ
    (Or.inl rfl) (Or.inl rfl) hξD hρD hsource).trans
      (or_congr (optionalLowerMass_target_le_source_iff_of_lower_lower hξD hρD)
        Iff.rfl)

/-- Lower-source/upper-target is unconditional: supported initial
admissibility itself gives the tail comparison, with no endpoint guard. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_lower_upper
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hξD : AbsoluteAdaptedCondition D ξ)
    (hτD : AbsoluteAdaptedCondition D' τ) (hsource : ξ ≤ τ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) ξ τ) := by
  exact (nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    (σ := ξ) (ϖ := τ) D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ
    (Or.inl rfl) (Or.inr rfl) hξD hτD hsource).mpr
      (Or.inl (optionalLowerMass_target_le_source_of_lower_upper hξD hτD))

/-- Upper-source/lower-target is also unconditional: its sampled centre order
is precisely the cross-gap inequality, so every support pattern is coupled. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_upper_lower
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hηD : AbsoluteAdaptedCondition D η)
    (hρD : AbsoluteAdaptedCondition D' ρ) (hsource : η ≤ ρ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) η ρ) := by
  exact (nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    (σ := η) (ϖ := ρ) D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ
    (Or.inr rfl) (Or.inl rfl) hηD hρD hsource).mpr
      (Or.inr (commonNeighbours_gap_of_upper_le_lower hηv hρv hsource))

/-- Upper-source/upper-target: the only bad supported pattern is a valid
target lower candidate together with an invalid source lower candidate,
unless the cross-gap holds. -/
theorem nonempty_adaptedRaw_orderedCoupling_commonNeighbours_upper_upper_iff
    {n : ℕ} [NeZero n]
    {ξ η ρ τ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (D D' : AdaptedBoundaryData n)
    (hm : 2 ≤ m) (hr : 2 ≤ r) (huv : (torusGraph n).Adj u v)
    (hξnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ξ.1 w = m)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hηv : torusHeightAt η.1 v = m + 1)
    (hη : ∀ w : Vertex n, w ≠ v → torusHeightAt η.1 w = torusHeightAt ξ.1 w)
    (hρnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ρ.1 w = r)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hτv : torusHeightAt τ.1 v = r + 1)
    (hτ : ∀ w : Vertex n, w ≠ v → torusHeightAt τ.1 w = torusHeightAt ρ.1 w)
    (hηD : AbsoluteAdaptedCondition D η)
    (hτD : AbsoluteAdaptedCondition D' τ) (hsource : η ≤ τ) :
    Nonempty (LocalOrderedFiberCoupling (adaptedRawWeight D) (adaptedRawWeight D')
      (AdaptedSameOutside v) (AdaptedSameOutside v) η τ) ↔
    (AbsoluteAdaptedCondition D' ρ → AbsoluteAdaptedCondition D ξ) ∨ m + 2 ≤ r := by
  exact (nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
    (σ := η) (ϖ := τ) D D' hm hr huv hξnbr hξv hηv hη hρnbr hρv hτv hτ
    (Or.inr rfl) (Or.inr rfl) hηD hτD hsource).trans
      (or_congr (optionalLowerMass_target_le_source_iff_of_upper_upper hηD hτD)
        Iff.rfl)

/-- The two numerically bad support rows. They are support calculations, not
claimed full-torus profile realizations. -/
theorem supported_commonNeighbour_bad_support_traces :
    ¬ optionalLowerMass True False ≤ optionalLowerMass True True ∧
    ¬ optionalLowerMass True True ≤ optionalLowerMass False True := by
  norm_num [optionalLowerMass]

end
end SquareIce.TorusLimit

namespace SquareIce.TorusLimit

/-- In the absence of a cross-gap, an ordered sampled common-neighbour pair
has either equal common-neighbour heights or heights differing by exactly one.
The lower-source/upper-target orientation is included. -/
lemma commonNeighbours_eq_or_adjacent_of_ordered_sample_of_not_gap
    {n : ℕ} [NeZero n]
    {ξ ρ σ ϖ : NonnegativeTorusHeight n} {v u : Vertex n} {m r : ℤ}
    (huv : (torusGraph n).Adj u v)
    (hξv : torusHeightAt ξ.1 v = m - 1)
    (hρv : torusHeightAt ρ.1 v = r - 1)
    (hσnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt σ.1 w = m)
    (hϖnbr : ∀ w : Vertex n, (torusGraph n).Adj w v → torusHeightAt ϖ.1 w = r)
    (hσξ : ∀ w : Vertex n, w ≠ v → torusHeightAt σ.1 w = torusHeightAt ξ.1 w)
    (hϖρ : ∀ w : Vertex n, w ≠ v → torusHeightAt ϖ.1 w = torusHeightAt ρ.1 w)
    (hsource : σ ≤ ϖ) (hgap : ¬ m + 2 ≤ r) : r = m ∨ r = m + 1 := by
  have hlow := commonNeighbours_lower_le_lower_of_ordered_sample
    huv hξv hρv hσnbr hϖnbr hσξ hϖρ hsource
  have h := hlow (planeRepresentative v)
  change torusHeightAt ξ.1 v ≤ torusHeightAt ρ.1 v at h
  rw [hξv, hρv] at h
  omega

end SquareIce.TorusLimit

#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_sampled_iff
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_lower_lower_iff
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_lower_upper
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_upper_lower
#print axioms SquareIce.TorusLimit.nonempty_adaptedRaw_orderedCoupling_commonNeighbours_upper_upper_iff
#print axioms SquareIce.TorusLimit.commonNeighbours_eq_or_adjacent_of_ordered_sample_of_not_gap
