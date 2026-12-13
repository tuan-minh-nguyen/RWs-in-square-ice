import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.List.GetD
import SquareIce.TorusLimit.OrderedPairDecrement
import SquareIce.TorusLimit.HighestOrderedExploration
import SquareIce.TorusLimit.ZeroWindingAdaptiveExteriorDLR
import SquareIce.TorusLimit.WiredRadiusCalibration
import SquareIce.TorusLimit.FiniteDLROpenSupport

/-!
# An actual adaptive start-side blocker for ordered square-ice crossings

After an odd highest-start observation, put the positive spin on every start
vertex strictly below the last observed positive crossing.  A further negative
crossing would have to start at one of these vertices.  This gives a concrete
protective set contained in the odd prefix and disjoint from the next even
prefix.  No fibre-uniform positive-probability estimate is asserted;
the displayed flat example below is atomic only.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set
open SquareIce Environment Environment.Torus

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- The unique lattice vertex at a prescribed crossing-start index. -/
def rectangleStartVertex (x : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ) : Lattice :=
  if d = 0 then (x.1 + (n : ℤ), x.2 + 24 * (n : ℤ) - (k : ℤ))
  else if d = 1 then (x.1 + (k : ℤ) - 24 * (n : ℤ), x.2 + 2 * (n : ℤ))
  else if d = 2 then (x.1 - 2 * (n : ℤ), x.2 + 24 * (n : ℤ) - (k : ℤ))
  else (x.1 + (k : ℤ) - 24 * (n : ℤ), x.2 - (n : ℤ))

/-- The prescribed start vertex has the required progress coordinate. -/
theorem crossingProgress_rectangleStartVertex (x : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ) :
    crossingProgress d (rectangleStartVertex x n d k - x) = crossingStart n d := by
  fin_cases d <;>
    simp [rectangleStartVertex, crossingProgress, crossingStart]

/-- The prescribed start vertex has exactly the requested start index. -/
theorem crossingOrder_rectangleStartVertex (x : Lattice) (n : ℕ) (d : Fin 4) (k : ℕ) :
    crossingOrder d (rectangleStartVertex x n d k - x) + 24 * (n : ℤ) = (k : ℤ) := by
  fin_cases d <;> simp [rectangleStartVertex, crossingOrder] <;> omega

/-- Every in-range start index belongs to the literal crossing rectangle. -/
theorem integerToPlane_rectangleStartVertex_mem {x : Lattice} {n : ℕ} {d : Fin 4} {k : ℕ}
    (hk : k < orderedStartBound n) :
    integerToPlane (rectangleStartVertex x n d k) ∈ crossingRectangle x n d := by
  rw [mem_crossingRectangle_iff]
  rw [crossingProgress_rectangleStartVertex]
  have ho := crossingOrder_rectangleStartVertex x n d k
  unfold orderedStartBound at hk
  constructor
  · omega
  · omega

/-- A crossing at a prescribed start index starts at the canonical vertex. -/
theorem eq_rectangleStartVertex_of_crossesFrom {allowed : ℤ → List Lattice → Prop}
    {x z : Lattice} {n : ℕ} {d : Fin 4} {sign : ℤ} {k : ℕ}
    (hc : CrossesFrom allowed x n d sign z)
    (hi : crossingOrder d (z - x) + 24 * (n : ℤ) = (k : ℤ)) :
    z = rectangleStartVertex x n d k := by
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hc
  fin_cases d <;>
    simp [rectangleStartVertex, crossingProgress, crossingStart, crossingOrder] at * <;>
    apply Prod.ext <;> dsimp <;> omega

end SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- Every start vertex at or after `lower` carries the positive spin. -/
def AllPositiveStartsFrom (h : Lattice → ℤ) (x : Lattice) (n : ℕ) (d : Fin 4)
    (lower : ℕ) : Prop :=
  ∀ k : ℕ, lower ≤ k → k < orderedStartBound n →
    evenSpin h (rectangleStartVertex x n d k) = 1

/-- A negative crossing at an indexed start forces a negative spin at the
corresponding canonical start vertex. -/
theorem evenSpin_rectangleStartVertex_eq_neg_one_of_hasCrossing
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {k : ℕ}
    (hc : HasCrossingAtStartIndex h x n d (-1) k) :
    evenSpin h (rectangleStartVertex x n d k) = -1 := by
  obtain ⟨z, hcross, hindex⟩ := hc
  obtain ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ := hcross
  have hz : z = rectangleStartVertex x n d k :=
    eq_rectangleStartVertex_of_crossesFrom
      ⟨path, w, hhead, hlast, hstart, hend, hsupp, hp⟩ hindex
  rw [← hz]
  exact (List.forall_iff_forall_mem.mp hp.1 z (List.mem_of_head? hhead)).2

/-- Plus spins on a start-side tail rule out every later negative crossing. -/
theorem not_hasCrossingAtStartIndex_of_allPositiveStartsFrom
    {h : Lattice → ℤ} {x : Lattice} {n : ℕ} {d : Fin 4} {lower k : ℕ}
    (hp : AllPositiveStartsFrom h x n d lower) (hk : lower ≤ k)
    (hkbound : k < orderedStartBound n) :
    ¬ HasCrossingAtStartIndex h x n d (-1) k := by
  intro hc
  have hp' := hp k hk hkbound
  have hn := evenSpin_rectangleStartVertex_eq_neg_one_of_hasCrossing hc
  rw [hp'] at hn
  norm_num at hn

/-- The height-level formulation of the protective event after `2*j+1`
highest-start crossings. -/
def adaptiveStartSideBlockData (h : Lattice → ℤ) (x : Lattice) (n : ℕ)
    (d : Fin 4) (j : ℕ) : Prop :=
  2 * j + 1 ≤ (highestStartObservation h x n d 1).length ∧
    AllPositiveStartsFrom h x n d
      ((highestStartObservation h x n d 1).getD (2 * j) 0 + 1)

/-- The concrete protective event after `2*j+1` highest-start crossings.
The cut is the start immediately below the last observed positive crossing. -/
def adaptiveStartSideBlock (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ) : Set Environment :=
  {ω | adaptiveStartSideBlockData (normalizedHeight ω) x n d j}

/-- Every member of the protective event has the preceding odd crossing family. -/
theorem hasOrderedCrossings_odd_of_mem_adaptiveStartSideBlock
    {x : Lattice} {n : ℕ} {d : Fin 4} {j : ℕ} {ω : Environment}
    (hω : ω ∈ adaptiveStartSideBlock x n d j) :
    HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * j + 1) := by
  exact (le_length_highestStartObservation_iff
    (normalizedHeight ω) x n d 1 (2 * j + 1)).mp hω.1

/-- The protective event blocks the next even crossing family. -/
theorem not_hasOrderedCrossings_next_of_mem_adaptiveStartSideBlock
    {x : Lattice} {n : ℕ} {d : Fin 4} {j : ℕ} {ω : Environment}
    (hω : ω ∈ adaptiveStartSideBlock x n d j) :
    ¬ HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1)) := by
  intro hnext
  let h := normalizedHeight ω
  let l := highestStartObservation h x n d 1
  have hlen : 2 * j + 1 ≤ l.length := hω.1
  have hnextlen : 2 * (j + 1) ≤ l.length :=
    (le_length_highestStartObservation_iff h x n d 1 (2 * (j + 1))).mpr hnext
  let ip : Fin l.length := ⟨2 * j, by omega⟩
  let i : Fin l.length := ⟨2 * j + 1, by omega⟩
  have hp : HighestStartPrefixFrom h x n d 1 0 l :=
    (highestStartObservation_spec h x n d 1).2.1
  have hc := hasCrossingAtStartIndex_get_of_highestStartPrefixFrom hp i
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  have hc' : HasCrossingAtStartIndex h x n d (-1) (l.get i) := by
    simpa only [i, Fin.val_mk, hmod, if_false] using hc
  have hip : ip < i := by
    simp only [ip, i, Fin.mk_lt_mk]
    omega
  have hprevnext : l.get ip < l.get i :=
    (sortedLT_of_highestStartPrefixFrom hp).strictMono_get hip
  have hget : l.getD (2 * j) 0 = l.get ip := List.getD_eq_get l 0 ip
  have hlower : l.getD (2 * j) 0 + 1 ≤ l.get i := by
    rw [hget]
    omega
  have hbound : l.get i < orderedStartBound n :=
    lt_orderedStartBound_of_mem_highestStartPrefixFrom hp (List.get_mem l i)
  have hp' : AllPositiveStartsFrom h x n d (l.getD (2 * j) 0 + 1) := hω.2
  exact not_hasCrossingAtStartIndex_of_allPositiveStartsFrom hp' hlower hbound hc'

/-- Set inclusion in the preceding odd-prefix event. -/
theorem adaptiveStartSideBlock_subset_odd (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ) :
    adaptiveStartSideBlock x n d j ⊆
      {ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * j + 1)} :=
  fun _ hω => hasOrderedCrossings_odd_of_mem_adaptiveStartSideBlock hω

/-- Exact deterministic disjointness from the next even-prefix event. -/
theorem disjoint_adaptiveStartSideBlock_next (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ) :
    Disjoint (adaptiveStartSideBlock x n d j)
      {ω | HasOrderedCrossings (normalizedHeight ω) x n d 1 (2 * (j + 1))} := by
  apply Set.disjoint_left.mpr
  intro ω hω hnext
  exact not_hasOrderedCrossings_next_of_mem_adaptiveStartSideBlock hω hnext

end SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- The protective event pulled back to the literal both-zero-winding torus. -/
def zeroWindingAdaptiveStartSideBlock (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) :
    Set (ZeroWindingEnvironment L) :=
  (fun ω : ZeroWindingEnvironment L => periodicLift ω.1) ⁻¹'
    adaptiveStartSideBlock x (crossingN t) d j

/-- Intersecting the protective event with any remote slot gives the exact
inclusion required by the ordered-pair decrement. -/
theorem zeroWindingAdaptiveStartSideBlock_inter_subset_odd_inter
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ)
    (E : Set (ZeroWindingEnvironment L)) (hL : 48 * crossingN t + 1 < L) :
    zeroWindingAdaptiveStartSideBlock L x t d j ∩ E ⊆
      torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * j + 1) ∩ E := by
  intro ω hω
  refine ⟨?_, hω.2⟩
  rw [torusOrderedCrossingEvent_eq_preimage x t d 1 (2 * j + 1) hL]
  exact hasOrderedCrossings_odd_of_mem_adaptiveStartSideBlock hω.1

/-- The same protective event, with any remote slot, is disjoint from the next
literal torus even-prefix event. -/
theorem disjoint_zeroWindingAdaptiveStartSideBlock_inter_next
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ)
    (E : Set (ZeroWindingEnvironment L)) (hL : 48 * crossingN t + 1 < L) :
    Disjoint (zeroWindingAdaptiveStartSideBlock L x t d j ∩ E)
      (torusOrderedCrossingEvent L x (crossingN t) d 1 (2 * (j + 1))) := by
  apply Set.disjoint_left.mpr
  intro ω hω hnext
  have hnext' : ω ∈ (fun ω : ZeroWindingEnvironment L => periodicLift ω.1) ⁻¹'
      orderedCrossingEvent x t d 1 (2 * (j + 1)) := by
    rw [← torusOrderedCrossingEvent_eq_preimage x t d 1 (2 * (j + 1)) hL]
    exact hnext
  exact not_hasOrderedCrossings_next_of_mem_adaptiveStartSideBlock hω.1 hnext'

end SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- Start-side plus conditions depend only on heights in the rectangle. -/
theorem allPositiveStartsFrom_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {lower : ℕ}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    AllPositiveStartsFrom h x n d lower ↔ AllPositiveStartsFrom g x n d lower := by
  constructor
  · intro hh k hlo hk
    unfold evenSpin
    rw [← heq _ (integerToPlane_rectangleStartVertex_mem hk)]
    exact hh k hlo hk
  · intro hg k hlo hk
    unfold evenSpin
    rw [heq _ (integerToPlane_rectangleStartVertex_mem hk)]
    exact hg k hlo hk

/-- The complete protective predicate is rectangle-local, including the choice
of its highest-start cut. -/
theorem adaptiveStartSideBlockData_congr {h g : Lattice → ℤ} {x : Lattice} {n : ℕ}
    {d : Fin 4} {j : ℕ}
    (heq : ∀ v, integerToPlane v ∈ crossingRectangle x n d → h v = g v) :
    adaptiveStartSideBlockData h x n d j ↔ adaptiveStartSideBlockData g x n d j := by
  unfold adaptiveStartSideBlockData
  rw [highestStartObservation_congr heq]
  apply and_congr_right
  intro _
  exact allPositiveStartsFrom_congr heq

/-- The actual protective event is clopen on square-ice environments. -/
theorem isClopen_adaptiveStartSideBlock (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ) :
    IsClopen (adaptiveStartSideBlock x n d j) := by
  let box := centeredFaceBox x (24 * n)
  let extend (a : box → ℤ) (v : Lattice) := if hv : v ∈ box then a ⟨v, hv⟩ else 0
  let cells : Set (box → ℤ) := {a | adaptiveStartSideBlockData (extend a) x n d j}
  have hrestrict : Continuous (fun ω : Environment =>
      fun v : box => normalizedHeight ω v) :=
    continuous_pi (fun v => TorusLimit.continuous_normalizedHeight_int v)
  have heq : adaptiveStartSideBlock x n d j =
      (fun ω : Environment => fun v : box => normalizedHeight ω v) ⁻¹' cells := by
    ext ω
    change adaptiveStartSideBlockData (normalizedHeight ω) x n d j ↔
      adaptiveStartSideBlockData
        (extend (fun v : box => normalizedHeight ω v)) x n d j
    apply adaptiveStartSideBlockData_congr
    intro v hv
    have hb : v ∈ box := mem_centeredFaceBox_of_mem_crossingRectangle hv
    simp only [extend, dif_pos hb]
  rw [heq]
  exact (isClopen_discrete cells).preimage hrestrict

/-- Measurability of the full-plane protective event. -/
theorem measurableSet_adaptiveStartSideBlock (x : Lattice) (n : ℕ) (d : Fin 4) (j : ℕ) :
    MeasurableSet (adaptiveStartSideBlock x n d j) :=
  (isClopen_adaptiveStartSideBlock x n d j).2.measurableSet

/-- Every subset of the discrete finite torus carrier is measurable, including
this concrete protective event. -/
theorem measurableSet_zeroWindingAdaptiveStartSideBlock (L : ℕ) [NeZero L]
    [Nonempty (ZeroWindingEnvironment L)] (x : Lattice) (t : ℝ) (d : Fin 4) (j : ℕ) :
    MeasurableSet (zeroWindingAdaptiveStartSideBlock L x t d j) :=
  MeasurableSet.of_discrete

end SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- A positive fibre decrement cannot be proved when the odd event, the next
even event and the remote event are all frozen-exterior stable and the sampled
point already belongs to the next even event. -/
theorem delta_nonpos_of_fiberwise_block_of_exteriorStable_next
    {L : ℕ} [NeZero L] [Nonempty (ZeroWindingEnvironment L)]
    (D : Set Lattice) (O N E B : Set (ZeroWindingEnvironment L)) (δ : ℝ)
    (hO : ZeroWindingExteriorStable D O) (hN : ZeroWindingExteriorStable D N)
    (hE : ZeroWindingExteriorStable D E) (hNO : N ⊆ O) (hBN : Disjoint B N)
    (hlocal : ∀ η : ZeroWindingEnvironment L,
      δ * (zeroWindingExteriorConditionalLaw L D η).toMeasure.real (O ∩ E) ≤
        (zeroWindingExteriorConditionalLaw L D η).toMeasure.real B)
    {ω : ZeroWindingEnvironment L} (hωN : ω ∈ N) (hωE : ω ∈ E) : δ ≤ 0 := by
  let κ := (zeroWindingExteriorConditionalLaw L D ω).toMeasure
  have hωO : ω ∈ O := hNO hωN
  have hOone : κ (O ∩ E) = 1 := by
    apply (PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete).2
    intro η hη
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw L D ω η hη
    exact ⟨(hO hrel).mp hωO, (hE hrel).mp hωE⟩
  have hBzero : κ B = 0 := by
    apply (PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete).2
    apply Set.disjoint_left.mpr
    intro η hη hηB
    have hrel := sameZeroWindingExterior_of_mem_support_conditionalLaw L D ω η hη
    have hηN : η ∈ N := (hN hrel).mp hωN
    exact Set.disjoint_left.mp hBN hηB hηN
  have hOreal : κ.real (O ∩ E) = 1 := by simp [Measure.real, hOone]
  have hBreal : κ.real B = 0 := by simp [Measure.real, hBzero]
  have hd := hlocal ω
  change δ * κ.real (O ∩ E) ≤ κ.real B at hd
  rw [hOreal, hBreal, mul_one] at hd
  exact hd

end SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace SquareIce.TorusLimit.AdaptiveStartSideBlocking

open Components InfiniteVolume EnvironmentCompact OrderedRectangleCrossings
open SquareIce.TorusLimit.OrderedPairDecrement

/-- On the canonical flat-odd height, every face has selected spin plus. -/
theorem flatOdd_evenSpin_apply (z : Lattice) : evenSpin flatOddHeight z = 1 := by
  unfold evenSpin
  rw [flatOddHeight_apply]
  split_ifs <;> norm_num [signPow]

/-- A width-one positive east crossing on the flat-odd height. -/
def flatOddPlusPath : List Lattice := [(1, -1), (2, 0)]

/-- The displayed path is an actual positive signed agreement path. -/
theorem flatOddPlusPath_signed : SignedAgreementPath flatOddHeight 1 flatOddPlusPath := by
  norm_num [flatOddPlusPath, SignedAgreementPath, AgreementDiagonal,
    flatOddHeight_apply, evenSpin, signPow, DiagonalAdjacent, EvenFace]

/-- The displayed path crosses the literal width-one east rectangle. -/
theorem flatOddPlusPath_crosses :
    CrossesFrom (SignedAgreementPath flatOddHeight) 0 1 0 1 (1, -1) := by
  refine ⟨flatOddPlusPath, (2, 0), by norm_num [flatOddPlusPath],
    by norm_num [flatOddPlusPath], ?_, ?_, ?_, flatOddPlusPath_signed⟩
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [flatOddPlusPath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

/-- The flat-odd height has an ordered positive crossing of length one. -/
theorem flatOdd_hasOrderedCrossings_one :
    HasOrderedCrossings flatOddHeight 0 1 0 1 1 := by
  rw [← hasOrderedCrossingIndices_iff]
  refine ⟨fun _ => 25, ?_, ?_⟩
  · intro a b hab
    have heq : a = b := Subsingleton.elim _ _
    subst b
    exact (lt_irrefl _ hab).elim
  · intro i
    fin_cases i
    exact ⟨by norm_num [orderedStartBound],
      ⟨(1, -1), flatOddPlusPath_crosses, by norm_num [crossingOrder]⟩⟩

/-- The first protective predicate is inhabited by the flat-odd height. -/
theorem flatOdd_adaptiveStartSideBlockData_zero :
    adaptiveStartSideBlockData flatOddHeight 0 1 0 0 := by
  constructor
  · exact (le_length_highestStartObservation_iff flatOddHeight 0 1 0 1 1).mpr
      flatOdd_hasOrderedCrossings_one
  · intro k hk hbound
    exact flatOdd_evenSpin_apply _

/-- An actual both-zero-winding period-64 representative of the flat-odd height. -/
noncomputable def flatBlockState : ZeroWindingEnvironment 64 :=
  zeroWindingEnvironmentOfHeight 64 (flatOddTorusHeight 32)

local instance flatBlockStateNonempty : Nonempty (ZeroWindingEnvironment 64) :=
  ⟨flatBlockState⟩

/-- The first torus blocker contains the actual flat-odd state at the exact
scale `crossingN 8 = 1`. -/
theorem flatBlockState_mem_zeroWindingAdaptiveStartSideBlock :
    flatBlockState ∈ zeroWindingAdaptiveStartSideBlock 64 0 8 0 0 := by
  change adaptiveStartSideBlockData
    (normalizedHeight (periodicLift flatBlockState.1)) 0 (crossingN 8) 0 0
  rw [show crossingN (8 : ℝ) = 1 by norm_num [crossingN]]
  have hlift : periodicLift flatBlockState.1 =
      torusHeightEnvironment (flatOddTorusHeight 32) :=
    torusHeightEnvironment_eq_periodicLift 64 (flatOddTorusHeight 32)
  rw [hlift, normalizedHeight_torusHeightEnvironment]
  exact flatOdd_adaptiveStartSideBlockData_zero

/-- In particular, the actual first blocker is nonempty on the period-64
both-zero-winding carrier. -/
theorem nonempty_zeroWindingAdaptiveStartSideBlock_flat :
    (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0).Nonempty :=
  ⟨flatBlockState, flatBlockState_mem_zeroWindingAdaptiveStartSideBlock⟩

/-- The flat atom gives strictly positive normalized finite-volume mass.
This is atomic positivity only, not a fibre-uniform ratio. -/
theorem measureReal_zeroWindingAdaptiveStartSideBlock_flat_pos :
    0 < (zeroWindingMeasure 64).real
      (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0) := by
  have hp : 0 < zeroWindingMeasure 64
      (zeroWindingAdaptiveStartSideBlock 64 0 8 0 0) :=
    zeroWindingMeasure_pos_of_nonempty 64 nonempty_zeroWindingAdaptiveStartSideBlock_flat
  exact ENNReal.toReal_pos (ne_of_gt hp) (measure_ne_top _ _)

end SquareIce.TorusLimit.AdaptiveStartSideBlocking
