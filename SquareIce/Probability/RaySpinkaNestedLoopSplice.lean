import SquareIce.Probability.RaySpinkaActualReflection

/-!
# Common-interior height splices across certified Ray--Spinka loops

This module supplies the deterministic common-interior step behind a successful
Ray--Spinka loop coupling.  If two unit-step heights agree on a certified
separating circuit, either height can be inserted inside the enclosure while
the other is retained outside.  The sharp boundary lemma from
`RaySpinkaActualReflection` shows that every edge crossing the enclosure has
its enclosed endpoint on the circuit, so the splice is again a unit-step
height.

A two-sided version inserts one donor into two possibly different exterior
heights.  The two outputs agree on the whole enclosure and retain their
respective exterior values.  The construction also iterates through a nested
inner loop: the resulting fields use the core donor inside the inner enclosure,
the annulus donor between the loops, and the original exterior outside the
outer loop.  They agree throughout the outer enclosure.

The final theorems specialize this to the literal `CommonZeroHeightLoop`
successful state.  No probability-law preservation, FKG domination,
loop-existence estimate, all-region parallel coupling, or power-law mixing is
asserted.  Those require the domain--Markov and statistical inputs separately.
-/

namespace SquareIce.RaySpinka

noncomputable section

local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Insert `inner` on `R` and retain `outer` elsewhere. -/
def spliceHeightWithin (R : Finset (ℤ × ℤ)) (inner outer : ℤ × ℤ → ℤ)
    (z : ℤ × ℤ) : ℤ :=
  if z ∈ R then inner z else outer z

@[simp] lemma spliceHeightWithin_of_mem {R : Finset (ℤ × ℤ)}
    {inner outer : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ R) :
    spliceHeightWithin R inner outer z = inner z := by
  simp [spliceHeightWithin, hz]

@[simp] lemma spliceHeightWithin_of_not_mem {R : Finset (ℤ × ℤ)}
    {inner outer : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∉ R) :
    spliceHeightWithin R inner outer z = outer z := by
  simp [spliceHeightWithin, hz]

/-- A common circuit value is exactly the compatibility needed to splice two
unit-step heights across a certified level loop. -/
theorem isHeight_spliceHeightWithin {v : ℤ × ℤ} {q : ℤ}
    {certificateHeight : ℤ × ℤ → ℤ} (γ : CertifiedLevelLoop certificateHeight v q)
    {inner outer : ℤ × ℤ → ℤ}
    (hinner : IsHeight inner) (houter : IsHeight outer)
    (hcircuit : ∀ z ∈ γ.circuit, inner z = outer z) :
    IsHeight (spliceHeightWithin γ.enclosed inner outer) := by
  rw [isHeight_iff_adjacent] at hinner houter ⊢
  intro z w hzw
  by_cases hz : z ∈ γ.enclosed <;> by_cases hw : w ∈ γ.enclosed
  · simpa only [spliceHeightWithin_of_mem hz, spliceHeightWithin_of_mem hw]
      using hinner z w hzw
  · have hzc : z ∈ γ.circuit := mem_circuit_of_adjacent_not_mem hz hw hzw
    rw [spliceHeightWithin_of_mem hz, spliceHeightWithin_of_not_mem hw, hcircuit z hzc]
    exact houter z w hzw
  · have hwc : w ∈ γ.circuit :=
      mem_circuit_of_adjacent_not_mem hw hz (coloringAdjacent_symm hzw)
    rw [spliceHeightWithin_of_not_mem hz, spliceHeightWithin_of_mem hw, hcircuit w hwc]
    exact houter z w hzw
  · simpa only [spliceHeightWithin_of_not_mem hz, spliceHeightWithin_of_not_mem hw]
      using houter z w hzw

/-- Insert one common interior donor into two exterior heights. -/
def commonInteriorHeightPair (R : Finset (ℤ × ℤ))
    (donor left right : ℤ × ℤ → ℤ) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) :=
  (spliceHeightWithin R donor left, spliceHeightWithin R donor right)

/-- Both members of the common-interior pair equal the donor on its region. -/
theorem commonInteriorHeightPair_eq_donor_of_mem {R : Finset (ℤ × ℤ)}
    {donor left right : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ R) :
    (commonInteriorHeightPair R donor left right).1 z = donor z ∧
      (commonInteriorHeightPair R donor left right).2 z = donor z := by
  simp [commonInteriorHeightPair, hz]

/-- The two spliced heights agree at every point of the common region. -/
theorem commonInteriorHeightPair_agree_of_mem {R : Finset (ℤ × ℤ)}
    {donor left right : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∈ R) :
    (commonInteriorHeightPair R donor left right).1 z =
      (commonInteriorHeightPair R donor left right).2 z := by
  rw [(commonInteriorHeightPair_eq_donor_of_mem (R := R)
    (donor := donor) (left := left) (right := right) hz).1,
    (commonInteriorHeightPair_eq_donor_of_mem (R := R)
      (donor := donor) (left := left) (right := right) hz).2]

/-- Outside the common region the pair retains the two original heights. -/
theorem commonInteriorHeightPair_eq_exterior_of_not_mem {R : Finset (ℤ × ℤ)}
    {donor left right : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∉ R) :
    (commonInteriorHeightPair R donor left right).1 z = left z ∧
      (commonInteriorHeightPair R donor left right).2 z = right z := by
  simp [commonInteriorHeightPair, hz]

/-- Compatibility of the donor with both exteriors on the circuit makes both
members of the common-interior pair genuine unit-step heights. -/
theorem isHeight_commonInteriorHeightPair {v : ℤ × ℤ} {q : ℤ} {left : ℤ × ℤ → ℤ}
    (γ : CertifiedLevelLoop left v q) {donor right : ℤ × ℤ → ℤ}
    (hdonor : IsHeight donor) (hleft : IsHeight left) (hright : IsHeight right)
    (hdonor_left : ∀ z ∈ γ.circuit, donor z = left z)
    (hdonor_right : ∀ z ∈ γ.circuit, donor z = right z) :
    IsHeight (commonInteriorHeightPair γ.enclosed donor left right).1 ∧
      IsHeight (commonInteriorHeightPair γ.enclosed donor left right).2 := by
  exact ⟨isHeight_spliceHeightWithin γ hdonor hleft hdonor_left,
    isHeight_spliceHeightWithin γ hdonor hright hdonor_right⟩

/-- Iterate a common-interior splice through an inner and an outer region. -/
def nestedLoopSpliceHeight (outer inner : Finset (ℤ × ℤ))
    (annulus core exterior : ℤ × ℤ → ℤ) : ℤ × ℤ → ℤ :=
  spliceHeightWithin inner core (spliceHeightWithin outer annulus exterior)

/-- On the core region the iterated splice is exactly the core donor. -/
@[simp] theorem nestedLoopSpliceHeight_of_mem_inner
    {outer inner : Finset (ℤ × ℤ)} {annulus core exterior : ℤ × ℤ → ℤ}
    {z : ℤ × ℤ} (hz : z ∈ inner) :
    nestedLoopSpliceHeight outer inner annulus core exterior z = core z := by
  simp [nestedLoopSpliceHeight, hz]

/-- Between the two nested regions the iterated splice is the annulus donor. -/
@[simp] theorem nestedLoopSpliceHeight_of_mem_outer_not_mem_inner
    {outer inner : Finset (ℤ × ℤ)} {annulus core exterior : ℤ × ℤ → ℤ}
    {z : ℤ × ℤ} (hzouter : z ∈ outer) (hzinner : z ∉ inner) :
    nestedLoopSpliceHeight outer inner annulus core exterior z = annulus z := by
  simp [nestedLoopSpliceHeight, hzouter, hzinner]

/-- Outside the outer region the iterated splice retains the original height. -/
@[simp] theorem nestedLoopSpliceHeight_of_not_mem_outer
    {outer inner : Finset (ℤ × ℤ)} (hinner : inner ⊆ outer)
    {annulus core exterior : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∉ outer) :
    nestedLoopSpliceHeight outer inner annulus core exterior z = exterior z := by
  have hzinner : z ∉ inner := fun hmem => hz (hinner hmem)
  simp [nestedLoopSpliceHeight, hz, hzinner]

/-- Apply the same nested core and annulus donors to two exterior heights. -/
def nestedCommonInteriorHeightPair (outer inner : Finset (ℤ × ℤ))
    (annulus core left right : ℤ × ℤ → ℤ) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) :=
  (nestedLoopSpliceHeight outer inner annulus core left,
    nestedLoopSpliceHeight outer inner annulus core right)

/-- Both nested splices use the core donor inside the inner loop. -/
theorem nestedCommonInteriorHeightPair_eq_core_of_mem
    {outer inner : Finset (ℤ × ℤ)} {annulus core left right : ℤ × ℤ → ℤ}
    {z : ℤ × ℤ} (hz : z ∈ inner) :
    (nestedCommonInteriorHeightPair outer inner annulus core left right).1 z = core z ∧
      (nestedCommonInteriorHeightPair outer inner annulus core left right).2 z = core z := by
  simp [nestedCommonInteriorHeightPair, hz]

/-- Both nested splices use the annulus donor between the two loops. -/
theorem nestedCommonInteriorHeightPair_eq_annulus_of_mem
    {outer inner : Finset (ℤ × ℤ)} {annulus core left right : ℤ × ℤ → ℤ}
    {z : ℤ × ℤ} (hzouter : z ∈ outer) (hzinner : z ∉ inner) :
    (nestedCommonInteriorHeightPair outer inner annulus core left right).1 z = annulus z ∧
      (nestedCommonInteriorHeightPair outer inner annulus core left right).2 z = annulus z := by
  simp [nestedCommonInteriorHeightPair, hzouter, hzinner]

/-- Outside the outer loop the nested pair keeps its two distinct exteriors. -/
theorem nestedCommonInteriorHeightPair_eq_exterior_of_not_mem
    {outer inner : Finset (ℤ × ℤ)} (hinner : inner ⊆ outer)
    {annulus core left right : ℤ × ℤ → ℤ} {z : ℤ × ℤ} (hz : z ∉ outer) :
    (nestedCommonInteriorHeightPair outer inner annulus core left right).1 z = left z ∧
      (nestedCommonInteriorHeightPair outer inner annulus core left right).2 z = right z := by
  change nestedLoopSpliceHeight outer inner annulus core left z = left z ∧
    nestedLoopSpliceHeight outer inner annulus core right z = right z
  exact ⟨nestedLoopSpliceHeight_of_not_mem_outer hinner hz,
    nestedLoopSpliceHeight_of_not_mem_outer hinner hz⟩

/-- The two nested splices agree on the entire outer enclosure, including both
its core and its annulus. -/
theorem nestedCommonInteriorHeightPair_agree_of_mem_outer
    {outer inner : Finset (ℤ × ℤ)} {annulus core left right : ℤ × ℤ → ℤ}
    {z : ℤ × ℤ} (hz : z ∈ outer) :
    (nestedCommonInteriorHeightPair outer inner annulus core left right).1 z =
      (nestedCommonInteriorHeightPair outer inner annulus core left right).2 z := by
  by_cases hzinner : z ∈ inner
  · rw [(nestedCommonInteriorHeightPair_eq_core_of_mem
      (outer := outer) (inner := inner) (annulus := annulus) (core := core)
      (left := left) (right := right) hzinner).1,
      (nestedCommonInteriorHeightPair_eq_core_of_mem
        (outer := outer) (inner := inner) (annulus := annulus) (core := core)
        (left := left) (right := right) hzinner).2]
  · rw [(nestedCommonInteriorHeightPair_eq_annulus_of_mem
      (outer := outer) (inner := inner) (annulus := annulus) (core := core)
      (left := left) (right := right) hz hzinner).1,
      (nestedCommonInteriorHeightPair_eq_annulus_of_mem
        (outer := outer) (inner := inner) (annulus := annulus) (core := core)
        (left := left) (right := right) hz hzinner).2]

/-- Circuit compatibility at both loops makes both iterated splices unit-step
heights.  The inner circuit lies in the outer enclosure, so the intermediate
height there is exactly the annulus donor. -/
theorem isHeight_nestedCommonInteriorHeightPair
    {v : ℤ × ℤ} {q q' : ℤ} {left middle : ℤ × ℤ → ℤ}
    (outer : CertifiedLevelLoop left v q) (inner : CertifiedLevelLoop middle v q')
    (hinner : inner.enclosed ⊆ outer.enclosed)
    {annulus core right : ℤ × ℤ → ℤ}
    (hannulus : IsHeight annulus) (hcore : IsHeight core)
    (hleft : IsHeight left) (hright : IsHeight right)
    (hannulus_left : ∀ z ∈ outer.circuit, annulus z = left z)
    (hannulus_right : ∀ z ∈ outer.circuit, annulus z = right z)
    (hcore_annulus : ∀ z ∈ inner.circuit, core z = annulus z) :
    IsHeight (nestedCommonInteriorHeightPair outer.enclosed inner.enclosed
      annulus core left right).1 ∧
    IsHeight (nestedCommonInteriorHeightPair outer.enclosed inner.enclosed
      annulus core left right).2 := by
  have hleftOuter : IsHeight (spliceHeightWithin outer.enclosed annulus left) :=
    isHeight_spliceHeightWithin outer hannulus hleft hannulus_left
  have hrightOuter : IsHeight (spliceHeightWithin outer.enclosed annulus right) :=
    isHeight_spliceHeightWithin outer hannulus hright hannulus_right
  have hcore_leftOuter : ∀ z ∈ inner.circuit,
      core z = spliceHeightWithin outer.enclosed annulus left z := by
    intro z hz
    rw [spliceHeightWithin_of_mem (hinner (inner.circuit_subset z hz))]
    exact hcore_annulus z hz
  have hcore_rightOuter : ∀ z ∈ inner.circuit,
      core z = spliceHeightWithin outer.enclosed annulus right z := by
    intro z hz
    rw [spliceHeightWithin_of_mem (hinner (inner.circuit_subset z hz))]
    exact hcore_annulus z hz
  exact ⟨isHeight_spliceHeightWithin inner hcore hleftOuter hcore_leftOuter,
    isHeight_spliceHeightWithin inner hcore hrightOuter hcore_rightOuter⟩

/-- The nested pair agrees at the target surrounded by the outer certified
loop. -/
theorem nestedCommonInteriorHeightPair_target
    {v : ℤ × ℤ} {q : ℤ} {left : ℤ × ℤ → ℤ}
    (outer : CertifiedLevelLoop left v q)
    {inner : Finset (ℤ × ℤ)} {annulus core right : ℤ × ℤ → ℤ} :
    (nestedCommonInteriorHeightPair outer.enclosed inner annulus core left right).1 v =
      (nestedCommonInteriorHeightPair outer.enclosed inner annulus core left right).2 v :=
  nestedCommonInteriorHeightPair_agree_of_mem_outer outer.target_mem

private lemma commonZeroHeightLoop_data {v : ℤ × ℤ} {new : AdaptiveLoopState v}
    {h h' : ℤ × ℤ → ℤ} (hs : CommonZeroHeightLoop new h h') :
    ∃ γ : CertifiedLevelLoop h v 6,
      new.unprimed = γ.enclosed ∧ v ∈ γ.enclosed ∧
        ∀ z ∈ γ.circuit, h z = 0 ∧ h' z = 0 := by
  obtain ⟨C, hC, _houter, _hprime, hunprimed, _hsuccess, hzero⟩ := hs
  let γ := outermostEnclosedLoop C hC
  exact ⟨γ, hunprimed, γ.target_mem, hzero⟩

/-- The successful-state target belongs to the common enclosed region. -/
theorem commonZeroHeightLoop_target_mem_unprimed {v : ℤ × ℤ}
    {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') : v ∈ new.unprimed := by
  obtain ⟨γ, hunprimed, hv, _hzero⟩ := commonZeroHeightLoop_data hs
  rw [hunprimed]
  exact hv

/-- On a literal common-zero-loop success, insert the second height into the
first one on the selected common enclosure; the second output is unchanged. -/
def commonZeroHeightPair {v : ℤ × ℤ} (new : AdaptiveLoopState v)
    (h h' : ℤ × ℤ → ℤ) : (ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ) :=
  commonInteriorHeightPair new.unprimed h' h h'

/-- Both coordinates of the successful-state splice are genuine heights. -/
theorem isHeight_commonZeroHeightPair {v : ℤ × ℤ} {new : AdaptiveLoopState v}
    {h h' : ℤ × ℤ → ℤ} (hs : CommonZeroHeightLoop new h h')
    (hh : IsHeight h) (hh' : IsHeight h') :
    IsHeight (commonZeroHeightPair new h h').1 ∧
      IsHeight (commonZeroHeightPair new h h').2 := by
  obtain ⟨γ, hunprimed, _hv, hzero⟩ := commonZeroHeightLoop_data hs
  rw [commonZeroHeightPair, hunprimed]
  exact isHeight_commonInteriorHeightPair γ hh' hh hh'
    (fun z hz => (hzero z hz).2.trans (hzero z hz).1.symm)
    (fun _ _ => rfl)

/-- The successful-state outputs agree everywhere on its selected enclosure. -/
theorem commonZeroHeightPair_agree_of_mem {v : ℤ × ℤ} {new : AdaptiveLoopState v}
    {h h' : ℤ × ℤ → ℤ} (hs : CommonZeroHeightLoop new h h')
    {z : ℤ × ℤ} (hz : z ∈ new.unprimed) :
    (commonZeroHeightPair new h h').1 z = (commonZeroHeightPair new h h').2 z := by
  obtain ⟨γ, hunprimed, _hv, _hzero⟩ := commonZeroHeightLoop_data hs
  rw [commonZeroHeightPair, hunprimed]
  exact commonInteriorHeightPair_agree_of_mem (hunprimed ▸ hz)

/-- In particular, a successful common-zero-loop state forces height agreement
at its target vertex in the spliced outputs. -/
theorem commonZeroHeightPair_target {v : ℤ × ℤ} {new : AdaptiveLoopState v}
    {h h' : ℤ × ℤ → ℤ} (hs : CommonZeroHeightLoop new h h') :
    (commonZeroHeightPair new h h').1 v = (commonZeroHeightPair new h h').2 v :=
  commonZeroHeightPair_agree_of_mem hs (commonZeroHeightLoop_target_mem_unprimed hs)

/-- The two output colours agree on the entire selected enclosure. -/
theorem commonZeroHeightPair_color_agree_of_mem {v : ℤ × ℤ}
    {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ}
    (hs : CommonZeroHeightLoop new h h') {z : ℤ × ℤ} (hz : z ∈ new.unprimed) :
    (((commonZeroHeightPair new h h').1 z : ℤ) : ZMod 3) =
      (((commonZeroHeightPair new h h').2 z : ℤ) : ZMod 3) := by
  rw [commonZeroHeightPair_agree_of_mem hs hz]

/-- Outside the selected enclosure, the successful pair retains the original
left and right heights respectively. -/
theorem commonZeroHeightPair_eq_exterior_of_not_mem {v : ℤ × ℤ}
    {new : AdaptiveLoopState v} {h h' : ℤ × ℤ → ℤ} {z : ℤ × ℤ}
    (hz : z ∉ new.unprimed) :
    (commonZeroHeightPair new h h').1 z = h z ∧
      (commonZeroHeightPair new h h').2 z = h' z := by
  exact commonInteriorHeightPair_eq_exterior_of_not_mem hz

end

end SquareIce.RaySpinka
