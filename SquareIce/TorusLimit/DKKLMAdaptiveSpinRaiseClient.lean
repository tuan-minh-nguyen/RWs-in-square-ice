import SquareIce.TorusLimit.DKKLMAdaptiveSpinRaise

set_option warningAsError true

/-!
# A nonvacuous legal-height client for adaptive spin raising

The old positive finite-spin set contains the two vertices of the upper
width-one path, but neither vertex of the negative path immediately below it.
Adjoining the latter two vertices genuinely changes both spins from negative
to positive. The old and new heights are one-Lipschitz, normalized at zero,
and are exactly the normalized heights of their associated full-plane arrow
environments. The production theorem preserves the literal upper path and
excludes the formerly present negative crossing.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

namespace MonotoneSignedTrace.AdaptiveSpinRaiseClient

open MonotoneSignedTrace AdaptiveSpinRaise
open SquareIce.TorusLimit.AdaptiveStartSideBlocking

/-- Positive even faces in the old height. The separately included origin
normalizes both the old and the new height. -/
def oldPositiveVertices : Finset Lattice := {0, (1, 23), (2, 24)}

/-- The two negative even faces below the retained path which will be raised. -/
def raisedBelowVertices : Finset Lattice := {(1, 21), (2, 22)}

/-- The geometric columns of the retained positive upper path. -/
def clientUpperY : Fin 2 → ℤ := fun i => if i = 0 then 23 else 24

/-- A positive upper trace on any finite-spin height containing its two
vertices. -/
noncomputable def clientUpperTrace (U : Finset Lattice)
    (h23 : (1, 23) ∈ U) (h24 : (2, 24) ∈ U) :
    MonotoneSignedTrace (finiteEvenSpinHeight U) 0 (1, 23) 1 1 where
  y := clientUpperY
  head := by rfl
  even := by
    intro i
    fin_cases i
    · change EvenFace (1, 23)
      norm_num [EvenFace, Int.even_iff]
    · change EvenFace (2, 24)
      norm_num [EvenFace, Int.even_iff]
  step := by
    intro i
    fin_cases i
    norm_num [clientUpperY]
  spin := by
    intro i
    fin_cases i
    · change evenSpin (finiteEvenSpinHeight U) (1, 23) = 1
      exact (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (by norm_num [EvenFace, Int.even_iff])).mpr h23
    · change evenSpin (finiteEvenSpinHeight U) (2, 24) = 1
      exact (evenSpin_eq_one_finiteEvenSpinHeight_iff
        (by norm_num [EvenFace, Int.even_iff])).mpr h24
  start_progress := by norm_num [crossingProgress, crossingStart]
  support := by
    intro i
    fin_cases i <;>
      norm_num [clientUpperY, mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

/-- The actual old positive trace. -/
noncomputable def oldUpperTrace : MonotoneSignedTrace
    (finiteEvenSpinHeight oldPositiveVertices) 0 (1, 23) 1 1 :=
  clientUpperTrace oldPositiveVertices (by simp [oldPositiveVertices])
    (by simp [oldPositiveVertices])

/-- The trace transported to the raised height; its two spins were already
positive and so remain present. -/
noncomputable def newUpperTrace : MonotoneSignedTrace
    (finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices)) 0 (1, 23) 1 1 :=
  clientUpperTrace (oldPositiveVertices ∪ raisedBelowVertices)
    (by simp [oldPositiveVertices]) (by simp [oldPositiveVertices])

/-- The trace representative is the literal existing upper path. -/
theorem oldUpperTrace_toList : oldUpperTrace.toList = flatOddTopPath := by
  norm_num [oldUpperTrace, clientUpperTrace, MonotoneSignedTrace.toList, vertex,
    clientUpperY, List.ofFn_succ, flatOddTopPath]

/-- At the second column, a trace cannot take the lower branch: that branch
is negative in the old finite-spin height. -/
theorem second_eq_twentyFour_of_oldTrace
    (q : MonotoneSignedTrace (finiteEvenSpinHeight oldPositiveVertices)
      0 (1, 23) 1 1) : q.y 1 = 24 := by
  have hs := q.step (0 : Fin 1)
  have h0 : q.y 0 = 23 := q.head
  change |q.y 1 - q.y 0| = 1 at hs
  rw [h0] at hs
  have hbranches : q.y 1 = 22 ∨ q.y 1 = 24 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs with h | h <;> omega
  rcases hbranches with h22 | h24
  · have hspin := q.spin (1 : Fin 2)
    change evenSpin (finiteEvenSpinHeight oldPositiveVertices)
      ((1, 23).1 + ((1 : Fin 2) : ℤ), q.y 1) = 1 at hspin
    rw [h22] at hspin
    rw [evenSpin_finiteEvenSpinHeight (by norm_num [EvenFace, Int.even_iff])] at hspin
    norm_num [oldPositiveVertices] at hspin
  · exact h24

/-- The displayed path is the old folded greatest monotone trace. -/
theorem oldUpperTrace_eq_globalUpper : globalUpper oldUpperTrace = oldUpperTrace := by
  apply trace_ext
  funext i
  apply le_antisymm
  · have hsecond := second_eq_twentyFour_of_oldTrace (globalUpper oldUpperTrace)
    fin_cases i
    · change (globalUpper oldUpperTrace).y 0 ≤ clientUpperY 0
      rw [(globalUpper oldUpperTrace).head]
      rfl
    · change (globalUpper oldUpperTrace).y 1 ≤ clientUpperY 1
      rw [hsecond]
      rfl
  · exact le_globalUpper oldUpperTrace oldUpperTrace i

/-- Every raised vertex is strictly below the old global upper trace in its
actual progress column. -/
theorem raisedBelowVertices_strictlyBelow :
    ∀ v ∈ raisedBelowVertices,
      v ∈ strictlyBelow (1, 23) (globalUpper oldUpperTrace).y := by
  intro v hv
  rw [oldUpperTrace_eq_globalUpper]
  norm_num [raisedBelowVertices] at hv
  rcases hv with rfl | rfl
  · exact ⟨0, by norm_num, by norm_num [oldUpperTrace, clientUpperTrace, clientUpperY]⟩
  · exact ⟨1, by norm_num, by norm_num [oldUpperTrace, clientUpperTrace, clientUpperY]⟩

/-- **Literal path preservation in the nonvacuous client.** -/
theorem new_globalUpper_toList : (globalUpper newUpperTrace).toList = flatOddTopPath := by
  calc
    (globalUpper newUpperTrace).toList = (globalUpper oldUpperTrace).toList :=
      globalUpper_union_toList_eq oldUpperTrace newUpperTrace
        raisedBelowVertices_strictlyBelow
    _ = oldUpperTrace.toList := by rw [oldUpperTrace_eq_globalUpper]
    _ = flatOddTopPath := oldUpperTrace_toList

/-- The formerly negative next path immediately below the retained path. -/
def oldNextNegativePath : List Lattice := [(1, 21), (2, 22)]

/-- Before raising, this is an actual negative signed-agreement path. -/
theorem oldNextNegativePath_signed : SignedAgreementPath
    (finiteEvenSpinHeight oldPositiveVertices) (-1) oldNextNegativePath := by
  norm_num [oldNextNegativePath, SignedAgreementPath, AgreementDiagonal,
    finiteEvenSpinHeight, oldPositiveVertices, evenSpin, signPow,
    DiagonalAdjacent, EvenFace, Int.even_iff]

/-- Before raising, the negative path is an actual width-one crossing at the
next start index `3`, below the positive start index `1`. -/
theorem oldNextNegativePath_hasPathCrossing : HasPathCrossingAtStartIndex
    (finiteEvenSpinHeight oldPositiveVertices) 0 1 0 (-1) 3 oldNextNegativePath := by
  refine ⟨(1, 21), ⟨(2, 22), ?_, ?_, ?_, ?_, ?_,
    oldNextNegativePath_signed⟩, ?_⟩
  · norm_num [oldNextNegativePath]
  · norm_num [oldNextNegativePath]
  · norm_num [crossingProgress, crossingStart]
  · norm_num [crossingProgress, crossingStart]
  · intro v hv
    norm_num [oldNextNegativePath] at hv
    rcases hv with rfl | rfl <;>
      norm_num [mem_crossingRectangle_iff, crossingProgress, crossingOrder, crossingStart]
  · norm_num [crossingOrder]

/-- After raising, that exact literal negative crossing cannot persist. -/
theorem newNextNegativePath_not_hasPathCrossing : ¬ HasPathCrossingAtStartIndex
    (finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices))
      0 1 0 (-1) 3 oldNextNegativePath := by
  intro h
  exact not_hasPathCrossingAtStartIndex_union_neg_one_meeting_right h
    (v := (1, 21)) (by simp [oldNextNegativePath]) (by simp [raisedBelowVertices])

/-- Both changed vertices undergo a genuine negative-to-positive transition. -/
theorem raisedBelowVertices_spin_raise :
    ∀ v ∈ raisedBelowVertices,
      evenSpin (finiteEvenSpinHeight oldPositiveVertices) v = -1 ∧
        evenSpin (finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices)) v = 1 := by
  intro v hv
  norm_num [raisedBelowVertices] at hv
  rcases hv with rfl | rfl <;>
    apply evenSpin_union_raise_of_mem_right_not_mem_left <;>
      norm_num [oldPositiveVertices, raisedBelowVertices, EvenFace, Int.even_iff]

/-- The old finite-spin height is one-Lipschitz. -/
theorem oldHeight_oneLipschitz : OneLipschitz (finiteEvenSpinHeight oldPositiveVertices) :=
  finiteEvenSpinHeight_oneLipschitz oldPositiveVertices

/-- The raised finite-spin height is one-Lipschitz. -/
theorem newHeight_oneLipschitz :
    OneLipschitz (finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices)) :=
  finiteEvenSpinHeight_oneLipschitz (oldPositiveVertices ∪ raisedBelowVertices)

/-- Both heights vanish at the origin. -/
theorem oldHeight_zero : finiteEvenSpinHeight oldPositiveVertices 0 = 0 :=
  finiteEvenSpinHeight_zero_of_mem (by simp [oldPositiveVertices])

/-- Raising does not move the normalized origin. -/
theorem newHeight_zero :
    finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices) 0 = 0 :=
  finiteEvenSpinHeight_zero_of_mem (by simp [oldPositiveVertices])

/-- The old actual full-plane square-ice arrow environment. -/
noncomputable def oldArrowState : Environment :=
  arrowOfHeight (finiteEvenSpinHeight oldPositiveVertices) oldHeight_oneLipschitz

/-- The raised actual full-plane square-ice arrow environment. -/
noncomputable def newArrowState : Environment :=
  arrowOfHeight (finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices))
    newHeight_oneLipschitz

/-- The old path and spins are read on the normalized height of the actual
arrow state, not on an unrelated finite toy configuration. -/
theorem normalizedHeight_oldArrowState :
    normalizedHeight oldArrowState = finiteEvenSpinHeight oldPositiveVertices :=
  (normalizedHeight_unique oldHeight_zero
    (arrowOfHeight_rep _ oldHeight_oneLipschitz)).symm

/-- The raised path and exclusion are likewise on the normalized height of an
actual full-plane arrow state. -/
theorem normalizedHeight_newArrowState :
    normalizedHeight newArrowState =
      finiteEvenSpinHeight (oldPositiveVertices ∪ raisedBelowVertices) :=
  (normalizedHeight_unique newHeight_zero
    (arrowOfHeight_rep _ newHeight_oneLipschitz)).symm

end MonotoneSignedTrace.AdaptiveSpinRaiseClient

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
