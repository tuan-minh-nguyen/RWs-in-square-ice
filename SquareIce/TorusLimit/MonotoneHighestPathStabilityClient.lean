import SquareIce.TorusLimit.MonotoneHighestPathStability

set_option warningAsError true

/-!
# A changed-height client for monotone highest-path stability

The upper of the two width-one flat crossings is a monotone trace and is the
greatest trace at its start.  Changing the single even face `(1,21)` from
height zero to height two leaves the heights on and above that trace fixed.
Consequently the folded greatest trace after this genuine change has exactly
the old path `[(1,23), (2,24)]`.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings
open SquareIce.TorusLimit.AdaptiveStartSideBlocking

namespace MonotoneHighestPathStabilityClient

open MonotoneSignedTrace

/-- Column heights of the upper width-one flat crossing. -/
def flatUpperY : Fin 2 → ℤ := fun i => if i = 0 then 23 else 24

/-- The explicit monotone trace with list representative
`[(1,23), (2,24)]`. -/
def flatUpperTrace : MonotoneSignedTrace flatOddHeight 0 (1, 23) 1 1 where
  y := flatUpperY
  head := by rfl
  even := by
    intro i
    fin_cases i <;> norm_num [flatUpperY, EvenFace, Int.even_iff]
  step := by
    intro i
    fin_cases i; norm_num [flatUpperY]
  spin := by
    intro i
    fin_cases i <;> norm_num [flatUpperY, flatOdd_evenSpin_apply]
  start_progress := by
    norm_num [crossingProgress, crossingStart]
  support := by
    intro i
    fin_cases i <;>
      norm_num [flatUpperY, mem_crossingRectangle_iff, crossingProgress,
        crossingOrder, crossingStart]

/-- Its list representative is precisely the already existing flat upper
path. -/
theorem flatUpperTrace_toList : flatUpperTrace.toList = flatOddTopPath := by
  norm_num [flatUpperTrace, MonotoneSignedTrace.toList, vertex, flatUpperY,
    List.ofFn_succ, flatOddTopPath]

/-- Every monotone trace at the same start is below the explicit upper one. -/
theorem le_flatUpperTrace (q : MonotoneSignedTrace flatOddHeight 0 (1, 23) 1 1)
    (i : Fin 2) : q.y i ≤ flatUpperTrace.y i := by
  have h0 : q.y 0 = 23 := q.head
  have hs := q.step (0 : Fin 1)
  change |q.y 1 - q.y 0| = 1 at hs
  rw [h0] at hs
  have hq1 : q.y 1 = 22 ∨ q.y 1 = 24 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs with h | h <;> omega
  fin_cases i
  · change q.y 0 ≤ 23
    exact le_of_eq h0
  · change q.y 1 ≤ 24
    omega

/-- The explicit upper trace is the global pointwise maximum. -/
theorem flatUpperTrace_eq_globalUpper :
    globalUpper flatUpperTrace = flatUpperTrace := by
  apply trace_ext
  funext i
  apply le_antisymm
  · exact le_flatUpperTrace (globalUpper flatUpperTrace) i
  · exact le_globalUpper flatUpperTrace flatUpperTrace i

/-- The unique changed point: it will receive height two rather than zero. -/
def scarPoint : Lattice := (1, 21)

/-- A genuine single-site height change, with no periodic copies. -/
noncomputable def singleScarHeight (v : Lattice) : ℤ :=
  if v = scarPoint then 2 else flatOddHeight v

/-- The changed point has the required original and new heights. -/
theorem flatOddHeight_scarPoint : flatOddHeight scarPoint = 0 := by
  norm_num [scarPoint, flatOddHeight_apply, EvenFace, Int.even_iff]

theorem singleScarHeight_scarPoint : singleScarHeight scarPoint = 2 := by
  simp [singleScarHeight]

/-- The changed point is strictly below the old global upper trace. -/
theorem scarPoint_strictlyBelow :
    scarPoint ∈ strictlyBelow (1, 23) (globalUpper flatUpperTrace).y := by
  refine ⟨0, ?_, ?_⟩
  · norm_num [scarPoint]
  · rw [flatUpperTrace_eq_globalUpper]
    norm_num [scarPoint, flatUpperTrace, flatUpperY]

/-- Every vertex on or above the old trace is unchanged by the single scar. -/
theorem flatOdd_eq_singleScar_on_upper (v : Lattice)
    (hv : v ∈ upperExterior (1, 23) (globalUpper flatUpperTrace).y) :
    flatOddHeight v = singleScarHeight v := by
  by_cases hvs : v = scarPoint
  · subst v
    exact ((mem_upperExterior_iff_not_strictlyBelow _ _ _).mp hv
      scarPoint_strictlyBelow).elim
  · simp [singleScarHeight, hvs]

/-- The old upper trace, read directly on the scarred height. -/
noncomputable def scarFlatUpperTrace :
    MonotoneSignedTrace singleScarHeight 0 (1, 23) 1 1 :=
  transportOfEqOnUpper flatUpperTrace (by
    rw [← flatUpperTrace_eq_globalUpper]
    exact flatOdd_eq_singleScar_on_upper)

/-- After the actual single-site change, every folded global maximum has the
same exact upper path as before. -/
theorem globalUpper_singleScar_toList :
    (globalUpper scarFlatUpperTrace).toList = flatOddTopPath := by
  calc
    (globalUpper scarFlatUpperTrace).toList = (globalUpper flatUpperTrace).toList :=
      globalUpper_toList_eq_of_eqOnUpper flatUpperTrace
        flatOdd_eq_singleScar_on_upper scarFlatUpperTrace
    _ = flatUpperTrace.toList := by rw [flatUpperTrace_eq_globalUpper]
    _ = flatOddTopPath := flatUpperTrace_toList

/-- The unchanged list is still a self-avoiding index-one positive crossing on
the changed height. -/
theorem globalUpper_singleScar_selfAvoiding :
    SelfAvoidingPathCrossingAtStartIndex singleScarHeight 0 1 0 1 1
      (globalUpper scarFlatUpperTrace).toList := by
  exact toList_selfAvoidingPathCrossingAtStartIndex (globalUpper scarFlatUpperTrace)
    1 (by norm_num [crossingOrder])

/-- A numerical check that the theorem concerns a real height change rather
than an equality proof in disguise. -/
theorem scar_is_below_and_changes_height :
    scarPoint ∈ strictlyBelow (1, 23) (globalUpper flatUpperTrace).y ∧
      flatOddHeight scarPoint = 0 ∧ singleScarHeight scarPoint = 2 ∧
      singleScarHeight scarPoint ≠ flatOddHeight scarPoint := by
  exact ⟨scarPoint_strictlyBelow, flatOddHeight_scarPoint,
    singleScarHeight_scarPoint, by
      rw [singleScarHeight_scarPoint, flatOddHeight_scarPoint]
      norm_num⟩

end MonotoneHighestPathStabilityClient

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
