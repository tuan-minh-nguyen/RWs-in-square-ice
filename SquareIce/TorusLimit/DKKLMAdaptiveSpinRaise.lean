import SquareIce.TorusLimit.MonotoneHighestPathStability

set_option warningAsError true

/-!
# Adaptive below-prefix spin raising on legal finite-spin heights

The finite-spin height `finiteEvenSpinHeight T` is one-Lipschitz and gives an
actual full-plane square-ice environment whenever it is normalized at the
origin. Passing from `T` to `T ∪ S` raises precisely the negative even spins
in `S` and changes no height outside `S`.

If `S` lies strictly below the current folded greatest progress-monotone
positive trace, the old and new heights agree on that trace's upper exterior.
The existing stability theorem therefore preserves the literal geometric
path. At the same time every spin in `S` becomes positive, so no negative
signed agreement path, and in particular no literal fixed-start negative
crossing, can meet `S`.

This is a deterministic adaptive blocker for direction-zero monotone traces.
It does not select a highest path among backtracking paths, construct the
large below-path region, or prove a conditional probability estimate.
-/

open SquareIce Environment.Torus

namespace SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope

open Components InfiniteVolume OrderedRectangleCrossings

namespace MonotoneSignedTrace.AdaptiveSpinRaise

variable {x z : Lattice} {n : ℕ}

/-- Passing from `T` to `T ∪ S` changes no value outside `S`, on either parity
of faces. -/
theorem finiteEvenSpinHeight_union_eq_of_not_mem_right
    (T S : Finset Lattice) {v : Lattice} (hv : v ∉ S) :
    finiteEvenSpinHeight (T ∪ S) v = finiteEvenSpinHeight T v := by
  classical
  by_cases he : EvenFace v <;> simp [finiteEvenSpinHeight, he, hv]

/-- The previous positive spins remain positive after adjoining `S`. -/
theorem evenSpin_union_eq_one_of_old_eq_one
    {T S : Finset Lattice} {v : Lattice} (he : EvenFace v)
    (hv : evenSpin (finiteEvenSpinHeight T) v = 1) :
    evenSpin (finiteEvenSpinHeight (T ∪ S)) v = 1 := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff he).mpr
  exact Finset.mem_union_left S ((evenSpin_eq_one_finiteEvenSpinHeight_iff he).mp hv)

/-- Every even spin in the adjoined set is positive after raising. -/
theorem evenSpin_union_eq_one_of_mem_right
    {T S : Finset Lattice} {v : Lattice} (he : EvenFace v) (hv : v ∈ S) :
    evenSpin (finiteEvenSpinHeight (T ∪ S)) v = 1 := by
  apply (evenSpin_eq_one_finiteEvenSpinHeight_iff he).mpr
  exact Finset.mem_union_right T hv

/-- Adjoining a previously unselected even face is a genuine negative-to-
positive spin raise, not merely an equality of height functions. -/
theorem evenSpin_union_raise_of_mem_right_not_mem_left
    {T S : Finset Lattice} {v : Lattice} (he : EvenFace v)
    (hvS : v ∈ S) (hvT : v ∉ T) :
    evenSpin (finiteEvenSpinHeight T) v = -1 ∧
      evenSpin (finiteEvenSpinHeight (T ∪ S)) v = 1 := by
  constructor
  · rw [evenSpin_finiteEvenSpinHeight he]
    simp [hvT]
  · exact evenSpin_union_eq_one_of_mem_right he hvS

/-- Below-prefix support for the spin raise gives equality on the entire
upper exterior used by highest-path stability. -/
theorem finiteEvenSpinHeight_eq_on_upperExterior
    {T S : Finset Lattice}
    (p0 : MonotoneSignedTrace (finiteEvenSpinHeight T) x z n 1)
    (hS : ∀ v ∈ S, v ∈ strictlyBelow z (globalUpper p0).y)
    {v : Lattice} (hv : v ∈ upperExterior z (globalUpper p0).y) :
    finiteEvenSpinHeight T v = finiteEvenSpinHeight (T ∪ S) v := by
  symm
  apply finiteEvenSpinHeight_union_eq_of_not_mem_right
  intro hvS
  exact (mem_upperExterior_iff_not_strictlyBelow z (globalUpper p0).y v).mp hv
    (hS v hvS)

/-- **Adaptive highest-path preservation under legal finite-spin raising.**
The conclusion is equality of the actual list paths of the folded greatest
traces before and after adjoining every negative spin in `S`. -/
theorem globalUpper_union_toList_eq
    {T S : Finset Lattice}
    (p0 : MonotoneSignedTrace (finiteEvenSpinHeight T) x z n 1)
    (q0 : MonotoneSignedTrace (finiteEvenSpinHeight (T ∪ S)) x z n 1)
    (hS : ∀ v ∈ S, v ∈ strictlyBelow z (globalUpper p0).y) :
    (globalUpper q0).toList = (globalUpper p0).toList := by
  exact globalUpper_toList_eq_of_eqOnUpper p0
    (fun _ hv => finiteEvenSpinHeight_eq_on_upperExterior p0 hS hv) q0

/-- Raising `S` excludes every negative signed agreement path meeting `S`.
Only the path's literal spins are used; the agreement edges need no separate
modification. -/
theorem not_signedAgreementPath_union_neg_one_meeting_right
    {T S : Finset Lattice} {γ : List Lattice} {v : Lattice}
    (hγ : SignedAgreementPath (finiteEvenSpinHeight (T ∪ S)) (-1) γ)
    (hv : v ∈ γ) (hvS : v ∈ S) : False := by
  have he : EvenFace v := evenFace_mem_signedAgreementPath hγ hv
  have hn : evenSpin (finiteEvenSpinHeight (T ∪ S)) v = -1 :=
    evenSpin_mem_signedAgreementPath hγ hv
  have hp : evenSpin (finiteEvenSpinHeight (T ∪ S)) v = 1 :=
    evenSpin_union_eq_one_of_mem_right he hvS
  omega

/-- Fixed-path form of the next-negative exclusion: after the raise there is
no actual negative crossing at any start or direction whose path meets `S`. -/
theorem not_hasPathCrossingAtStartIndex_union_neg_one_meeting_right
    {T S : Finset Lattice} {x : Lattice} {n : ℕ} {d : Fin 4} {i : ℕ}
    {γ : List Lattice} {v : Lattice}
    (hγ : HasPathCrossingAtStartIndex (finiteEvenSpinHeight (T ∪ S))
      x n d (-1) i γ)
    (hv : v ∈ γ) (hvS : v ∈ S) : False := by
  obtain ⟨w, hhead, hlast, hstart, hend, hsupp, hsigned⟩ := hγ.choose_spec.1
  exact not_signedAgreementPath_union_neg_one_meeting_right hsigned hv hvS

/-- The path identity holds on the raised configuration and no actual next
negative crossing can meet the raised set. The two facts are separate: this
theorem returns the latter as an implication rather than manufacturing a path
identity from a false hypothesis. -/
theorem globalUpper_union_toList_eq_and_negative_crossing_avoids_raised
    {T S : Finset Lattice}
    (p0 : MonotoneSignedTrace (finiteEvenSpinHeight T) x z n 1)
    (q0 : MonotoneSignedTrace (finiteEvenSpinHeight (T ∪ S)) x z n 1)
    (hS : ∀ v ∈ S, v ∈ strictlyBelow z (globalUpper p0).y) :
    (globalUpper q0).toList = (globalUpper p0).toList ∧
      ∀ {j : ℕ} {γ : List Lattice},
        HasPathCrossingAtStartIndex (finiteEvenSpinHeight (T ∪ S))
          x n 0 (-1) j γ → ∀ v ∈ γ, v ∉ S := by
  refine ⟨globalUpper_union_toList_eq p0 q0 hS, ?_⟩
  intro j γ hγ v hv hvS
  exact not_hasPathCrossingAtStartIndex_union_neg_one_meeting_right hγ hv hvS

end MonotoneSignedTrace.AdaptiveSpinRaise

end SquareIce.TorusLimit.DKKLMPolarExplored.ProgressEnvelope
