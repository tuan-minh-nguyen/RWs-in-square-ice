import SquareIce.Probability.RaySpinkaSourceSimpleRecursiveReflection
import SquareIce.Probability.RaySpinkaMultiscaleConeTrace
import SquareIce.Probability.RaySpinkaActualInitialDomains

set_option warningAsError true

/-!
# Arbitrarily deep source-simple paths on the actual multiscale cone

The raw multiscale-cone theorem forces every eligible child onto a complete
Manhattan boundary. The ordered form of that boundary is a genuine simple
even diagonal loop. We transport this statement to the zero-normalized
source-simple recursion. Thus every selector representative, not merely a
chosen reference representative, has the required successor domain and exact
unshifted increment.

For radius `r` and fuel bounded by `2 * fuel + 2 ≤ r`, the complete
source-simple trace is the inward diamond chain and every unshifted increment
is `+2`. This supplies `SelectedPathGeometry` for all those positive stages.
No raw-to-simple cover, arbitrary canonicalization, probability law, or
large-diamond limit statement is used.
-/

namespace SquareIce.RaySpinka.SourceSimpleConePath

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.SimpleDiagonalGeometry
open SquareIce.RaySpinka.SourceSimpleCatalogue
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.SourceSimpleRecursiveReflection
open SquareIce.RaySpinka.SourceSimpleSaturation
open SquareIce.RaySpinka.AdaptiveShellSaturation
open SquareIce.RaySpinka.InitialLoopPosterior
open SquareIce.RaySpinka.ProtectedIteration.SourceProcess
open LoopGeometry

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- An actual zero-normalized current which agrees with the radius-`r`
Manhattan cone throughout its root. The root height is already zero by
`ShiftedCurrent.root_height`; the displayed values are the values before the
next transition, not a fresh raw cone. -/
def ConeNormalizedView (r : ℕ) (s : ShiftedCurrent 0) : Prop :=
  s.root.certificate.enclosed = diamond r ∧
    ∀ z ∈ diamond r, s.currentHeight z = repeatedConeHeight r z

lemma even_sub_two {r : ℕ} (hr : Even r) (h : 2 ≤ r) : Even (r - 2) := by
  rcases hr with ⟨k, hk⟩
  exact ⟨k - 1, by omega⟩

/-- The next ordered diamond is raw outermost at a positive even cone stage.
Its circuit height is the exact normalized increment `+2`. -/
theorem cone_sourceDiamond_rawOutermost {n : ℕ} (hn : 0 < n) (_he : Even n)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView (n + 2) s) :
    SourceOutermostChild (sourceDiamondGeometry n) s.root ∧
      circuitHeight (sourceDiamondGeometry n) s.currentHeight = 2 := by
  have hcone : ∀ z ∈ s.root.certificate.enclosed,
      s.currentHeight z = repeatedConeHeight (n + 2) z := by
    intro z hz
    apply hs.2
    rwa [← hs.1]
  have hheight : s.root.height = ((n + 2 : ℕ) : ℤ) - (n : ℤ) - 2 := by
    rw [s.root_height]
    push_cast
    ring
  have hc : circuitHeight (sourceDiamondGeometry n) s.currentHeight = 2 := by
    let z := (sourceDiamondGeometry n).circuit.head
      (sourceDiamondGeometry n).circuit_ne
    have hz : z ∈ sourceDiamondCircuit n :=
      List.head_mem (sourceDiamondGeometry n).circuit_ne
    have hzD : z ∈ diamond (n + 2) := by
      apply diamond_mono (show n ≤ n + 2 by omega)
      exact repeatedCircuit_subset_diamond
        (mem_sourceDiamondCircuit_iff_repeated.mp hz)
    change s.currentHeight z = 2
    rw [hs.2 z hzD]
    rw [repeatedConeHeight_on_circuit
      (mem_sourceDiamondCircuit_iff_repeated.mp hz)]
    push_cast
    ring
  have hθ : EssentialChildGeometry (sourceDiamondGeometry n) s.root := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hs.1]
      exact diamond_mono (by omega)
    · rw [hc, hheight]
      push_cast
      norm_num
    · intro z hz
      have hzC : z ∈ sourceDiamondCircuit n := hz
      have hzD : z ∈ diamond (n + 2) := by
        apply diamond_mono (show n ≤ n + 2 by omega)
        exact repeatedCircuit_subset_diamond
          (mem_sourceDiamondCircuit_iff_repeated.mp hzC)
      rw [hs.2 z hzD, hc]
      rw [repeatedConeHeight_on_circuit
        (mem_sourceDiamondCircuit_iff_repeated.mp hzC)]
      push_cast
      ring
  refine ⟨⟨hθ, ?_⟩, hc⟩
  intro η hη
  exact repeated_eligible_enclosed_subset hn hs.1 hheight hcone hη

/-- Positive-shell stability for the normalized ordered cone boundary, using
the actual source-simple saturation theorem rather than a raw envelope. -/
theorem cone_sourceDiamond_shellStable {n : ℕ} (hn : 0 < n) (he : Even n)
    {s u : ShiftedCurrent 0} (hs : ConeNormalizedView (n + 2) s)
    (hdomains : u.root.certificate.enclosed = s.root.certificate.enclosed)
    (hexteriors : u.root.certificate.exterior = s.root.certificate.exterior)
    (hR : ShellResampling (sourceDiamondGeometry n) s.currentHeight u.currentHeight) :
    SourceSimpleOutermostChild (sourceDiamondGeometry n) u.root := by
  exact sourceSimpleOutermostChild_shellResampling
    (cone_sourceDiamond_rawOutermost hn he hs).1
    (sourceDiamond_simpleDiagonalLoop hn he) hdomains hexteriors
    (by rw [u.root_height, s.root_height]) hR

/-- Every representative returned by the source-simple selector at a positive
cone stage has the forced domain and exact level. Its normalized successor
again satisfies the cone view at radius `n`. -/
theorem cone_selection_step {n : ℕ} (hn : 0 < n) (he : Even n)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView (n + 2) s)
    {γ : SourceSimpleEligibleChild s.root}
    (hγ : sourceSimpleOutermostChild? s.root = some γ) :
    SourceSimpleOutermostChild γ.1 s.root ∧
      γ.1.enclosed = diamond n ∧
      circuitHeight γ.1 s.currentHeight = 2 ∧
      ConeNormalizedView n (shiftedCurrentOfSelection s γ) := by
  obtain ⟨hraw, hc⟩ := cone_sourceDiamond_rawOutermost hn he hs
  have hθ : SimpleDiagonalChildGeometry (sourceDiamondGeometry n) s.root :=
    ⟨hraw.1, sourceDiamond_simpleDiagonalLoop hn he⟩
  have hmax : ∀ η : LoopGeometry 0,
      SimpleDiagonalChildGeometry η s.root →
        η.enclosed ⊆ (sourceDiamondGeometry n).enclosed :=
    fun η hη => hraw.2 η hη.1
  have hdom : γ.1.enclosed = diamond n :=
    sourceSimpleOutermostChild?_enclosed_eq_of_maximum hθ hmax hγ
  have hlevel : circuitHeight γ.1 s.currentHeight = 2 :=
    (sourceSimpleOutermostChild?_height_eq_of_maximum hθ hmax hγ).trans hc
  have houter : SourceSimpleOutermostChild γ.1 s.root :=
    sourceSimpleOutermostChild_of_selection_of_maximum hθ hmax hγ
  refine ⟨houter, hdom, hlevel, ?_, ?_⟩
  · simpa only [shiftedCurrentOfSelection_enclosed] using hdom
  · intro z hz
    have hzD : z ∈ diamond (n + 2) := diamond_mono (by omega) hz
    rw [shiftedCurrentOfSelection_apply]
    change s.currentHeight z - circuitHeight γ.1 s.currentHeight =
      repeatedConeHeight n z
    rw [hlevel, hs.2 z hzD, repeatedConeHeight_eq, repeatedConeHeight_eq]
    push_cast
    ring

/-- Existence form of the normalized one-step cone selection. -/
theorem exists_cone_selection_step {n : ℕ} (hn : 0 < n) (he : Even n)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView (n + 2) s) :
    ∃ γ : SourceSimpleEligibleChild s.root,
      sourceSimpleOutermostChild? s.root = some γ ∧
      SourceSimpleOutermostChild γ.1 s.root ∧
      γ.1.enclosed = diamond n ∧
      circuitHeight γ.1 s.currentHeight = 2 ∧
      ConeNormalizedView n (shiftedCurrentOfSelection s γ) := by
  cases hγ : sourceSimpleOutermostChild? s.root with
  | none =>
      have hθ : SimpleDiagonalChildGeometry (sourceDiamondGeometry n) s.root :=
        ⟨(cone_sourceDiamond_rawOutermost hn he hs).1.1,
          sourceDiamond_simpleDiagonalLoop hn he⟩
      exact ((sourceSimpleOutermostChild?_none_iff s.root).mp hγ
        (sourceDiamondGeometry n) hθ).elim
  | some γ =>
      obtain ⟨houter, hdom, hlevel, htail⟩ := cone_selection_step hn he hs hγ
      exact ⟨γ, rfl, houter, hdom, hlevel, htail⟩

/-- **Arbitrary positive-stage selected-path realization.** All selector
representatives along the actual normalized cone path are source-simple
outermost and their successors remain on the recursive cone path. -/
theorem cone_selectedPathGeometry (fuel r : ℕ)
    (hbound : 2 * fuel + 2 ≤ r) (hr : Even r)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView r s) :
    SelectedPathGeometry fuel s := by
  induction fuel generalizing r s with
  | zero => exact selectedPathGeometry_zero s
  | succ fuel ih =>
      have hr4 : 4 ≤ r := by omega
      have hn : 0 < r - 2 := by omega
      have he : Even (r - 2) := even_sub_two hr (by omega)
      have hs' : ConeNormalizedView (r - 2 + 2) s := by
        simpa only [Nat.sub_add_cancel (show 2 ≤ r by omega)] using hs
      intro γ hγ
      obtain ⟨houter, _hdom, _hlevel, htail⟩ :=
        cone_selection_step hn he hs' hγ
      exact ⟨houter, ih (r := r - 2) (by omega) he htail⟩

/-- Exact positive source-simple trace on the normalized cone: recursive
inward domains, actual unshifted `+2` increments, and hence positive signs. -/
theorem cone_sourceSimpleShiftedTrace (fuel r : ℕ)
    (hbound : 2 * fuel + 2 ≤ r) (hr : Even r)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView r s) :
    (sourceSimpleShiftedTrace fuel s).map
        (fun t => t.root.certificate.enclosed) = inwardDiamonds r fuel ∧
      sourceSimpleLevelSequence s (sourceSimpleShiftedTrace fuel s) =
        List.replicate fuel 2 ∧
      sourceSimpleSignSequence s (sourceSimpleShiftedTrace fuel s) =
        List.replicate fuel true := by
  induction fuel generalizing r s with
  | zero => simp [sourceSimpleLevelSequence, sourceSimpleSignSequence]
  | succ fuel ih =>
      have hr4 : 4 ≤ r := by omega
      have hn : 0 < r - 2 := by omega
      have he : Even (r - 2) := even_sub_two hr (by omega)
      have hs' : ConeNormalizedView (r - 2 + 2) s := by
        simpa only [Nat.sub_add_cancel (show 2 ≤ r by omega)] using hs
      obtain ⟨γ, hγ, _houter, hdom, hlevel, htail⟩ :=
        exists_cone_selection_step hn he hs'
      have hnext : sourceSimpleNext? s = some (shiftedCurrentOfSelection s γ) := by
        simp [sourceSimpleNext?, hγ]
      rw [sourceSimpleShiftedTrace_eq_cons hnext]
      obtain ⟨hdoms, hlevels, hsigns⟩ := ih (r := r - 2) (by omega) he htail
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.map_cons, shiftedCurrentOfSelection_enclosed, hdom,
          inwardDiamonds_succ, hdoms]
      · simp only [sourceSimpleLevelSequence, List.replicate_succ, List.cons.injEq]
        refine ⟨?_, hlevels⟩
        change circuitHeight γ.1 s.currentHeight = 2
        exact hlevel
      · simp only [sourceSimpleSignSequence, sourceSimpleLevelSequence, List.map_cons,
          List.replicate_succ, List.cons.injEq]
        constructor
        · change decide (0 < circuitHeight γ.1 s.currentHeight) = true
          rw [hlevel]
          decide
        · exact hsigns

/-- The positive trace genuinely survives for the full requested fuel. -/
theorem cone_sourceSimpleShiftedTrace_length (fuel r : ℕ)
    (hbound : 2 * fuel + 2 ≤ r) (hr : Even r)
    {s : ShiftedCurrent 0} (hs : ConeNormalizedView r s) :
    (sourceSimpleShiftedTrace fuel s).length = fuel := by
  have h := congrArg List.length (cone_sourceSimpleShiftedTrace fuel r hbound hr hs).1
  simpa only [List.length_map, inwardDiamonds_length] using h

/-- **Positive-stage simple prefix saturation on the cone.** At any
positive normalized cone stage, reflection inside the next source-simple
shell fixes the complete recursive domain path and the current `+2`
increment, and negates every later increment and sign. -/
theorem cone_stageOne_shellReflection (fuel n : ℕ) (hn : 0 < n) (he : Even n)
    (hbound : 2 * fuel + 2 ≤ n) {s u : ShiftedCurrent 0}
    (hs : ConeNormalizedView (n + 2) s)
    (hdomains : u.root.certificate.enclosed = s.root.certificate.enclosed)
    (hexteriors : u.root.certificate.exterior = s.root.certificate.exterior)
    (hR : ShellResampling (sourceDiamondGeometry n) s.currentHeight u.currentHeight)
    (hreflect : ∀ z ∈ (sourceDiamondGeometry n).enclosed,
      u.currentHeight z = 2 * circuitHeight (sourceDiamondGeometry n) s.currentHeight -
        s.currentHeight z) :
    (sourceSimpleShiftedTrace (fuel + 1) u).map
        (fun t => t.root.certificate.enclosed) = inwardDiamonds (n + 2) (fuel + 1) ∧
      sourceSimpleLevelSequence u (sourceSimpleShiftedTrace (fuel + 1) u) =
        2 :: List.replicate fuel (-2) ∧
      sourceSimpleSignSequence u (sourceSimpleShiftedTrace (fuel + 1) u) =
        true :: List.replicate fuel false := by
  have he' : Even (n + 2) := by
    rcases he with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hbound' : 2 * (fuel + 1) + 2 ≤ n + 2 := by omega
  have hgeom := cone_selectedPathGeometry (fuel + 1) (n + 2) hbound' he' hs
  have hstage := sourceSimpleStageOne_shellReflection
    (s := s) (u := u) (δ := sourceDiamondGeometry n) fuel
    (cone_sourceDiamond_rawOutermost hn he hs).1
    (sourceDiamond_simpleDiagonalLoop hn he) hdomains hexteriors hR hreflect hgeom
  have horig := cone_sourceSimpleShiftedTrace (fuel + 1) (n + 2) hbound' he' hs
  refine ⟨hstage.1.trans horig.1, ?_, ?_⟩
  · rw [hstage.2.1, horig.2.1]
    simp
  · rw [hstage.2.2, horig.2.2]
    simp

/-- The initial current of any locally agreeing multiscale cone. -/
noncomputable def coneInitialCurrent (R : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : MultiscaleConeAgreement R h) : ShiftedCurrent 0 :=
  ShiftedCurrent.ofRoot (multiscaleConeParentOf R h hh)

/-- Its zero-normalized cone view is the actual agreement input. -/
theorem coneInitialCurrent_view (R : ℕ) (h : ℤ × ℤ → ℤ)
    (hh : MultiscaleConeAgreement R h) :
    ConeNormalizedView R (coneInitialCurrent R h hh) := by
  constructor
  · simp [coneInitialCurrent]
  · intro z hz
    rw [coneInitialCurrent, shiftedCurrentOfRoot_apply,
      multiscaleConeParentOf_height, sub_zero]
    exact hh z hz

end
end SquareIce.RaySpinka.SourceSimpleConePath
