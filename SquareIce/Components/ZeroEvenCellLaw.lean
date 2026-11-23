import SquareIce.Analysis.CelisoCornerCounterexample
import SquareIce.Components.ZeroEvenCircuit
import SquareIce.TorusLimit.FiniteExpectation

/-!
# An exact two-configuration square-ice cell-response law

The existing corner response is realized by an actual labelled square-ice
component, not merely by an abstract face function.  At the odd seed `(1,0)`
and the grid offset `(1,0)`, the singleton zero-even component potential is
exactly `cornerHeight` on the weighted `2 × 2` cell.  Its actual odd spin is
`+1` on one height and `-1` on the other.  The radius is one, so scale `1/2`
retains the component in the strict same-scale interval.

We compute the uniform expectation over `zeroEvenEnsemble.Config`.  The Boolean
parametrization is a proved equivalence of that actual configuration subtype;
it is not a replacement probability model.  The exact diagonal and off-diagonal
entries show that sign averaging removes the mixed potential/flux response but
does not make either within-block matrix scalar.  No Gibbs marginal, reflection
invariance, or `celiso` assertion is made.
-/

open scoped BigOperators InnerProductSpace Matrix
open SquareIce CellGrid FiniteCell FiniteCell.Grid FiniteCell.Response
open Classical
open SquareIce.InfiniteVolume SquareIce.InfiniteVolume.StationaryCellTrial

namespace SquareIce.FiniteCell.ZeroEvenCellLaw

open CelisoCorner

noncomputable section

/-- The odd labelled face used for the exact instance. -/
def seed : Lattice := (1, 0)

lemma odd_seed : OddFace seed := by
  norm_num [seed, OddFace, Int.odd_iff]

/-- This offset makes the cell anchor equal to the odd seed. -/
def seedOffset : GridOffset cell22 := (1, 0)

/-- The actual two-height, one-component ensemble at `seed`. -/
abbrev ActualModel := zeroEvenEnsemble seed odd_seed

/-- The Boolean representative as an actual ensemble configuration. -/
noncomputable def configuration (b : Bool) : ActualModel.Config :=
  ⟨normalizedZeroEvenHeight seed odd_seed b,
    normalizedZeroEvenHeight_mem seed odd_seed b⟩

lemma configuration_injective : Function.Injective configuration := by
  intro b c hbc
  have hs : ¬ EvenFace seed := not_evenFace_of_oddFace odd_seed
  have h := congrArg (fun h : ActualModel.Config => h.1.1 seed) hbc
  change zeroEvenHeight seed b seed = zeroEvenHeight seed c seed at h
  cases b <;> cases c <;> simp [zeroEvenHeight, hs] at h ⊢

lemma configuration_surjective : Function.Surjective configuration := by
  intro h
  obtain ⟨b, _hb, heq⟩ := Finset.mem_image.mp h.2
  exact ⟨b, Subtype.ext heq⟩

/-- The actual configuration space is equivalent to the two sign labels. -/
noncomputable def boolConfigEquiv : Bool ≃ ActualModel.Config :=
  Equiv.ofBijective configuration ⟨configuration_injective, configuration_surjective⟩

/-- The actual signed singleton-component contribution at a retained seed. -/
def componentValue (h : ActualModel.Config) (x : Lattice) : ℝ :=
  (oddSpin h.1.1 seed : ℝ) *
    (componentPotential h.1.1 seed
      (ActualModel.finiteComponents h.1 h.2 ()) x : ℝ)

/-- Cell restriction of the actual signed component, with its offset explicit. -/
def seededCellData (h : ActualModel.Config) : Rect.Face cell22 → ℝ :=
  cellFaceData cell22 seedOffset seed (componentValue h)

/-- The literal coarse response of that actual cell, in datum coordinates. -/
def seededEntry (P Q : Datum2) (h : ActualModel.Config) : ℝ :=
  inner ℝ P (coarseOperator 1 one_pos
    (Rect.streamOperator cell22 (seededCellData h))
    (datumConstant cell22) (Rect.potZero cell22) (Rect.solZero cell22) Q)

lemma cellAnchor_seed : cellAnchor cell22 seedOffset seed = seed := by
  norm_num [cellAnchor, seedOffset, seed, localCoordinate]

/-- The unsigned actual component potential is the existing corner height. -/
theorem potentialCellData :
    cellFaceData cell22 seedOffset seed
      (fun x => (zeroEvenPotential seed x : ℝ)) = cornerHeight := by
  funext f
  simp only [cellFaceData, cellAnchor_seed]
  rcases f with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [seed, zeroEvenPotential, cornerHeight]

lemma componentValue_configuration (b : Bool) (x : Lattice) :
    componentValue (configuration b) x =
      (if b then (1 : ℝ) else -1) * (zeroEvenPotential seed x : ℝ) := by
  unfold componentValue
  dsimp only [configuration, normalizedZeroEvenHeight]
  simp only [oddSpin_zeroEvenHeight_seed odd_seed]
  cases b <;> norm_num <;>
    exact congrFun (componentPotential_zeroEvenHeight odd_seed _ _) x

/-- At the two actual heights, the cell stream is exactly plus/minus corner. -/
theorem seededCellData_configuration (b : Bool) :
    seededCellData (configuration b) =
      if b then cornerHeight else -cornerHeight := by
  funext f
  rcases f with ⟨i, j⟩
  simp only [seededCellData, cellFaceData, cellAnchor_seed,
    componentValue_configuration]
  cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [seed, zeroEvenPotential, cornerHeight]

lemma cornerHeight_ne_neg : cornerHeight ≠ -cornerHeight := by
  intro h
  have hc := congrFun h (0, 0)
  norm_num [cornerHeight] at hc

lemma negCornerHeight_ne : -cornerHeight ≠ cornerHeight := by
  exact ne_comm.mp cornerHeight_ne_neg

@[simp] theorem seededEntry_configuration_true (P Q : Datum2) :
    seededEntry P Q (configuration true) = cornerEntry P Q := by
  unfold seededEntry cornerEntry
  rw [seededCellData_configuration]
  rfl

@[simp] theorem seededEntry_configuration_false (P Q : Datum2) :
    seededEntry P Q (configuration false) = negCornerEntry P Q := by
  unfold seededEntry negCornerEntry
  simp only [seededCellData_configuration, Bool.false_eq_true, if_false,
    SignSymmetry.Grid.streamOperator_neg]

/-- Exact evaluation of the uniform law on the actual configuration subtype. -/
theorem expect_seededEntry (P Q : Datum2) :
    (𝔼 h : ActualModel.Config, seededEntry P Q h) = signAverageEntry P Q := by
  calc
    (𝔼 h : ActualModel.Config, seededEntry P Q h) =
        𝔼 b : Bool, seededEntry P Q (configuration b) := by
      symm
      exact Fintype.expect_equiv boolConfigEquiv _ _ (fun _ => rfl)
    _ = (cornerEntry P Q + negCornerEntry P Q) / 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      norm_num
    _ = signAverageEntry P Q := rfl

/-- The two cell streams each have actual uniform probability one half. -/
theorem expect_seededCellData_eq_corner :
    (𝔼 h : ActualModel.Config,
      if seededCellData h = cornerHeight then (1 : ℝ) else 0) = 1 / 2 := by
  calc
    _ = 𝔼 b : Bool,
        if seededCellData (configuration b) = cornerHeight then (1 : ℝ) else 0 := by
      symm
      exact Fintype.expect_equiv boolConfigEquiv _ _ (fun _ => rfl)
    _ = 1 / 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp [seededCellData_configuration, negCornerHeight_ne]

/-- The negative cell stream has the same probability. -/
theorem expect_seededCellData_eq_negCorner :
    (𝔼 h : ActualModel.Config,
      if seededCellData h = -cornerHeight then (1 : ℝ) else 0) = 1 / 2 := by
  calc
    _ = 𝔼 b : Bool,
        if seededCellData (configuration b) = -cornerHeight then (1 : ℝ) else 0 := by
      symm
      exact Fintype.expect_equiv boolConfigEquiv _ _ (fun _ => rfl)
    _ = 1 / 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
      simp [seededCellData_configuration, cornerHeight_ne_neg]

lemma configuration_finite (b : Bool) :
    (complementComponent (zeroEvenHeight seed b) seed).Finite := by
  rw [complementComponent_zeroEvenHeight odd_seed b]
  exact Set.finite_singleton seed

/-- The singleton component is retained in the strict band `(1/2, 1]`. -/
theorem configuration_sameScale (b : Bool) :
    (1 / 2 : ℝ) < dualRadius (zeroEvenHeight seed b) seed (configuration_finite b) ∧
      dualRadius (zeroEvenHeight seed b) seed (configuration_finite b) ≤
        2 * (1 / 2 : ℝ) := by
  rw [dualRadius_zeroEvenHeight odd_seed b]
  norm_num

/-- Expected `pp00`, with all cell weights retained. -/
theorem expect_pp00 :
    (𝔼 h : ActualModel.Config,
      seededEntry (potentialDatum ![1, 0]) (potentialDatum ![1, 0]) h) =
        2351 / 1488 := by
  rw [expect_seededEntry, signAverageEntry, negCorner_pp, corner_p0_p0]
  norm_num

/-- Expected `pp11`, with all cell weights retained. -/
theorem expect_pp11 :
    (𝔼 h : ActualModel.Config,
      seededEntry (potentialDatum ![0, 1]) (potentialDatum ![0, 1]) h) =
        2351 / 1488 := by
  rw [expect_seededEntry, signAverageEntry, negCorner_pp, corner_p1_p1]
  norm_num

/-- Expected `qq00`, with all cell weights retained. -/
theorem expect_qq00 :
    (𝔼 h : ActualModel.Config,
      seededEntry (fluxDatum ![1, 0]) (fluxDatum ![1, 0]) h) = 59 / 62 := by
  rw [expect_seededEntry, signAverageEntry, negCorner_qq, corner_q0_q0]
  norm_num

/-- Expected `qq11`, with all cell weights retained. -/
theorem expect_qq11 :
    (𝔼 h : ActualModel.Config,
      seededEntry (fluxDatum ![0, 1]) (fluxDatum ![0, 1]) h) = 59 / 62 := by
  rw [expect_seededEntry, signAverageEntry, negCorner_qq, corner_q1_q1]
  norm_num

/-- The potential-block anisotropy is computed, not suppressed. -/
theorem expect_pp_offDiagonal :
    (𝔼 h : ActualModel.Config,
      seededEntry (potentialDatum ![1, 0]) (potentialDatum ![0, 1]) h) =
        -191 / 1488 := by
  rw [expect_seededEntry, signAverage_pp_offDiagonal]

/-- The flux-block anisotropy is computed, not suppressed. -/
theorem expect_qq_offDiagonal :
    (𝔼 h : ActualModel.Config,
      seededEntry (fluxDatum ![1, 0]) (fluxDatum ![0, 1]) h) = 3 / 62 := by
  rw [expect_seededEntry, signAverage_qq_offDiagonal]

theorem expect_pp_offDiagonal_ne_zero :
    (𝔼 h : ActualModel.Config,
      seededEntry (potentialDatum ![1, 0]) (potentialDatum ![0, 1]) h) ≠ 0 := by
  rw [expect_pp_offDiagonal]
  norm_num

theorem expect_qq_offDiagonal_ne_zero :
    (𝔼 h : ActualModel.Config,
      seededEntry (fluxDatum ![1, 0]) (fluxDatum ![0, 1]) h) ≠ 0 := by
  rw [expect_qq_offDiagonal]
  norm_num

/-- All mixed potential/flux entries cancel exactly under the actual flip law. -/
theorem expect_pq_zero (p q : Fin 2 → ℝ) :
    (𝔼 h : ActualModel.Config,
      seededEntry (potentialDatum p) (fluxDatum q) h) = 0 := by
  rw [expect_seededEntry, signAverage_pq_zero]

/-- The opposite mixed block also cancels. -/
theorem expect_qp_zero (q p : Fin 2 → ℝ) :
    (𝔼 h : ActualModel.Config,
      seededEntry (fluxDatum q) (potentialDatum p) h) = 0 := by
  rw [expect_seededEntry, signAverage_qp_zero]

end

end SquareIce.FiniteCell.ZeroEvenCellLaw
