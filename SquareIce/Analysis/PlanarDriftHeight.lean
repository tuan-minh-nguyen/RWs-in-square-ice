import SquareIce.Analysis.PlanarAugmentedField
import SquareIce.Analysis.PlanarMassiveTail
import SquareIce.TorusLimit.TorusHeightRepresentatives
import SquareIce.InfiniteVolume.ActualTiledCorrectorSubstrate

/-! # The omitted height and its increments in Lemma 6.14 -/

set_option autoImplicit false
set_option maxHeartbeats 850000

open MeasureTheory Set Filter
open scoped ENNReal Topology
open SquareIce.CellGrid SquareIce.CellGrid.Rect
open SquareIce.InfiniteVolume PhaseAugmented StationaryCellTrial
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier
open SquareIce.InfiniteVolume.StationaryCellTrial.NativeCelmass2N2xi.AugmentedCarrier.CellTrial
open SquareIce.FiniteCell.Grid
open SquareIce.TorusLimit SquareIce.Components
open SquareIce.ComponentBandBridge RealPlanarRadiusCutoff
open SquareIce.ComponentBandBridge.CompatibleO1.CoherentConsumer

namespace SquareIce.FiniteCell.ShortInterval

noncomputable section

/-- The height is anchored at zero before subtracting the finite cutoff.
Only increments of this difference will occur in the currents. -/
def omittedHeight (R : ℝ) (b : Ω) (x : Lattice) : ℝ :=
  (normalizedHeight b.1 x : ℝ) - (planarAugmentedFaceField R).toFun b x

theorem omittedHeight_translate (R : ℝ) (b : Ω) (z x : Lattice) :
    omittedHeight R (augTranslate z b) x = omittedHeight R b (x + z) -
      (normalizedHeight b.1 z : ℝ) := by
  unfold omittedHeight
  have h := (planarAugmentedFaceField R).covariant z b x
  rw [h]
  change (normalizedHeight (translate z b.1) x : ℝ) - _ = _
  rw [normalizedHeight_translate, Int.cast_sub]
  ring

/-- At each fixed site both the full anchored height and the cutoff
take finitely many values. -/
def omittedHeightMap (R : ℝ) (x : Lattice) : FiniteRangeMap Ω ℝ where
  toFun b := omittedHeight R b x
  measurable_toFun := by
    exact ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp
      ((measurable_normalizedHeight x).comp measurable_fst)).sub
      ((planarAugmentedFaceField R).measurable_toFun x)
  finite_range := by
    let m := (l1Distance x 0 : ℤ)
    have hf := RealRadiusCutoff.finite_range_phaseField (Iic (R - 2)) ⌈R⌉₊
      (Iic_subset_Iic.mpr (by linarith [Nat.le_ceil R])) x
    apply ((((finite_Icc (-m) m).prod hf).image (fun t => (t.1 : ℝ) - t.2))).subset
    rintro y ⟨b, rfl⟩
    refine ⟨(normalizedHeight b.1 x, (planarAugmentedFaceField R).toFun b x), ⟨?_, ⟨b, rfl⟩⟩, rfl⟩
    simpa only [normalizedHeight_zero, sub_zero, abs_le, mem_Icc, m] using abs_normalizedHeight_sub_le b.1 x 0

def driftFacePoint {U : Rect} (f : Face U) : Lattice :=
  ((f.1.val : ℤ), (f.2.val : ℤ))

def omittedCellMap (R : ℝ) (U : Rect) : FiniteRangeMap Ω (Face U → ℝ) where
  toFun b f := omittedHeight R b (driftFacePoint f) - omittedHeight R b 0
  measurable_toFun := measurable_pi_lambda _ (fun f =>
    (omittedHeightMap R (driftFacePoint f)).measurable_toFun.sub (omittedHeightMap R 0).measurable_toFun)
  finite_range := by
    let F (f : Face U) := ((omittedHeightMap R (driftFacePoint f)).pair
      (omittedHeightMap R 0)).map (fun t => t.1 - t.2)
    apply (Set.Finite.pi (t := fun f => range (F f).toFun) (fun f => (F f).finite_range)).subset
    rintro y ⟨b, rfl⟩ f _
    exact ⟨b, rfl⟩

private lemma eventual_height (b : Ω)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1))
    (i j : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      omittedHeight (2^m) b ((i : ℤ), (j : ℤ)) = omittedHeight (2^m) b 0 := by
  have he {x y : Lattice} (hxy : Adjacent x y) :
      ∀ᶠ m : ℕ in atTop, omittedHeight (2^m) b y = omittedHeight (2^m) b x := by
    obtain ⟨r, hr⟩ := exists_phaseField_increment_radius b.2 b.1 hxy hf
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually
      (eventually_ge_atTop r)] with m hm
    let L := (2 : ℝ)^m
    have h := hr (Iic L) ⌈L⌉₊ (by rw [preimage_add_two_Iic]
                                  exact Iic_subset_Iic.mpr (by linarith [Nat.le_ceil L]))
    simp only [phaseField_apply_eq_cylinder, cylinder_Iic_eq_dual, if_pos (show r ∈ Iic L from hm),
      Int.cast_sub] at h
    change (planarAugmentedFaceField L).toFun b y - (planarAugmentedFaceField L).toFun b x = _ at h
    unfold omittedHeight
    dsimp only [L] at h
    linarith only [h]
  induction j with
  | zero =>
    induction i with
    | zero => exact Eventually.of_forall (fun _ => by simp; rfl)
    | succ i hi =>
      filter_upwards [hi, he (x := ((i : ℤ), (↑(0 : ℕ) : ℤ)))
        (y := ((↑(i+1 : ℕ) : ℤ), (↑(0 : ℕ) : ℤ))) (Or.inl (by simp))] with m h h'
      exact h'.trans h
  | succ j hj =>
    filter_upwards [hj, he (x := ((i : ℤ), (j : ℤ)))
      (y := ((i : ℤ), (↑(j+1 : ℕ) : ℤ))) (Or.inr (Or.inr (Or.inl (by simp))))] with m h h'
    exact h'.trans h

theorem eventual_omitted_cell_zero (b : Ω)
    (hf : ∀ i : OddFaceIndex, FiniteComponentAt i.1 (translate (phaseAnchor b.2) b.1))
    (U : Rect) :
    ∀ᶠ m : ℕ in atTop, (omittedCellMap (2^m) U).toFun b = 0 := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ f : Face U,
      omittedHeight (2^m) b (driftFacePoint f) = omittedHeight (2^m) b 0 :=
    eventually_all.mpr (fun f => eventual_height b hf f.1.val f.2.val)
  filter_upwards [he] with m hm
  funext f
  exact sub_eq_zero.mpr (hm f)

end
end SquareIce.FiniteCell.ShortInterval
