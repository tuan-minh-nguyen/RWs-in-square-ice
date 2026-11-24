import SquareIce.Analysis.LowModelEndpoints
import SquareIce.InfiniteVolume.GeneralPPhaseConvolutionTransference

/-!
# Regular periodic Fourier multipliers on the actual phase action

This module joins two already checked ingredients without adding an external
hypothesis: the raw Fourier `L²` bound for `periodicKernel2`, and untruncated
transference to Nguyen's checkerboard-phase action.  The lattice dictionary is
explicit and the same bound applies to the three nonconstant low Riesz models.

Only the regular, scalar, strong-`(2,2)` statement is proved.  There is no
singular/general discrete Mikhlin theorem, no new `Lᵖ` endpoint, and no raw-walk
or QIP conclusion here.  The `PeriodicMixedThird` version consumes precisely the
existing third-derivative kernel-summability hypotheses.
-/

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory Set Filter

namespace SquareIce.InfiniteVolume.PhaseAugmented.RegularMikhlin

open SquareIce InfiniteVolume MassiveMultiplier
open SquareIce.InfiniteVolume.PhaseAugmented
open SquareIce.InfiniteVolume.PhaseAugmented.FinitePTransference
open DiscreteMikhlin

noncomputable section

local instance fact_one_le_two : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance fact_one_le_coe_two : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Reindex a raw `Fin 2 → ℤ` Fourier kernel as the literal `ℤ × ℤ`
coefficient expected by `convolutionOperator`.  No reflection or sign change
is inserted into this dictionary. -/
def periodicLatticeKernel (m : ℝ → ℝ → ℂ) : Lattice → ℂ :=
  fun z => periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z)

@[simp] theorem periodicLatticeKernel_apply (m : ℝ → ℝ → ℂ) (z : Lattice) :
    periodicLatticeKernel m z = periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z) :=
  rfl

theorem summable_periodicLatticeKernel {m : ℝ → ℝ → ℂ}
    (hK : Summable (periodicKernel2 m)) : Summable (periodicLatticeKernel m) := by
  exact (Equiv.summable_iff (finTwoArrowEquiv ℤ).symm).2 hK

/-- **Regular-symbol strong-`L²` transference to the actual augmented action.**
The raw Fourier estimate uses only continuity and the displayed symbol bound;
absolute summability is separately retained because the transferred operator
is the genuine untruncated lattice series. -/
theorem norm_convolutionOperator_periodicLatticeKernel_le
    (D : StationaryModel) (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m))
    (hK : Summable (periodicKernel2 m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    ‖convolutionOperator D 2 (periodicLatticeKernel m)‖ ≤ (B : ℝ) := by
  exact norm_convolutionOperator_le_of_rawStrong D 2 (by norm_num) hK
    (hasStrongType_two_kernelConvolution_periodicKernel2 m hm B hB)
    (periodicLatticeKernel m) (fun _ => rfl)

/-- The operator estimate evaluated at an arbitrary actual augmented `L²`
observable, with no cylinder or boundedness restriction on that observable. -/
theorem norm_convolutionOperator_periodicLatticeKernel_apply_le
    (D : StationaryModel) (m : ℝ → ℝ → ℂ)
    (hm : Continuous (Function.uncurry m))
    (hK : Summable (periodicKernel2 m)) (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B)
    (v : Lp ℂ 2 (law D)) :
    ‖convolutionOperator D 2 (periodicLatticeKernel m) v‖ ≤
      (B : ℝ) * ‖v‖ := by
  exact (convolutionOperator D 2 (periodicLatticeKernel m)).le_of_opNorm_le
    (norm_convolutionOperator_periodicLatticeKernel_le D m hm hK B hB) v

/-- Almost-everywhere evaluation of the same transferred operator.  This keeps
its positive `augTranslate z` orientation separate from the raw-window
convention `(-z) +ᵥ x`. -/
theorem coeFn_convolutionOperator_periodicLatticeKernel
    (D : StationaryModel) (m : ℝ → ℝ → ℂ)
    (hK : Summable (periodicKernel2 m)) (v : Lp ℂ 2 (law D)) :
    (convolutionOperator D 2 (periodicLatticeKernel m) v : Ω → ℂ) =ᵐ[law D]
      fun x => ∑' z : Lattice,
        periodicKernel2 m ((finTwoArrowEquiv ℤ).symm z) *
          v (augTranslate z x) := by
  exact coeFn_convolutionOperator_of_summable_lattice D 2
    (summable_periodicLatticeKernel hK) v

/-- The third-order regular Mikhlin kernel hypotheses are sufficient for the
whole preceding transference theorem; summability is not an added assumption
in this version. -/
theorem norm_convolutionOperator_periodicLatticeKernel_le_of_periodicMixedThird
    (D : StationaryModel)
    {m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3 : ℝ → ℝ → ℂ}
    (h : PeriodicMixedThird m mx1 mx2 mx3 my1 my2 my3 mxy1 mxy2 mxy3)
    (Cx Cy Cxy : ℝ)
    (hCx : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mx3 x y‖ ≤ Cx)
    (hCy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖my3 x y‖ ≤ Cy)
    (hCxy : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1,
      ‖mxy3 x y‖ ≤ Cxy)
    (B : ℝ≥0)
    (hB : ∀ x ∈ Set.uIoc (0 : ℝ) 1, ∀ y ∈ Set.uIoc (0 : ℝ) 1, ‖m x y‖ ≤ B) :
    ‖convolutionOperator D 2 (periodicLatticeKernel m)‖ ≤ (B : ℝ) := by
  exact norm_convolutionOperator_periodicLatticeKernel_le D m h.continuous_m
    (summable_periodicKernel2 h Cx Cy Cxy hCx hCy hCxy) B hB

/-- Mass-independent transferred bound for the literal nonconstant low Riesz
zero model. -/
theorem norm_convolutionOperator_b1A2LowModelZero_le
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (periodicLatticeKernel (b1A2LowModelZero μ))‖ ≤ 2 := by
  exact norm_convolutionOperator_periodicLatticeKernel_le D _
    (smoothPeriodicLow_b1A2LowModelZero hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.1 2
    (fun x _ y _ => norm_b1A2LowModelZero_le_two hμ x y)

/-- The corresponding nonconstant first-difference low model, with its
independent raw Fourier bound preserved exactly. -/
theorem norm_convolutionOperator_b1A2LowModelX_le
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (periodicLatticeKernel (b1A2LowModelX μ))‖ ≤ 2 := by
  exact norm_convolutionOperator_periodicLatticeKernel_le D _
    (smoothPeriodicLow_b1A2LowModelX hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.2.1 2
    (fun x _ y _ => norm_b1A2LowModelX_le_two hμ x y)

/-- The corresponding nonconstant second-difference low model, with sharp
symbol bound one rather than the larger budgets of the other two rows. -/
theorem norm_convolutionOperator_b1A2LowModelY_le
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) :
    ‖convolutionOperator D 2 (periodicLatticeKernel (b1A2LowModelY μ))‖ ≤ 1 := by
  exact norm_convolutionOperator_periodicLatticeKernel_le D _
    (smoothPeriodicLow_b1A2LowModelY hμ).smooth.continuous
    (summable_b1A2LowPieces hμ).2.2.2.1 1
    (fun x _ y _ => norm_b1A2LowModelY_le_one hμ x y)

/-- Observable-level zero-model estimate, retaining the full arbitrary `L²`
input rather than restricting to a projected or finite-sign subspace. -/
theorem norm_convolutionOperator_b1A2LowModelZero_apply_le
    (D : StationaryModel) {μ : ℝ} (hμ : 0 < μ) (v : Lp ℂ 2 (law D)) :
    ‖convolutionOperator D 2 (periodicLatticeKernel (b1A2LowModelZero μ)) v‖ ≤
      2 * ‖v‖ := by
  exact (convolutionOperator D 2
    (periodicLatticeKernel (b1A2LowModelZero μ))).le_of_opNorm_le
      (norm_convolutionOperator_b1A2LowModelZero_le D hμ) v

end

end SquareIce.InfiniteVolume.PhaseAugmented.RegularMikhlin
