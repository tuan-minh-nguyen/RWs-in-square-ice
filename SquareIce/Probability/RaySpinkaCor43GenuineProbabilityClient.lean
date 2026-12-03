import SquareIce.Probability.RaySpinkaCor43GenuineProbability
import SquareIce.Probability.RaySpinkaRepeatedOuterLoss

set_option warningAsError true

/-!
# Native height client for the genuine zero-circuit splice

The client uses a genuine full-plane unit-step tent height.  Its value at a
vertex of Manhattan radius `r` is `2 - |2-r|`, hence its levels on the radius
zero, two and four circuits are `0,2,0`.  The origin certificate is copied to
the negated height by the new absolute-domination theorem.  Both coordinates
of the resulting common-interior splice are proved to be genuine heights and
to agree at the target.

This is a deterministic certificate/splice client.  It does not assert that
the manually chosen chain is the domain-complete random trace, nor does it
supply the external loop-count probability input.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Cor43GenuineProbability.Client

open SquareIce SquareIce.RaySpinka SquareIce.RaySpinka.Cor43GenuineProbability
open LoopGeometry

noncomputable section

private lemma abs_preserves_unit_step {x y : ℤ} (hxy : |x - y| = 1) :
    |(|x| - |y|)| = 1 := by
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hxy with h | h <;>
    rcases abs_cases x with ⟨hx, hx0⟩ | ⟨hx, hx0⟩ <;>
    rcases abs_cases y with ⟨hy, hy0⟩ | ⟨hy, hy0⟩ <;>
    rw [hx, hy, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] <;> omega

private lemma abs_repeatedConeHeight_isHeight (R : ℕ) :
    IsHeight (fun z => |repeatedConeHeight R z|) := by
  intro z
  constructor
  · exact abs_preserves_unit_step (repeatedConeHeight_isHeight R z).1
  · exact abs_preserves_unit_step (repeatedConeHeight_isHeight R z).2

/-- A global square-ice unit-step height with the return levels `0,2,0`. -/
def tentHeight (z : ℤ × ℤ) : ℤ := 2 - |repeatedConeHeight 2 z|

lemma tentHeight_isHeight : IsHeight tentHeight := by
  intro z
  have habs := abs_repeatedConeHeight_isHeight 2 z
  constructor
  · change |(2 - |repeatedConeHeight 2 (east z)|) -
      (2 - |repeatedConeHeight 2 z|)| = 1
    rw [show (2 - |repeatedConeHeight 2 (east z)|) -
        (2 - |repeatedConeHeight 2 z|) =
      -(|repeatedConeHeight 2 (east z)| - |repeatedConeHeight 2 z|) by ring,
      abs_neg]
    exact habs.1
  · change |(2 - |repeatedConeHeight 2 (north z)|) -
      (2 - |repeatedConeHeight 2 z|)| = 1
    rw [show (2 - |repeatedConeHeight 2 (north z)|) -
        (2 - |repeatedConeHeight 2 z|) =
      -(|repeatedConeHeight 2 (north z)| - |repeatedConeHeight 2 z|) by ring,
      abs_neg]
    exact habs.2

lemma tentHeight_on_circuit {n : ℕ} {z : ℤ × ℤ} (hz : z ∈ repeatedCircuit n) :
    tentHeight z = 2 - |(2 : ℤ) - n| := by
  rw [tentHeight, repeatedConeHeight_on_circuit hz]
  norm_num

/-- The reflected height has exactly the same absolute values. -/
def reflectedTentHeight (z : ℤ × ℤ) : ℤ := -tentHeight z

lemma reflectedTentHeight_isHeight : IsHeight reflectedTentHeight := by
  intro z
  have hh := tentHeight_isHeight z
  constructor
  · change |-tentHeight (east z) - -tentHeight z| = 1
    rw [show -tentHeight (east z) - -tentHeight z =
      -(tentHeight (east z) - tentHeight z) by ring, abs_neg]
    exact hh.1
  · change |-tentHeight (north z) - -tentHeight z| = 1
    rw [show -tentHeight (north z) - -tentHeight z =
      -(tentHeight (north z) - tentHeight z) by ring, abs_neg]
    exact hh.2

/-- Exact zero essential loop at the origin in the genuine unit-step tent. -/
def tentOriginDatum : EssentialLoopDatum tentHeight 0 where
  certificate := (repeatedGeometry 0).recertify tentHeight (by
    intro z hz
    rw [tentHeight_on_circuit hz]
    norm_num)
  height := 0
  exact_level := by
    intro z hz
    change z ∈ repeatedCircuit 0 at hz
    rw [tentHeight_on_circuit hz]
    norm_num

/-- Checked downstream use: the zero circuit is common to the reflected tent,
and the common-interior splice produces two genuine, target-agreeing heights
and colours. -/
theorem tent_commonZeroSplice_native :
    let new := essentialZeroAdaptiveState tentOriginDatum
    let p := commonZeroHeightPair new tentHeight reflectedTentHeight
    CommonZeroHeightLoop new tentHeight reflectedTentHeight ∧
      IsHeight p.1 ∧ IsHeight p.2 ∧ p.1 0 = p.2 0 ∧
      (((p.1 0 : ℤ) : ZMod 3) = ((p.2 0 : ℤ) : ZMod 3)) := by
  let new := essentialZeroAdaptiveState tentOriginDatum
  let p := commonZeroHeightPair new tentHeight reflectedTentHeight
  have hcommon : CommonZeroHeightLoop new tentHeight reflectedTentHeight := by
    apply commonZeroHeightLoop_essentialZero_of_abs_le tentOriginDatum rfl
    intro z _hz
    simp [reflectedTentHeight]
  have hp : IsHeight p.1 ∧ IsHeight p.2 := by
    exact isHeight_commonZeroHeightPair hcommon tentHeight_isHeight
      reflectedTentHeight_isHeight
  refine ⟨hcommon, hp.1, hp.2, commonZeroHeightPair_target hcommon, ?_⟩
  rw [commonZeroHeightPair_target hcommon]

end

end SquareIce.RaySpinka.Cor43GenuineProbability.Client
