import SquareIce.TorusLimit.Bridge.RectangularLimitEntropy
import SquareIce.TorusLimit.CommonLimit.NativeAperiodicity
import SquareIce.InfiniteVolume.PhaseAugmented

/-!
# Absence of translation periods for the common torus limit

We apply the maximal-colouring-entropy theorem for the raw rectangular
limit. The common-limit certificate identifies its law with the limits
from the balanced and both-zero-winding tori.
-/

open MeasureTheory
open SquareIce Environment

namespace SquareIce.TorusLimit.CommonLimit.Bridge

open InfiniteVolume
open SquareIce.TorusLimit.Entropy
open SquareIce.TorusLimit.M7

/-- The supplied raw rectangular weak limit has no nonzero translation
period almost surely. -/
theorem ae_no_translation_period_rectangularLimit (H : RectangularTorusLimitInput) :
    ∀ᵐ ω ∂(H.law : Measure Environment), ∀ z : Lattice, z ≠ 0 → translate z ω ≠ ω :=
  ae_no_translation_period_of_shifted_maxEntropy
    (isMaxEntropyColoringLaw_shifted_rectangularLimit H)

/-- Almost surely, no nonzero translation fixes the environment and the
checkerboard phase under the augmented law of the raw rectangular limit. -/
theorem ae_no_augmented_translation_period_rectangularLimit (H : RectangularTorusLimitInput) :
    ∀ᵐ p ∂(H.law : Measure Environment).prod PhaseAugmented.phaseLaw,
      ∀ z : Lattice, z ≠ 0 → PhaseAugmented.augTranslate z p ≠ p := by
  have hbase := ae_no_translation_period_rectangularLimit H
  have hf : MeasurePreserving (Prod.fst : PhaseAugmented.Ω → Environment)
      ((H.law : Measure Environment).prod PhaseAugmented.phaseLaw) (H.law : Measure Environment) :=
    measurePreserving_fst
  filter_upwards [PhaseAugmented.ae_comp hf hbase] with p hp z hz
  exact fun heq => hp z hz (congrArg Prod.fst heq)

end SquareIce.TorusLimit.CommonLimit.Bridge
