import SquareIce.Probability.RaySpinkaAdaptiveDeepHistory

set_option warningAsError true
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-!
# Paired stopped-recursion client for deep stable-fibre histories

Two independently specified reference histories may describe the two sides of
one surviving paired stopped iterate at a common depth. The client identifies
both actual current-height/enclosed-domain views. It does not factor the
ordered pair's correlated history, construct a history on its own, or supply a
positive paired-survival probability.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.AdaptiveDeepHistory.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.GenuineExplorationLawM2
open SquareIce.RaySpinka.SourceSimpleRecursion
open SquareIce.RaySpinka.PairedAdaptiveRecursion
open SquareIce.RaySpinka.AdaptiveDeepHistory
open SquareIce.RaySpinka.AdaptiveDeepHistory.History

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable {v : ℤ × ℤ}

/-- Actual high and low marginals of a surviving paired stopped iterate,
identified through two complete stable-fibre histories at the same depth. -/
theorem paired_stopped_history_views {ch cl : InteriorCurrent v}
    (H : History ch) (K : History cl) (h : H.fibre) (k : K.fibre) (n : ℕ)
    (hH : H.length = n) (hK : K.length = n) {p q : OrderedCurrentPair v}
    (hph : currentView p.high = currentView (startCurrent h))
    (hpl : currentView p.low = currentView (startCurrent k))
    (hq : pairedSourceSimpleStoppedIterate n p = some q) :
    currentView q.high = currentView (terminalSource h) ∧
      currentView q.low = currentView (terminalSource k) := by
  obtain ⟨th, hth, hviewh⟩ := exists_sourceSimpleStoppedIterate_view H h hph
  obtain ⟨tl, htl, hviewl⟩ := exists_sourceSimpleStoppedIterate_view K k hpl
  have hsingleh : sourceSimpleStoppedIterate n p.high = some q.high :=
    pairedSourceSimpleStoppedIterate_high hq
  have hsinglel : sourceSimpleStoppedIterate n p.low = some q.low :=
    pairedSourceSimpleStoppedIterate_low hq
  have heqh : th = q.high := by
    apply Option.some.inj
    rw [← hH] at hsingleh
    exact hth.symm.trans hsingleh
  have heql : tl = q.low := by
    apply Option.some.inj
    rw [← hK] at hsinglel
    exact htl.symm.trans hsinglel
  constructor
  · rw [← heqh]
    exact hviewh
  · rw [← heql]
    exact hviewl

/-- The high-coordinate specialization used by the retained-high-exterior
client in the accepted paired recursion. -/
theorem paired_stopped_history_high_view {ch : InteriorCurrent v}
    (H : History ch) (h : H.fibre) {p q : OrderedCurrentPair v}
    (hph : currentView p.high = currentView (startCurrent h))
    (hq : pairedSourceSimpleStoppedIterate H.length p = some q) :
    currentView q.high = currentView (terminalSource h) := by
  obtain ⟨t, ht, hview⟩ := exists_sourceSimpleStoppedIterate_view H h hph
  have hsingle : sourceSimpleStoppedIterate H.length p.high = some q.high :=
    pairedSourceSimpleStoppedIterate_high hq
  have heq : t = q.high := Option.some.inj (ht.symm.trans hsingle)
  rw [← heq]
  exact hview

end
end SquareIce.RaySpinka.AdaptiveDeepHistory.Client
