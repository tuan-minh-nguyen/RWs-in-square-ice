import SquareIce.Probability.RaySpinkaStoppedProposition41
import SquareIce.Probability.RaySpinkaProposition41SelectedRadii

set_option warningAsError true

/-!
# Exact selected radii on the genuine multiscale essential trace

The existing stopped multiscale construction identifies every positive-prefix
loop with a complete diamond boundary of positive radius.  Canonical rightmost
selection therefore returns that source radius exactly.  The complete stopped
trace, including its terminal radius-zero loop, admits the same computation.

These are deterministic finite-trace identities.  They do not prove the
close-pair conditional probability estimate, the full `N' = n` tail, or any
infinite-volume statement.
-/

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

namespace SquareIce.RaySpinka.Proposition41SelectedRadii.Client

open SquareIce SquareIce.RaySpinka
open SquareIce.RaySpinka.StoppedProposition41
open SquareIce.RaySpinka.Proposition41StoppedApplicability
open SquareIce.RaySpinka.Proposition41AnnulusGeometry
open SquareIce.RaySpinka.Proposition41NativeAnnulus
open SquareIce.RaySpinka.Proposition41ContemporaryRadii
open SquareIce.RaySpinka.Proposition41SelectedRadii
open LoopGeometry

noncomputable section

/-- Every loop in the actual positive-depth multiscale prefix has an explicit
positive source radius which is exactly its canonical rightmost east-axis
crossing. -/
theorem multiscale_positiveTrace_selectedEastRadius {R r m : ℕ}
    (hbound : 2 * m + 2 ≤ r) (hrR : r ≤ R)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement R h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond r)
    (hheight : mid.height = (R : ℤ) - (r : ℤ))
    (hlevel : ((R : ℤ) - (r : ℤ)) % 2 = 0)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z) :
    ∀ δ ∈ genuineEssentialTrace m mid, ∃ n : ℕ,
      0 < n ∧ n + 2 ≤ r ∧
      δ.certificate.enclosed = diamond n ∧
      δ.height = (R : ℤ) - (n : ℤ) ∧
      selectedEastRadius δ = n := by
  intro δ hδ
  obtain ⟨n, hn, hnr, hd, hl, hc⟩ := multiscale_positiveTrace_loop_certificate
    hbound hrR hh hdom hheight hlevel hcone δ hδ
  exact ⟨n, hn, hnr, hd, hl, selectedEastRadius_eq_of_diamond_certificate hd hc⟩

/-- Every loop in the actual complete stopped multiscale trace has its
selected rightmost radius computed exactly, including the terminal zero-radius
loop. -/
theorem multiscale_completeTrace_selectedEastRadius (N : ℕ) (hN : 0 < N)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement (2 * N) h) :
    ∀ δ ∈ genuineEssentialTrace (N + 1) (multiscaleConeParentOf (2 * N) h hh),
      ∃ n : ℕ, n ≤ 2 * N ∧
        δ.certificate.enclosed = diamond n ∧
        δ.height = (2 * N : ℤ) - (n : ℤ) ∧
        selectedEastRadius δ = n := by
  intro δ hδ
  obtain ⟨n, hn, hd, hl, hc⟩ := multiscale_completeTrace_loop_certificate N hN hh δ hδ
  exact ⟨n, hn, hd, hl, selectedEastRadius_eq_of_diamond_certificate hd hc⟩

/-- On the positive multiscale prefix the canonical selected radius is both
strictly positive and realized by a literal circuit vertex. -/
theorem multiscale_positiveTrace_selectedEastRadius_pos_and_mem {R r m : ℕ}
    (hbound : 2 * m + 2 ≤ r) (hrR : r ≤ R)
    {h : ℤ × ℤ → ℤ} (hh : MultiscaleConeAgreement R h)
    {mid : EssentialLoopDatum h 0}
    (hdom : mid.certificate.enclosed = diamond r)
    (hheight : mid.height = (R : ℤ) - (r : ℤ))
    (hlevel : ((R : ℤ) - (r : ℤ)) % 2 = 0)
    (hcone : ∀ z ∈ mid.certificate.enclosed, h z = repeatedConeHeight R z)
    (δ : EssentialLoopDatum h 0) (hδ : δ ∈ genuineEssentialTrace m mid) :
    0 < selectedEastRadius δ ∧
      (((selectedEastRadius δ : ℕ) : ℤ), 0) ∈ δ.certificate.circuit := by
  obtain ⟨n, hn, _hnr, _hd, _hl, hselected⟩ :=
    multiscale_positiveTrace_selectedEastRadius hbound hrR hh hdom hheight
      hlevel hcone δ hδ
  exact ⟨by omega, (selectedEastRadius_spec δ).1⟩

/-- The source close-pair comparison on consecutive radii is exactly the
negation of `IsNotClosePair`; no approximate or merely annulus-based proxy is
used. -/
theorem closePair_iff_not_isNotClosePair (r : ℕ) (x y : ℝ) :
    (1 - closenessSlack r) * x ≤ y ↔ ¬ IsNotClosePair r x y := by
  unfold IsNotClosePair
  exact not_lt.symm

end
end SquareIce.RaySpinka.Proposition41SelectedRadii.Client
