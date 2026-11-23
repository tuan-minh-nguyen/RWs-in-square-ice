import SquareIce.Probability.KmtEndpoint

open SquareIce.SourceAssessment.KMT

#check @Sample
#check @centeredIncrement
#check @prefixError
#check @terminalError
#check @prefixExceeds
#check @terminalExceeds
#check @prefixError_last
#check @terminalExceeds_subset_prefixExceeds
#check @measureReal_terminalExceeds_le

#print axioms prefixError_last
#print axioms terminalExceeds_subset_prefixExceeds
#print axioms measureReal_terminalExceeds_le

-- Aggregate smoke test: all declarations in this artifact elaborate together,
-- and its central adapter can be used with the source's real-valued product carrier.
example {n : ℕ} (Q : MeasureTheory.Measure (Sample (n + 1)))
    [MeasureTheory.IsProbabilityMeasure Q] (C K lam x : ℝ) (hx : 0 ≤ x)
    (hKMT : ∀ y : ℝ, 0 ≤ y →
      Q.real (prefixExceeds (n + 1) C y) ≤ K * Real.exp (-lam * y)) :
    Q.real (terminalExceeds (n + 1) C x) ≤ K * Real.exp (-lam * x) :=
  measureReal_terminalExceeds_le Q C K lam x hx hKMT
