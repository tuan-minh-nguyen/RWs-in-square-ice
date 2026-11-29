# Handoff for the weighted E8 spin law

This continues [HANDOFF_PIVOTAL_GATES.md](HANDOFF_PIVOTAL_GATES.md) and
Section 3 of [paper/main.tex](../../paper/main.tex).

The four modules from `DKKLMAuxiliary.lean` through `DKKLMSpinLaw.lean`
construct the finite spin and auxiliary-edge law of DKKLM Definition
18.1 on the square torus. They identify its support and normalized
density and prove its exact restriction to the actual both-zero-winding
arrows. At square ice the result recovers the uniform both-zero-winding
arrow law and the canonical two gauges. See
[the proof and the modulo-eight component count](e8-auxiliary-law/PROOF.md),
and [the verification and open obligations](e8-auxiliary-law/SCOPE.md).

Start from `spinPMF_apply_eq_weight` in
`SquareIce/TorusLimit/DKKLMSpinLaw.lean`. For fixed even spins and open
even edges, prove the odd-spin completion count by the two sign fields
constructed from the height modulo eight in the proof note. Then prove
the lattice condition and the conditional signed-edge comparison in
DKKLM Proposition 15.4 and Lemma 18.5. Keep the both-zero-winding
conditioning explicit for the partial-circuit step of Lemma 19.4.
