# Handoff for the polar Markov and Ising results

Read [PROOF.md](polar-markov-and-ising/PROOF.md) and
[SCOPE.md](polar-markov-and-ising/SCOPE.md). Start from
`zeroWindingPMF_polar_conditional_fibre` and
`e8PMF_polar_conditional_bothZero` in
`SquareIce/TorusLimit/DKKLMPolarMarkov.lean`. These identities are on
the actual weighted states and preserve the literal `zeroWindingEvent L`.
Identify the explored regions of Lemma 19.4 with `PolarDomain` and check
the signed arcs, the crossing-square edge condition, and the event
restrictions for (329).

For Lemma 18.5, use `torusFactorizedEvenSpinWeight_lattice` in
`SquareIce/TorusLimit/DKKLMTorusIsingFactors.lean` and
`dualIsingWeight_fkg` and `dualIsingExpectation_le_of_le` in
`SquareIce/TorusLimit/DKKLMIsingLattice.lean`. Connect them through the
odd-spin completion count and the positive reveal decomposition in
SCOPE.md. Keep the E8 torus FKG theorem and its transfer to circuits with
both windings zero explicit. Prove the uniform lower bound in Lemma
19.4 before applying the adaptive-fibre decrement. Supply the local
inequality and the protective-event inclusion and disjointness on the
actual exterior fibres.

Verify with `tests/square_ice/DKKLMPolarAndIsingAudit.lean`. The root
imports and serial registry can be updated in the integration commit.
