# Third-party notices

The Poisson-series portion of `Probability/PoissonClock.lean` was adapted by a
swarm member from `LatticeProb/Prob/PoissonClock.lean` in
<https://github.com/nitromannitol/Lattice-Probability>, commit
`0b6994229ccf31047ae7b654ecbec59496594700`, Apache License 2.0, Copyright 2026
Ahmed Bou-Rabee. The upstream file identifies additional earlier provenance in
`manhattan-formalization`. See the source header and `LICENSE-APACHE`.

`Analysis/DissipativeSkewOperator.lean` and `Analysis/OperatorSemigroup.lean`
are separately reviewed, namespace-adapted ports of the corresponding
`LatticeProb/Analysis/` modules from the same repository and commit. Their
headers record the changes. `Analysis/OperatorBounds.lean` adds a bundled
contraction-generator interface, inverse bounds and the resolvent identity.
The license and upstream `NOTICE-Lattice-Probability` are retained; build/test
evidence and paper normalization are in `results/formalization/DISSIPATIVE_SKEW.md`
and `results/formalization/OPERATOR_SEMIGROUP.md`.

Those adaptations rename the Poisson API and specialize it to explicit real
power series. The Euclidean lattice/path interface and clock-mixture estimate
are new work for this project. No compiled upstream artifacts are included.
