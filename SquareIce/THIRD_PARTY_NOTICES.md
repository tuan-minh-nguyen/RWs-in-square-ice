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


# Additional Wave 77 source-level adaptations

`Probability/ScaledSquareIceFiniteLargeJumps.lean` adapts the finite-large-left-
jump proof from `BrownianMotion/StochasticIntegral/Cadlag.lean` in
<https://github.com/RemyDegenne/brownian-motion>, immutable commit
`8fd8dc52830cdd07cf9cc8eadd533e284425fa6f`, source SHA-256
`7921daf6818fa7506ef0a9eddd7af3eca90a448796ba768e0a5f955b79efb653`.
Copyright 2025 Rémy Degenne, Apache License 2.0. The proof was independently
re-elaborated for the project's distinct `CadlagInterval` witnesses on Lean
4.33.1. Only this argument was ported; unrelated brownian-motion files with
unfinished proofs were not imported or relied upon.

`Probability/NormalizedContinuousRealObservationMaximal.lean` natively
re-elaborates discrete maximal-L2 mechanisms from TauCeti PR35836 at immutable
head `66e2293210855c0689c971f78fe4637a9a34eca3`, particularly
`Probability/Martingale/MaximalInequality/L2.lean` (source SHA-256
`4aed13592f15dc88e34fe7ed6a1630f45645c4ca188bff8eddb3fdc9fed9724a`),
`ContinuousL2.lean` and the norm-submartingale helpers. Copyright 2026 The Tau
Ceti contributors, Apache License 2.0. The public PR was recorded closed and
unmerged; these are source-level ports, not a claim about its base branch or
upstream proofs of square-ice theorems. All square-ice filtrations, moment
estimates and path/right-continuity evidential steps are native root arguments.
No foreign compiled artifacts or toolchain dependencies were added.

# Additional Wave 78 source-level adaptation

`Probability/CorrectedArrivalJumpDictionary.lean` natively re-elaborates the
finite-window monotone-arrival enumeration mechanism reviewed in
`LevyStochCalc/Poisson/JumpTimes.lean` from
<https://github.com/cgarryZA/LevyStochCalc>, immutable commit
`59d2f3a8da3b6bb807e595b26721177099622dc3`, source SHA-256
`9d24dfeaafaa38933c5271462af30abcfeb5c6588bbdc888a0e1ed39c9087466`.
Copyright Christian Garry, Apache License 2.0, upstream toolchain 4.32.0.
The source header preserves that attribution. The choice-free `Fin` indexing,
all count/window arithmetic and the complete corrected-path discontinuity
results were elaborated here under 4.33.1. No upstream compiled artifact,
stopping conclusion or spatial-future independence theorem was imported.

The same repository's cadlag-jump, finite-jump-sum and modified-martingale
bodies, and `chenle02/LeanLevy/Processes/Cadlag.lean` at commit
`7e73fd9b23ad52956ec2756a815889a783131ce4` (MIT, LeanLevy Contributors,
Lean 4.32.0), were inspection-only for this wave. No code was copied from the
MIT file and no uniform-limit or filtration-right-continuity premise was
inferred from it. The seven other new modules and the late corrected-
right-continuity artifact use the native root and pinned Mathlib arguments
described in their source comments and `results/formalization/WAVE78.md`.

# Wave 79 inspection boundaries (no new adapted text)

The new accepted native modules cite no imported foreign code. The coordinator
read `Atlas` `MathlibExt/Probability/Martingale/FunctionalCLT.lean` at
`686c8b885d3a9b48fd60a85e14ed4d1e22a9cc5e` (Meta, Apache-2.0 with its additional
initial restriction retained in the review tree) and TauCeti's continuous-volume
`Analysis/Fourier/MihlinHormander.lean` and `Analysis/Distribution/Sobolev.lean`
at `99132078e53b2537807e50bd1835ab67c46ed3e4` (The Tau Ceti contributors,
Apache-2.0). Their source bodies and toolchains remain separate. No Atlas/TauCeti
declaration was integrated to prove the missing J1 Borel identification, discrete
Mikhlin multiplier or augmented transference theorem, and no foreign artifact
was used. Exact hashes and native/inspection distinctions are in
`results/formalization/QIP_PUBLIC_SOURCES.md` and `WAVE79.md`.
