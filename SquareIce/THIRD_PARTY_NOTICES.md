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

# Wave 82 discrete-Lenglart source-level adaptation

`Probability/FiniteGridLenglartStoppedIncrement.lean` adapts the conditional-
expectation product identity, predictable indicator Itô isometry, truncation
arithmetic and stopped-window inequality from
`MathlibExt/Probability/Martingale/MartingaleTightness.lean` in
<https://github.com/facebookresearch/atlas-lean>, immutable commit
`47c3de095f794cbbc4a749c1cacedb091bee7fe2`, upstream toolchain Lean 4.36.0.
Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.
The opening upstream ML-use restriction notice is retained verbatim at the
start of `LICENSE-ATLAS`, followed by the complete Apache License 2.0. This
adaptation is independently re-elaborated under the project's Lean 4.33.1 and
Mathlib pin, renamed where needed, and specialized to the native square-ice
predictable variation. The public process and normalized-path wrappers are
new. No foreign compiled artifact or additional mathematical axiom is used.

# Further Wave 82 source-level adaptations

`SixVertexWindingDictionary.lean` carefully reuses the row-count, base-row
restriction and restricted partition definitions from
`PottsDiscontinuity/SixVertex/Defs.lean` in
<https://github.com/zijie123123/PottsDiscontinuity-lean>, immutable commit
`435fb57856860eda7a65c8fec9e5fb29eff2b46b`, upstream Lean 4.35.0-rc3,
Apache 2.0. `LICENSE-POTTS_DISCONTINUITY` is the verbatim upstream licence.
The source all-NeZero configuration/ice/winding equivalence and cardinality
proofs are re-elaborated natively; no external transfer, trace or conditional
sign theorem is used. Vertical half-filling is kept distinct from the native
balanced constraint. The complete source-level adaptation record is the m8
package under the private `smwvqqtfn` review tree.

`Analysis/FejerCircle.lean` is a byte-for-byte native source co-elaboration of
`FejerProject/Fejer.lean` from <https://github.com/Cimino10/FejerProject>,
immutable commit `339e782c23aa9e831d11036d601e945fed5e18f8`, upstream Lean
4.34.0-rc2. Copyright (c) 2026 Nicholas Cimino. All rights reserved; it is
carried in the source header, with the verbatim Apache 2.0 licence in
`LICENSE-FEJER_PROJECT`. No source bytes or foreign compiled artifacts are
imported. This file is built natively under root Lean 4.33.1 and Mathlib.
`Analysis/RegularFejerRawApproximation.lean` supplies the square-ice periodic
kernel/tail application and keeps the smoothness and dimension restrictions
explicit.

# Wave 83 dyadic-stopping source-level adaptation

`Probability/CorrectedNaturalDyadicCeiling.lean` adapts the finite-NNReal dyadic
ceiling/floor arithmetic, grid-step bounds, antitonicity, convergence and
stopping-time preservation from `MarkovProcess/Path/StoppingTimeDyadicCeiling.lean`
in <https://github.com/scottnarmstrong/MarkovProcess>, immutable commit
`2486404169c10c774164626503aba4ed7c1f0da5`, upstream Lean 4.35.0 and Apache
2.0. Copyright (c) 2026 Scott Armstrong. All rights reserved, retained in the
source header and `LICENSE-MARKOVPROCESS`. The source syntax/namespace was
adapted to the root Lean 4.33.1 environment; the finite WithTop conversion,
common T+1 bound and actual corrected-natural constructor are new here.
No foreign compiled artifact or restart/class-DL/tightness conclusion is used.

# Wave 84 bounded-stopping source-level adaptations

`Probability/CorrectedNaturalArbitraryStoppedFourth.lean` adapts the private
from-above stopped-value convergence lemma of
`TauCeti/Probability/Process/StoppingApproximation.lean`, public PR32193 at
`94ac3a4f16f080d638dee2403b3e347e22939c61`, Lean 4.36.0-rc2 and Apache 2.0,
specialized to `ℝ≥0`. Its actual càdlàg, moment, UI and arbitrary-bounded-time
instantiations are new native SquareIce code.

The independently reviewed late file
`Probability/ContinuousCorrectedNaturalArbitraryOptionalSampling.lean`
re-elaborates the conditional-expectation UI, capped right-grid stopping,
set-integral optional sampling and ordered tower arguments of
`TauCeti/Probability/Martingale/ContinuousStopping.lean`, public PR36784 at
`85cb88f567651e41d29f2ac3100d1b3d7ed92b58`, Lean 4.36.0-rc2 and Apache 2.0.
The countable-fibre strong-progressivity construction and literal corrected
natural-path applications are new here. Its deterministic-pair client in
`Probability/ArbitraryOptionalSamplingClient.lean` is kept explicitly.

The PR metadata records closed and unmerged status under those titles; the
public PR refs were nevertheless resolved to the exact commit objects above.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved, retained in
the module headers. The full Apache 2.0 licence is retained at `LICENSE-TA_CETI`.
No foreign `.olean`, unverified PR claim, or dependency replacement is used.
The optional results remain bounded; neither class DL nor a normalized bracket
is inherited.
