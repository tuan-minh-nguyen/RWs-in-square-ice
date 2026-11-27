# Public upstream sources and reuse ledger

**Current single-file notice location:** all complete third-party licences and
notices for recycled `SquareIce/` code are consolidated in
[`SquareIce/THIRD_PARTY_NOTICES.md`](../../SquareIce/THIRD_PARTY_NOTICES.md).
Older records below that name per-package files refer to the former package
layout; every complete notice was preserved verbatim in that one file.

The user supplied three public repositories for proof reuse. They were fetched
read-only into `.scratch/upstream/` for exact source inspection. Their upstream
repositories were not changed.

## SuperdiffusionCLT

- URL: https://github.com/scottnarmstrong/SuperdiffusionCLT
- Inspected commit: `86a3370af08834e804bbb307b6f10e9157036dbe`.
- License: Apache-2.0.
- Relevant content: response fields and cell recursions, whole-space energy,
  sharp diffusivity asymptotics, stationary generators and convergence.
- Compatibility: pins Lean 4.35. Candidates must be ported to the project's
  Lean 4.33.1 APIs, not imported by changing the project toolchain.
- Fidelity constraint: independent-shell/Gaussian hypotheses and the Brownian
  continuous-PDE setting must not be silently applied to square ice.

## CoarseGraining

- URL: https://github.com/scottnarmstrong/CoarseGraining
- Inspected commit: `310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be`.
- License: Apache-2.0.
- Relevant content: Hilbert minimization, first variation, response identities,
  block formalism, and finite-exponent Calderón–Zygmund infrastructure.
- Compatibility: pins Lean 4.35. Its continuous elliptic/PDE setting needs an
  explicit faithful bridge to the actual discrete square-ice cell operators.
- Method used in accepted `CellResponse.lean`: the first-variation method was
  checked against this commit; no upstream proof text was imported.

## openai/math

- URL: https://github.com/openai/math
- Inspected commit: `4eaee87548250b2682affda7d05d947c05554bae`.
- License: Apache-2.0 under `lean/LICENSE`.
- `lean/OAI/Probability` contains reusable probability techniques, but the
  six-vertex GFF preprint itself has **zero Lean files** in this checkout.
- No six-vertex/DKKLM theorem is inferred from that preprint or from unrelated
  Ising/probability code. No code was adopted in the accepted conditional
  cylinder-mixing module.

## Current public-code recheck

A fresh public search found the repositories above at the same inspected HEADs;
no hidden square-ice formalization or ready-made DKKLM theorem appeared.  A
search for six-vertex Lean code returned unrelated graph/LP repositories, not
this statistical-mechanics model.  Public searches used only project/topic
keywords, not private source text.

The following exact Lean files were inspected, rather than relying on search
snippets:

- [`CoarseGraining/.../HodgeProjectionL2.lean`](https://github.com/scottnarmstrong/CoarseGraining/blob/310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be/Homogenization/Book/Ch01/Theorems/HodgeProjectionL2.lean)
  proves `inner_toHilbertVectorL2OfVecField_eq_zero_of_isPotentialZeroTraceOn_of_isSolenoidalOn`
  and `unitHodgeProjectionL2Estimate`.  Its argument is useful for the
  projected-energy campaign: derive orthogonality first, then the exact norm
  identity, rather than mistaking a contraction for energy equality.  It is
  continuous PDE code and does not identify the finite-range square-ice
  projection or its residual datum.
- [`CoarseGraining/.../Projection.lean`](https://github.com/scottnarmstrong/CoarseGraining/blob/310d1a6bab3ba2d398cdaffec32f3c9d4b5a24be/Homogenization/Multiscale/Projection.lean)
  contains cube-projection/increment identities.  Those triadic Euclidean
  averages are not the square-ice environment projection and do not discharge
  any CBC hypothesis.
- [`openai/math/.../CriticalZ3/Main.lean`](https://github.com/openai/math/blob/4eaee87548250b2682affda7d05d947c05554bae/lean/OAI/Probability/CriticalZ3/Main.lean)
  contains production symmetry and critical-cluster-finiteness declarations.
  The separate `ComparatorChallenges/CriticalPercolation.lean` contains an
  intentional `sorry` in its challenge statement; it must never be imported as
  evidence.  Neither file proves an alternating-arm estimate for square ice.

`SuperdiffusionCLT` and `CoarseGraining` currently pin Lean 4.35.0-rc2, while
this project is Lean 4.33.1.  Code reuse therefore remains source-level
adaptation followed by local compilation, never toolchain migration.  The
remote HEAD of `MarkovProcess` has advanced beyond the pinned inspected
commit; the checked local cache was not changed, and a declaration from a
newer revision will require its own statement/proof audit before use.

## Carleson

- URL: https://github.com/fpvandoorn/carleson.
- Inspected and vendored commit: `7ffacc834e6cbd6bd75bd78b890a275eae7a2d29`,
  whose subject is `bump to the v4.33.0 toolchain (#639)`.
- License: Apache-2.0; `Carleson/LICENSE` is the verbatim upstream notice.
- Vendored content: exactly the audited 34-file import closure of
  `Carleson/TwoSidedCarleson/WeakCalderonZygmund.lean` and
  `Carleson/ToMathlib/RealInterpolation/Main.lean`, recorded in
  `carleson-files.txt` and hashed in `carleson-sources.sha256`.
- Verified source delta: only the compatibility instance rename
  `instSupSetPFun` to `pfunSupSet` in
  `Carleson/ToMathlib/MeasureTheory/Measure/NoAtoms/Basics.lean`, needed to
  avoid a duplicate instance identifier. All putative declarations are kept.
- The source is compiled with the active direct Lean 4.33.1 binary by
  `scripts/build_square_ice.py`; the upstream toolchain is not migrated.
- The 34-source audit found no active `sorry`, `admit`, or `axiom` and no
  `Challenge`/`Solution` imports. Its broad weak-(1,1) and interpolation
  theorems have explicit standard-axiom dependencies. No separate continuous
  square-ice or first-family claim follows from their presence.
- `InfiniteVolume/SingularReciprocalWeak11.lean` is the square-ice-specific
  one-dimensional reciprocal specialization. Its `volume` on `ℤ` is counting
  measure, its strong type uses existing reciprocal L² bounds, and its weak
  type uses the vendored general CZ theorem. Its constant types are fixed;
  this is not yet a first-family multiplier theorem.

## MarkovProcess (required dependency of SuperdiffusionCLT)

- URL: https://github.com/scottnarmstrong/MarkovProcess
- Inspected pinned commit: `666cda029098a1106914fc9fa7abd1727573284a`.
- License: Apache-2.0.
- Adapted in `Analysis/ContractiveResolvent.lean`: positive-shift,
  dense-core convergence, and the contractive-resolvent API from
  `Semigroup/PositiveShift.lean`, `Semigroup/DenseCoreConvergence.lean`, and
  `Semigroup/ContractiveResolvent.lean`. Its attribution, the deliberate
  `RCLike` generalization, and the separate square-ice downstream results are
  recorded in `ContractiveResolvent.lean` and `RESOLVENT_RESCUE.md`.
- Relevant content: kernels, resolvents, semigroups, Feller processes,
  trajectory and Feynman–Kac APIs.
- Compatibility: also requires explicit Lean 4.33 porting rather than a
  toolchain replacement.

## JordanPick (adopted planar-geometry dependency)

- URL: https://github.com/rkirov/jordan_pick
- Inspected and vendored commit: `7905cd4c75038b823a8204e5474996905dd50800`.
- Upstream toolchain: Lean 4.35.0; local rebuild uses Lean 4.33.1 and the
  project's Mathlib, with no migration.
- License: Apache-2.0. `PicksTheorem/JORDAN_PICK_LICENSE` and the adaptation notice
  `PicksTheorem/JORDAN_PICK_NOTICE` are retained.
- Content: 14 top-level `PicksTheorem` modules for simple lattice polygons,
  winding, exterior components, and polygonal Jordan separation. All are
  rebuilt by the root build and scanned by the root verifier.
- Compatibility: only the four local `ite`/`dite` proof-name lemmas in
  `Defs.lean`, plus the change from the JordanPick directory/library prefix to
  top-level PicksTheorem imports. Other vendored theorem statements and proofs
  are unchanged. See the exact diff and packaging notes in the relocated notice.
- `TorusLimit/SourceJordanArm.lean` is a square-ice-specific consumer of those
  definitions. Its circuit polygon and segment proofs use the original signed
  agreement circuits and the existing graph-separation API. No upstream
  circuit existence, square-ice probability, or DKKLM tail follows merely
  from adoption of the geometry library.

## Verification policy for adaptation

For every externally inspired component: record exact commits and provenance,
retain required license notices, compare the exact statement with `main.tex`,
compile against the current project, and run `#print axioms` on significant
results. No `sorry`, `admit`, custom axiom, unsafe shortcut, upstream challenge
statement, or unproved independent-shell/Gibbs replacement is accepted.
Accepted and integrated modules appear in the separate wave ledgers and build
logs; this source inventory alone is not a proof claim.

## Wave 82 source-level native adaptations

- `facebookresearch/atlas-lean`, commit
  `47c3de095f794cbbc4a749c1cacedb091bee7fe2`, upstream Lean 4.36.0. The
  stopped-window Lenglart proof in `Probability/FiniteGridLenglartStoppedIncrement.lean`
  adapts the complete relevant private mechanism from
  `MathlibExt/Probability/Martingale/MartingaleTightness.lean`.
  `SquareIce/LICENSE-ATLAS` retains the full opening ML-use notice and Apache
  2.0 licence. The source header and `THIRD_PARTY_NOTICES.md` retain the Meta
  attribution and compatibility changes. No upstream artifact is imported.
- `zijie123123/PottsDiscontinuity-lean`, commit
  `435fb57856860eda7a65c8fec9e5fb29eff2b46b`, upstream Lean 4.35.0-rc3,
  Apache 2.0. The literal rowUp, absUp and restricted partition definitions
  used by `SixVertexWindingDictionary.lean` are natively companion-defined,
  with the complete unit-weight winding proof elaborated here.
  `SquareIce/LICENSE-POTTS_DISCONTINUITY` retains the licence.
- `Cimino10/FejerProject`, commit
  `339e782c23aa9e831d11036d601e945fed5e18f8`, upstream Lean 4.34.0-rc2 and
  Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`, Apache 2.0.
  `Analysis/FejerCircle.lean` is the selected complete source, byte-identical,
  re-elaborated on the pinned Lean 4.33.1/Mathlib environment. The source keeps
  Nicholas Cimino's notice and `SquareIce/LICENSE-FEJER_PROJECT` is the verbatim
  licence. `RegularFejerRawApproximation.lean` is the native regular-periodic
  kernel application, not an external singular-Mikhlin theorem.

These three adaptations also have per-member retained source bodies and hashes
in the `.ultramath/smwvqqtfn` review workspaces. Complete co-elaboration is
under our Lean 4.33.1/Mathlib pins, not those of the upstream repositories.

## Wave 83 dyadic-ceiling adaptation

`Probability/CorrectedNaturalDyadicCeiling.lean` natively adapts the finite
NNReal dyadic development from `MarkovProcess/Path/StoppingTimeDyadicCeiling.lean`
in `scottnarmstrong/MarkovProcess` at revision
`2486404169c10c774164626503aba4ed7c1f0da5`, upstream Lean 4.35.0 and Apache
2.0. `SquareIce/LICENSE-MARKOVPROCESS` is the verbatim upstream licence and
the retained source header credits Scott Armstrong (2026). The finite WithTop
conversion, common T+1 bound and corrected-natural packaging are new native
proofs; module/public syntax was adapted to ordinary Lean 4.33 imports and
native namespaces. No restart or class-DL consequence is inherited. The exact
chain is re-elaborated and axiom-audited in [WAVE83.md](WAVE83.md); source
provenance and reproduction material is retained in
`.ultramath/smwvsfu4z/m6/`. Unrelated `formal-mathfin` mechanisms reviewed
alongside it remain inspection-only and are not imported.


## Wave 84 bounded-stopping source adaptations

- TauCeti PR32193, exact head `94ac3a4f16f080d638dee2403b3e347e22939c61`,
  toolchain Lean 4.36.0-rc2, Apache 2.0, copyright The Tau Ceti contributors.
  `Probability/CorrectedNaturalArbitraryStoppedFourth.lean` adapts the private
  finite from-above stopped-value convergence argument from
  `TauCeti/Probability/Process/StoppingApproximation.lean`, specialized to
  `ℝ≥0`, then adds actual corrected-natural moment and UI consequences.
- TauCeti PR36784, exact head `85cb88f567651e41d29f2ac3100d1b3d7ed92b58`,
  toolchain Lean 4.36.0-rc2 and the same upstream Mathlib, Apache 2.0. The
  independently reviewed late `ContinuousCorrectedNaturalArbitraryOptionalSampling`
  natively re-elaborates capped stopped-measure convergence, CE-uniform
  integrability, set-integral optional sampling and the ordered tower argument.
  Its countable-fibre proof of strong progressivity is new, not a copied theorem.
  Its deterministic-pair client is retained as `ArbitraryOptionalSamplingClient`.

Both public PR metadata records were explicitly checked as **closed and
unmerged**, notwithstanding title naming. These exact commit objects and source
bodies are independently re-elaborated on our Lean 4.33.1 pinned environment.
The complete licence is retained at `SquareIce/LICENSE-TA_CETI`, and the
per-member manifests under `.ultramath/smwvtpmd6/` include source body,
upstream provenance and copyright. No upstream compiled artifact, replacement
toolchain, normalized covariation or class-DL conclusion is imported.

## Wave 95 weighted reflection/fibre adaptation

`Analysis/CellJoinedReflectedFold.lean` is a native weighted-rectangle
adaptation of the complete reflection/fibre and nonnegative folded-sum
arguments in `nitromannitol/Percolation-Cluster-Homogenization`, immutable
revision `14d0d209af3261da9a24da0e3f41426c69237885`, source
`PercolationClusterHomogenization/Proofs/Cluster/SobolevFold.lean`, Apache-2.0,
upstream Lean 4.32.0. The coordinator re-read that exact source and its
`LICENSE`. No foreign compiled artifact or upstream Sobolev/Moser statement is
used. The actual endpoint half-weights give a coordinate weight ratio at most
two and vertex weight ratio at most four, hence the bounded nine-fibre moment
factor $36$, not an unweighted free-cube factor nine. The late abandoned
`CellJoinedReflectedEnergy.lean` draft is explicitly excluded: its seam
orientation, edge fibres and weighted energy bound remain open. Attribution is
in the single `SquareIce/THIRD_PARTY_NOTICES.md` file and in the module header.
