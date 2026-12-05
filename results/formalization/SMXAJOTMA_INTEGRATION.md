# SMXAJOTMA — entropy, phase, obstruction and raw geometry integration

## Status

Base: `ccfcacbb943f5b847ffc2fa50bb9e53c6f332f79`; Lean 4.33.1;
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
The coordinator independently reviewed the seven accepted bounded packages,
including fresh source-only replay of every pending package and both offered
cache modes where applicable. Seven accepted packages were integrated. They
contain **11 production/client modules** and **seven independent audits**, plus
the umbrella and registry registrations. No accepted mathematical statement
was edited at integration.

The root incremental build succeeded with **2,440 local
SquareIce/Carleson/PicksTheorem modules**, **12 fresh elaborations** (the 11 new
production/client modules plus umbrella). The build used the existing compiled
baseline rather than a cold rebuild of every unchanged module. The complete
current registry independently passed **1,472 registered audits** across the
same **2,440 local sources**. There were 1,029 safe audits in 33 bundles and 443
independent audits, with 476 Lean invocations, no bundle replay, and no
reference replay. Only `propext`, `Classical.choice` and `Quot.sound` occurred
recursively. Full O1, `qip`, `MainMomentStatement` and `thm:main` remain open.
This is a collection of bounded and partly conditional formal advances, not a
construction of every named external source record or a proof of the full paper.

## m1 — actual colour-permutation invariance and small-box entropy

`Probability/RaySpinkaAlternatingColorEntropy` constructs exact finite
alternating-boundary configuration equivalences for every permutation of
`ZMod 3`, transports the normalized proper-colouring laws, and uses the full
finite local-mixing family and its limit uniqueness to prove arbitrary colour
permutation invariance of the actual large-diamond limit. The client proves
uniform one-site cylinder masses `1/3`, exact one-site and zero-box entropy
`log 3`, exact zero-box atoms, and
`Real.log 3 ≤ probabilityEntropy (boxLaw μ m)`. This is **not** the required
volume scaling: there is no factor `((m+1)^2)` and no
`IsMaxEntropyColoringLaw`. Actual finite-boundary maximal-entropy density and
balanced/anchored arrow-law identification remain missing.
`FiniteLocalMixingSourceInput` and the limit convergence are explicit premises.
Audit: **57 attributed entries**, **44 full signatures**, **13 metadata-only**
entries with actual `collectAxioms` result `[]`.

## m2 — concrete obstruction to using the unresampled charged pair

`Probability/RaySpinkaCoherentProtectedObstruction` constructs a negative
alternating smaller interior with nonzero mass in the actual retained two-search
charged law. Its literal common-cap success facts are unchanged, but the actual
raw colours and canonical alternating full-extension colours disagree with the
high field at an interior odd vertex. The source-diamond client, for `t ≥ 16`,
refutes a `ProtectedHistoryInput` based on the same charged law, any filtration,
constant small cap, literal five-part cap event and canonical raw source-colour
pair. This is specifically an obstruction to omitting the **joint common-interior
resampling** required by Ray--Spinka Step 3; it is not a theorem that every
coherent protected process is impossible. It proves no positive iteration,
coherent transition, convergence or O1 theorem.
Audit: **61 entries**, **49 full signatures**, **12 metadata-only** entries
with actual result `[]`.

## m3 — coherent phase, not balanced arrow-law identification

`Probability/RaySpinkaProtectedHistoryPhase` proves covariance of the actual
finite alternating-boundary laws under cyclic colour addition and derives it
at the large-diamond limit through cross-sequence local-mixing uniqueness.
Given `S : FiniteLocalMixingSourceInput ρ` and an arbitrary padding letter,
`exists_largeDiamondLimit_coherentPhase` constructs a proper limit with exact
source convergence, identifies the law as its anchored law with independent
uniform phase, and proves uniform colour at every vertex. A supplied genuine
`E1.BalancedPlaneLimit` gives the balanced vertex-colour marginal comparison.
This does not prove equality of anchored height/arrow laws, DLR/maximal-entropy
identification, a balanced-law construction, all-colour-permutation invariance
(the companion m1 module proves that separately), a protected process or O1.
Audit: **43 entries**, **33 full signatures**, **10 metadata-only** entries
with actual result `[]`.

## m4 — exact failed-prefix recursion and literal-initial obstruction

`Probability/RaySpinkaProtectedLaterRecursion` proves
`B(n+m) = B(n) ∩ shifted B(m)` with the inclusive shared endpoint, and on
`B(n)` identifies later stopping with stopping of the shifted success process.
It gives the general conditional-lower-bound integration inequality. For the
literal accepted initial two-attempt success predicate, only stage two can
succeed; later stop events are disjoint from its failed stage-two prefix.
Consequently a positive conditional later bound forces that precise failed
prefix to be null. This explains the need for a new retained-history kernel;
it does **not** prove that genuine later protected iterations are impossible,
and does not prove an arbitrary-`j` positive estimate or source process.
Audit: **37 entries**, **33 full signatures**, **four metadata-only** entries
with actual result `[]`.

## m5 — coherent common-plane geometry and statistics

`TorusLimit/O1CoherentCommonPlaneStatistics` constructs a common conull event
on one `commonLimitCertificate` model from the actual accepted AE crossing
interface. It retains the native finite geometry, exhaustive exterior circuits
and selected certificates, exact `sourceSameScaleCount` ordered physical
families for every root and real `t ≥ 32`, the AE count interface, radius/count
tails, source-energy moments and increment L2/L4 summability. It uses
`O1AECount.AEInterface`, not a stronger pointwise interface or
`ActualUniformPositiveCircuitInput`. Premises remain `H,U,A,hK,hZ,hX,hfirst`.
No DKKLM source record, canonical nesting proof, clipped-to-Jordan dictionary,
balanced-law construction or protected process is supplied.
Audit: **20 entries**, all with full signatures and recursive checks.

## m6 — exact sign-group comparison on the unconditioned interior law

`Probability/RaySpinkaUnconditionedSignGroup` uses root reflection on the
actual `interiorUniformLaw`, preserving the complete retained domain history
and complementing all realized signs, including the empty outcome. Nonempty
outcomes occupy exactly half of their complementary two-outcome orbit. This is
a `Z₂` symmetry, not sign-coordinate independence, a `2^(-n)` bound or
Proposition 4.1. Arbitrary-depth `EssentialDescendantGeometry` remains an input,
and no protected or balanced probability process is realized.
Audit: **15 entries**, all with full signatures and recursive checks.

## m8 — raw strict stages and raw same-domain child-height uniqueness

`Probability/RaySpinkaRawStoppedGeometry` proves every nonfinal
`StrictStageInterior` on the actual radius-ten survival carrier using outward
neighbours, the exact height difference and genuine domain nesting. It applies
to all admissible surviving heights at every `k<n`, not only simple or cone
representatives. `Probability/RaySpinkaRawChildUniqueness` proves that equal-domain
raw eligible circuits cannot be disjoint, hence the actual unqualified
`EssentialChildHeightUnique` for every parent. This is not positive-stage
`PrefixStageSaturation`, `EssentialChildEnvelope`, a complete stopped/reflection
geometry, raw-to-simple representation transfer, source fairness or probability.
Audit: **50 entries**, all with full signatures and recursive checks; no
metadata-only entries.

## Reproduction and archive evidence

Pending-member serial reproduction job `jmxal4eox` passed all nine runs:
m4, m3, m8 and m2 in both supported cache modes, followed by m1. The previously
accepted m5/m6 packages had their linked and regular-file coordinator replays.
Their installed bytes were rechecked against the accepted package sources.
The isolated integration was `.scratch/o1-entropy-protected-integration`.

- `BASE_SMXAJOTMA_ACCEPTED.sha256`: **26** source, registry, manifest, toolchain
  and build/verification-tool hashes checked before and after compilation.
- `BUILD_SMXAJOTMA_HLFET.log`: root build, 2,440 modules and 12 fresh
  elaborations; wall clock 21.14 seconds. This is an incremental build.
- `SMXAJOTMA_FULL_VERIFICATION.sha256`: one entry per current audit log,
  exactly **1,472** entries, plus accepted source/tool hashes and archive receipts.
- `verification/run-SMXAJOTMA-full.log.xz`: the actual complete new registry
  transcript, 3,089,688 bytes, SHA-256
  `78276c03fc5176bd3d6f7e01d0e21229cc9acc4ba393262978a703384109978c`.
  The 304,630,534-byte, 3,972,344-line raw transcript had SHA-256
  `771da627c3329e1185d9cd3ddf462f7c6d89790d69adb3fb40bddd8e29432a92`.
  `xz -t` passed and decompressed bytes matched the original transcript exactly.
- `SMXAJOTMA_ARCHIVE.json` and
  `verification/run-SMXAJOTMA-full-summary.log`: measured counts, hashes,
  38:22.18 registry wall time and maximum recorded RSS 8,120,892 KiB.

One attempted targeted audit was correctly rejected before any elaboration
because artifacts did not yet exist; the build was then run first. The failed
prebuild log was retained locally, not used as success evidence. The accepted
member handoffs were replayed in fresh source-only copies, then build and
targeted audits passed in 21.14 and 22.34 seconds respectively.

The full registry completed successfully with exit status 0. Its first archival
step failed only because `xz` wrote beside the raw file rather than at the
receipt path. No Lean rerun hid that failure: packaging was resumed explicitly
from the observed complete transcript, and again required the full 1,472/2,440
summaries, 476-invocation count and zero registry status. Current log/timestamp
validation and all source/registry hashes had already passed. The complete
manifest and all hashes were recomputed, the intended receipt was compressed
afresh, and XZ integrity/decompression comparisons succeeded. No reference
log was supplied or used to avoid current work.

## Next genuine gaps

1. Real finite-box maximal-entropy density/`IsMaxEntropyColoringLaw`, not a
   constant `log 3` bound; use correct primary entropy theorems.
2. Balanced anchored arrow-law identification from genuine DLR and local-mixing
   comparisons, not vertex colour equality alone.
3. Joint common-interior resampling and the genuinely later failed-history
   protected kernel, avoiding the two new concrete obstructions.
4. Positive-stage prefix stability and recursive child envelopes to finish the
   remaining stopped geometry without assuming raw-to-simple covering.
5. Actual unconditioned sign independence/tails and Proposition 4.1, beyond
   the proved `Z₂` orbit comparison.
6. Native-to-normalized DKKLM circuit/tree/arm realization as a source result,
   rather than another normalization wrapper around an assumed source record.
