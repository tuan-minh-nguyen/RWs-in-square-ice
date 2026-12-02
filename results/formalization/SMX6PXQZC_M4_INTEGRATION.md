# SMX6PXQZC m4 integration — exact DKKLM square low circuit

Parent: `8dec7017b264bec1a442fc973fa59433ea05f147` (which integrated m5).
The second accepted package adds the canonical probability source
`SquareIce/Probability/DKKLMSquareLowCircuit.lean`, its native parity client,
and one dynamic registered audit. It supplies a deterministic low-circuit
input on the existing enlarged square. It is not a 44-level or probability
completion.

## Mathematical content

On an odd-width square, `squareEvenZeroBoundary` assigns exact height zero on
the canonical even boundary. For any global `f` agreeing with an actual
`SignedHom` for that boundary on the whole `squareEvenDomainFaces`,
`squareEvenBoundaryWalk_eq_zero_of_extension` transports the exact zero
values to every vertex of the canonical walk. Hence
`evenSpin_squareEvenBoundaryWalk_eq_one_of_extension` gives the selected spin
`signPow 0 = 1`, without deducing a sign from an unsigned bound.

The canonical chain, endpoint closure, nodup and length certificates then
prove
`exactLevelAgreementCircuit_squareEvenBoundaryWalk_zero`:
`ExactLevelAgreementCircuit f 0 (squareEvenBoundaryWalk a m)`.
In particular the same list is also a `SignedAgreementCircuit f 1`. The proof
uses the native diagonal-adjacency format and the genuine boundary conditions;
there is no auxiliary model, frozen-measure assertion or off-domain lift.

`exists_squareEvenBoundary_zeroCircuit_enclosure` combines that exact circuit
with the existing canonical graph `IsCycle`, its literal support equality and
the face-centre bounded `diagonalWalkTrace` region at `(a+1,a+1)`. It does not
silently replace that trace by `agreementCircuitPolygon` or claim the missing
agreement-polygon `boundedComplementInterior` bridge.

The client defines a canonical global parity height by `levelFloorValue 0`.
At the first native scale `(a,m)=(-3,5)` it agrees with
`squareEvenZeroReference` on the whole finite domain, constructs the exact low
circuit and its same-walk enclosure, and checks the real 23-entry cycle by
ordinary `decide`.

## Exact remaining boundary

This package does not prove the ordinary height-100 estimate, the low
`h ≤ 10` probability law, ordinary-to-intermediate level-set/IVT extraction,
the intermediate circuits `12,14,...,98`, agreement-polygon surrounds
identification, recentering or domain-law transport, or a uniform
normalized-fibre 44-level count. In particular the deterministic exact zero
circuit is not promoted to a positive probability estimate or to general
O1/O2/O3, `qip`, `MainMomentStatement` or `thm:main`.

The cited DKKLM source check is limited to Section 16.2/Lemma 16.5 and its
statement; it does not discharge the labelled sources or their applications.
All testing is on the mathematical objects in the assigned BASE.

## Review and verification

The coordinator read the full mathematical sources and checked them against
the actual `NonnegativeExactBoundary.signedCondition_data_iff` equivalence,
canonical boundary construction, `ExactLevelAgreementCircuit` and
`SignedAgreementCircuit` definitions. This confirms that the source law
imposes height zero rather than merely bounding absolute height, and that
canonical adjacency and symmetry establish the literal selected-spin circuit.

Independent `SMX6PXQZC_M4_COORDINATOR_REPLAY.log` passed in 23.43 seconds at
exact BASE/pins, with canonical shared lock, fail-closed scanner and
read/UTF-8/empty/link oracles, absolute-source overlay, real copied state,
fresh warning-fatal source/client/audit/assigned-BASE-root elaboration,
regular native OLEans and source/cache/package integrity. The dynamic census
is **20 entries = 15 source (including six canonical private) + five client**.
Every entry has its full `@` signature and individual axiom collection; only
`propext`, `Classical.choice` and `Quot.sound` occur.

Integrated source, client and audit files match the accepted package exactly.
`BUILD_SMX6PXQZC_M4_TARGETED.log` freshly elaborates these two modules and the
root umbrella, giving **2,141 modules** in 8.13 seconds.
`verification/run-SMX6PXQZC-m4-targeted.log` selects the new audit among
**1,333 registered audits**, scans all **2,141** local sources and passes in
8.56 seconds with only permitted axioms. These targeted cache-assisted checks
are not a cold build or the successor full-registry gate, and are not a proof
completion claim.
