# O1/O2/O3 accepted integration (smx4xkunk)

## Bounded results

Three additive packages were independently replayed and accepted on frozen
base `7b3e103cc1181231f215a4adb8facde306d8dee1`.

### O2 occupation at the qtnorm logarithmic scale

`O2ActualManuscriptLogScale` applies the verified manuscriptEll estimate and
directly combines it with the previously proved `manuscriptEll_le_qtnormLog`.
Under the exact existing `|log(sqrt T/2^N)| ≤ c log(2+s)` and `N ≤ c*s^2`
inputs, the actual summed low-frequency whole-horizon occupation has the
bound `ofReal (C'*(T^4*(log(2+s))^8))`. The constructed uniform constant is
`C' = C*(7+9c)^8`. Summability, the exact massive/half-Dirichlet right
inverse, both original manuscriptEll norm bounds and the real-source a.e.
identity are preserved. Scale relations, reversal/E3/crossing/finiteness and
all large-horizon premises remain explicit. This is a scale corollary, not a
separate completed qtnorm/qlow8, qcur, multiplier or physical-response result.

### O3 near covariance from centered second moments

`O3ActualCellSecondMomentNear` defines the exact centered second-moment
budget `A = ∑q ∫ (observable(cq)-mq)^2`. Finite-range pair integrability
supplies square integrability, integral Cauchy--Schwarz bounds every signed
pair integral by `sqrt(Sq)*sqrt(Sq')`, and `0 ≤ Sq,Sq' ≤ A` gives the uniform
bound `≤ A`. The near premise of the actual grid covariance estimate is
therefore discharged without a pair-maximum, independence, equal energies or
means. The resulting grid bound is exactly
`A*((2*d+1)/N)^2+B`, retaining only the genuine signed far covariance input
and its nonnegativity. The native actualOddFiniteField/cellCoarse client has
no hnear/hA/hstat premise. The empty-grid budget is zero; the grid estimate
retains positive N. No useful bound on A or far covariance rate/celav is
claimed.

### O1 circuit entry/exit arcs and two ordered crossings

`ActualCircuitRectangleArcs` proves that a contiguous infix of a signed
agreement path is again a signed agreement path, avoiding arbitrary sublists
that could break diagonal adjacency. With exact head/last, endpoint progress
and rectangle support data, such an infix gives a literal `CrossesFrom`. One
+1 and one -1 arc with strict start order supplies `HasOrderedCrossings ... 2`,
`2 ≤ orderedCrossingCount` and `2 ≤ actualOrderedCrossingZ`. Jordan-nested
alternating circuits provide the signs and disjointness only through their
accepted fields. The charged full-plane client proves the genuine numerical
bound `2 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0`.

No entry/exit arc extraction from arbitrary components, source-count-length
ordered path family, full hpaths premise, exact E.Z realization or statistical
tail is constructed. The new geometric hypotheses remain explicit.

## Installation and provenance

Installed six source/client modules, three independently registered audits
and six umbrella imports; accepted source statements were not changed. Member
proof reports and all coordinator replay logs are retained in
`O123_SMX4XKUNK/`, with accepted file hashes in
`O123_SMX4XKUNK_ACCEPTED.sha256`.

Coordinator fetched GitHub main before installation:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`; the
`o3-formalisation-repairs` fetch was at the frozen 7b3e103 parent. The
unrelated suspended root, pre-existing batched-verifier modification and
O4--O6 were untouched.

## Verification status

All three targeted coordinator reproductions passed fresh warning-fatal
source/client/audit builds and protected hash/status comparisons: m1's two
module declarations, m2's 11+3 declarations and m3's 4+1 declarations. All
axiom reports use only propext/Classical.choice/Quot.sound and forbidden scans
passed. Each client was checked against the literal actual objects listed
above.

The combined canonical gates then passed:

- `BUILD_O123_SMX4XKUNK_HLFET.log`: the two-worker HLFET build covered 1,884
  local modules and exited 0;
- `verification/run-SMX4XKUNK-summary.log`: the compact summary records
  1,194 passing audits and all 1,884 local Lean source files scanned. The
  three complete new audit logs are preserved. The registry independently
  elaborated 170 audits, batched the safe remainder, replayed every reference
  mismatch, and byte-compared 864 reference-covered recovered logs. Only
  propext/Classical.choice/Quot.sound occurred.

This is a completed local fragment-integration gate, not O1/O2/O3 completion,
qip, MainMomentStatement or thm:main.
