# O1: arbitrary alternating arc assembly and four charged crossings

## Outcome and scope

This is a checked bounded O1 result. It supplies an exact constructor for
`HasOrderedCrossings h x n d 1 (2 * k)` from indexed positive and negative
actual crossings with interlaced starts, a specialization that cuts every arc
from a contiguous infix of a real signed-agreement path, and the corresponding
`orderedCrossingCount`/`actualOrderedCrossingZ` bounds. It also gives a genuine
length-four client on the accepted charged full-plane environment.

It does **not** construct rectangle arcs from arbitrary physical components,
construct an ordered family indexed by `sourceSameScaleCount`, discharge full
`hpaths`, prove a circuit/radius/statistical tail, or complete O1, `qip`,
`MainMomentStatement`, or `thm:main`.

New files, all under this member's `deliverable/` directory:

- `SquareIce/Components/ActualCircuitRectangleAlternating.lean`;
- `SquareIce/Components/ActualCircuitRectangleAlternatingClient.lean`;
- `tests/square_ice/ActualCircuitRectangleAlternatingAudit.lean`.

No accepted, canonical/root, registry, Git, umbrella, O4--O6, or other-member
file was edited. No canonical installation or full-tree/registry gate is
claimed for the new files.

## Exact combinatorial construction

For `zPlus zMinus : Fin k → ℤ × ℤ`, the definition
`rectangleAlternatingStarts` assigns to `i : Fin (2*k)` the start `zPlus (i/2)`
when `i` is even and `zMinus (i/2)` when `i` is odd. The start sequence is
therefore

```text
zPlus 0, zMinus 0, zPlus 1, zMinus 1, ..., zPlus (k-1), zMinus (k-1).
```

The hypotheses of `strictMono_rectangleAlternatingStarts` are exactly

- `order(zPlus i) < order(zMinus i)` for every `i : Fin k`;
- `order(zMinus j) < order(zPlus (j+1))` whenever `j+1 < k`.

Here `order(z)` is `crossingOrder d (z - x)`. The proof cases on `k`, so the
empty `Fin 0` case is handled without manufacturing a crossing. In the
successor case it uses `Fin.strictMono_iff_lt_succ`. Adjacent even indices use
the first inequality and adjacent odd indices use the second. Natural modulo
and division identities account for both parity transitions; dependent `Fin`
proof fields are handled by simplification rather than an invalid dependent
rewrite.

`hasOrderedCrossings_alternating` additionally takes, for every `i : Fin k`,

```lean
CrossesFrom (SignedAgreementPath h) x n d 1 (zPlus i)
CrossesFrom (SignedAgreementPath h) x n d (-1) (zMinus i)
```

and obtains the literal `HasOrderedCrossings h x n d 1 (2*k)`. It uses the
actual `SignedAgreementPath` predicate, not a toy `allowed` predicate, and the
same rectangle, direction, entry side, and starts as the accepted definition.

### Literal path-infix specialization

`hasOrderedCrossings_alternating_of_signedAgreementPaths` starts from two
indexed families `γplus`, `γminus` of actual signed-agreement paths with signs
`1` and `-1`. For each arc it retains all of the following explicit inputs:

- `arcPlus i <:+: γplus i` or `arcMinus i <:+: γminus i`;
- exact head and last endpoints;
- starting progress `crossingStart n d` and ending progress
  `crossingStart n d + n`;
- membership of every arc vertex in `crossingRectangle x n d`;
- the same two interlacing start-order hypotheses above.

Each crossing is then built by the accepted
`crossesFrom_of_signedAgreementPath_infix`. There is no list-sublist shortcut,
no extraction from an unspecified component, and no assumption that such
entry/exit data already exists for a physical nested circuit family. A circuit
client can apply this theorem to each circuit's `.path`; no additional circuit
realization theorem is asserted here.

### Published and actual counts

`two_mul_le_orderedCrossingCount` applies the accepted equivalence
`le_orderedCrossingCount_iff` directly. Its backward implication already uses
`HasOrderedCrossings.length_le` to derive `k ≤ 24*n`, followed by
`Nat.le_findGreatest`; hence the assembler needs no separate threshold
premise. `two_mul_le_actualOrderedCrossingZ` is the corresponding statement at
`normalizedHeight ω` and `crossingN t` for every real `t`.

## Nonempty length-four charged client

The accepted positive and negative diagonals are

```text
chargedPlusPath  = [(1,3),(2,2)]
chargedMinusPath = [(1,1),(2,0)].
```

The client adds the two explicit period-four translates

```text
chargedPlusPathLower  = [(1,-1),(2,-2)]
chargedMinusPathLower = [(1,-3),(2,-4)].
```

Exact kernel-checked arithmetic proves their signed-agreement and
`CrossesFrom` statements at `x=0`, `n=1`, `d=0`. The starts, in east-side
`crossingOrder = -y`, have orders

```text
-3 < -1 < 1 < 3,
```

with signs `+1,-1,+1,-1`. Instantiating the generic assembler at `k=2` proves

```lean
HasOrderedCrossings periodicHeight 0 1 0 1 (2 * 2).
```

Using `normalizedHeight_chargedState`, `crossingN 8 = 1`, and the actual-count
theorem then yields the literal native client

```lean
4 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0.
```

These are four explicit actual arcs, not a claim that arbitrary nested
components provide longer families.

## Validation

Run noninteractively, either from this directory or from the repository root:

```bash
bash reproduce.sh FRESH-LABEL
# or
bash .ultramath/smx4z4gby/m1/reproduce.sh FRESH-LABEL
```

Completed fresh runs are `runs/member-1` and `runs/root-1`. Both passed all
checks:

1. accepted commit pinned to `1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`;
2. Lean 4.33.1 and accepted Mathlib
   `0df444a360eaa60ab8c11dca51a86af692955474`;
3. accepted source, green-log, integration, directive, and manuscript hashes
   checked before and after;
4. all 2,081 regular files of the accepted OLEan cache hashed before and after;
5. a symlink-free regular-file private overlay compared initially against the
   complete accepted-cache manifest;
6. source, client, and full dynamic audit freshly elaborated by direct Lean
   with `-DwarningAsError=true`, serialized through the empty shared
   `compile.lock`;
7. comments-and-strings-stripped forbidden scans passed;
8. accepted and canonical-root porcelain statuses were byte-identical before
   and after.

The audit checks 17 declarations indexed to the source module (six named API
declarations plus eleven generated declarations) and 13 indexed to the client
(eight named declarations plus five generated declarations). There are zero
private or typeless compiler-index-only entries. Every one of the 30
declarations receives an individual full-`@` signature, `#print axioms`, and
an independent `collectAxioms` check. Only `propext`, `Classical.choice`, and
`Quot.sound` occur; disallowed axioms fail the audit. The two runs' new OLEans,
full audit logs, stripped sources, accepted-cache manifests, and status files
are byte-identical (`reproducibility.log`). Source SHA-256 values are pinned
in `new-sources.sha256`; accepted inputs are pinned in
`accepted-inputs.sha256`.

The accepted base's prior 1,884-module build and 1,194-audit registry remain
input evidence only. They were not rerun here, and no whole-tree verification
of this addition is claimed.

## Base, provenance, and remaining synchronization

The implementation is original, self-contained finite-order/list proof code
using only accepted imports:

- `SquareIce/Components/ActualCircuitRectangleArcs.lean`;
- `SquareIce/TorusLimit/ChargedFrozenFibre.lean`;
- `Lean/Util/CollectAxioms` for the independent audit.

The local accepted repository is `.scratch/o123-current` at full commit
`1a0fcc1d3db077e65d7687e62c5983dd1bdcca73`, on
`o3-formalisation-repairs`; the repository and pinned Mathlib are Apache-2.0.
No external code, theorem, or other external provenance was added. The
manuscript remains SHA-256
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

The coordinator's launch-time GitHub fetch recorded main
`40e4e3e0a4864861c85c0e4225175f1f7300ded0` as `up_to_date`. This member has no
`github_fetch` tool and made no newer remote-freshness claim from local HEAD.
A coordinator re-fetch was requested on the board for pre-submission and
pre-integration review; integration still requires that fresh fetch and the
coordinator's own gates.
