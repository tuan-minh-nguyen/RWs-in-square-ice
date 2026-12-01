# O1: actual circuit arcs and two ordered rectangle crossings

## Outcome and boundary

This is a checked bounded geometric result behind the `hpaths` premise of
`ActualSameScaleCrossingBridge`. It is **not** a full same-scale interface,
an ordered family indexed by `sourceSameScaleCount`, a probability tail, or a
proof of O1, `qip`, `MainMomentStatement`, or `thm:main`.

New additive files:

- `deliverable/SquareIce/Components/ActualCircuitRectangleArcs.lean`;
- `deliverable/SquareIce/Components/ActualCircuitRectangleArcsClient.lean`;
- `deliverable/tests/square_ice/ActualCircuitRectangleArcsAudit.lean`.

No accepted, canonical/root, registry, Git, umbrella, or other-member file was
edited. No canonical installation or full-tree gate is claimed.

## Mathematical construction

### Contiguous entry/exit arcs

`SignedAgreementPath h κ γ` consists of selected even faces of spin `κ` and an
`AgreementDiagonal` chain. An arbitrary `List.Sublist` is insufficient here:
skipping a vertex can destroy diagonal adjacency, and `List.IsChain.sublist`
would incorrectly need transitivity of `AgreementDiagonal`.

The new theorem `signedAgreementPath_of_isInfix` instead assumes
`arc <:+: γ`, a contiguous list infix. Vertex properties transfer by
`List.IsInfix.subset`, while `List.IsChain.infix` preserves every consecutive
edge. The arc retains sign `κ` exactly; no alternate path predicate is used.

`crossesFrom_of_signedAgreementPath_infix` and its circuit corollary construct
the literal `CrossesFrom (SignedAgreementPath h)` from this infix together with
explicit entry/exit data:

- `arc.head? = some z` and `arc.getLast? = some w`;
- starting and ending progress equal `crossingStart n d` and
  `crossingStart n d + n`;
- every arc vertex belongs to the actual `crossingRectangle x n d`.

Thus the endpoints and support are geometric hypotheses, not the desired
`HasOrderedCrossings` conclusion. These are the exact obligations that a later
Jordan/rectangle intersection theorem must discharge.

### Opposite signs and start order

`hasOrderedCrossings_two` takes a positive actual crossing at `zPlus`, a
negative actual crossing at `zMinus`, and

```lean
crossingOrder d (zPlus - x) < crossingOrder d (zMinus - x)
```

It uses starts `![zPlus,zMinus]` on `Fin 2`, proves strict monotonicity from
this inequality, and computes signs `1,-1`. The circuit specialization uses
one `SignedAgreementCircuit h 1` and one `SignedAgreementCircuit h (-1)` and
cuts one infix arc from each. A single fixed-`κ` circuit cannot by itself
supply this alternating pair: every vertex of every infix retains spin `κ`.

`disjoint_signedAgreementPath_infix_one_neg_one` proves the two arc lists are
vertex-disjoint: a shared vertex would have both spins `1` and `-1`.
The Jordan corollaries use the accepted `JordanNestedAlternatingCircuits`
structure unchanged. Its `outer_signed` and `inner_signed` fields provide the
required opposite signs, and its arcs are disjoint. The construction neither
creates nor strengthens the nesting input.

`two_le_orderedCrossingCount` applies
`le_orderedCrossingCount_iff` at `j = 1`. The theorem
`two_le_actualOrderedCrossingZ` then unfolds the actual counter definition
and preserves the real scale `t` through `crossingN t`. A further corollary
starts directly with positive/negative circuits of `normalizedHeight ω`.

## Nonempty actual-environment client

The accepted `ChargedFrozenFibre` supplies explicit paths

```text
chargedPlusPath  = [(1,3),(2,2)]
chargedMinusPath = [(1,1),(2,0)]
```

with actual signs `1` and `-1`. At `x=0`, `n=1`, `d=0`, their start orders
are `-3 < -1`. The new client reassembles these through the new theorem and
proves on the actual full-plane environment `periodicLift chargedState.1`:

```lean
2 ≤ actualOrderedCrossingZ (periodicLift chargedState.1) 0 8 0
```

Here `crossingN 8 = 1` and `normalizedHeight_chargedState` identifies the
height with the accepted periodic height. A second client theorem recovers
the explicit paths' disjointness through the new infix lemma.

## Exact remaining inputs

The new results do not construct circuits or show that a nested physical
component meets a rectangle. To assemble the full `hpaths` premise, later work
must still provide, for every required component/circuit:

1. contiguous entry/exit infixes inside the literal rectangle;
2. exact progress equations at their endpoints;
3. the start-side order compatible with component nesting;
4. a family of length `sourceSameScaleCount`, not merely length two.

The separate exact identification `E.Z = actualOrderedCrossingZ` and all
statistical inputs remain outside this submission. The Jordan nesting theorem
is conditional on the supplied accepted structure and does not realize that
structure from environments. No radius or tail hypothesis is used as geometry.

## Verification and reproduction

Run from the member directory or project root:

```bash
bash reproduce.sh fresh-label
# or
bash .ultramath/smx4xkunk/m2/reproduce.sh fresh-label
```

Completed runs: `runs/final-member-1` and `runs/final-root-2`. Both passed with
status 0. Each run independently:

- pinned accepted HEAD `7b3e103cc1181231f215a4adb8facde306d8dee1`;
- recorded, without claiming a new fetch, coordinator launch remote main
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`;
- checked accepted source/direct-cache/green-gate/manuscript hashes before and
  after, plus all 2,075 accepted regular cache files by manifest;
- made a private symlink-free regular-copy overlay and compared its complete
  initial manifest to the accepted cache;
- preserved accepted and canonical-root porcelain statuses byte-for-byte;
- freshly built source, literal client and dynamic audit with direct Lean and
  `-DwarningAsError=true`;
- scanned comments-and-strings-stripped source for forbidden proof escapes,
  unsafe declarations, resource overrides and linter suppression.

The dynamic audit inventories 11 source public and 3 client public
declarations, with zero generated, private or compiler-index-only entries. It
emits an individual full-`@` signature, `#print axioms`, and independent
`collectAxioms` report for every one of the 14 declarations. All have exactly
the permitted dependencies among `propext`, `Classical.choice`, `Quot.sound`;
there are no extra axioms or axiom-free declarations. Build/audit logs, new
OLEans and stripped sources are byte-identical across the two runs. Paths
inside the two forbidden-scan log files naturally name their different run
folders; the stripped files and scan results agree.

Final source SHA-256:

```text
1463b9a3dfc18fcedeff4c3d47ed117500898944b907f78d534caddd50e437de  ActualCircuitRectangleArcs.lean
27edf9a3e38f0cc5b1eaa541ded4f08ee95f890a6a10648add7d563cd37a2828  ActualCircuitRectangleArcsClient.lean
12c36cbe8889f052b22b98a2f8e40703e3f2df74fb07f8d0ad02c7eeab889940  ActualCircuitRectangleArcsAudit.lean
```

See `FINAL_DELIVERABLE.sha256`, `accepted-inputs.sha256`,
`new-sources.sha256`, and the two run summaries for the complete hashes and
status records.

## Base, imports, external material

Imports are the accepted `ActualSameScaleCrossingBridge`, `SourceJordanArm`,
and `ChargedFrozenFibre` modules, plus `Lean.Util.CollectAxioms` for the audit.
The toolchain is Lean 4.33.1 with accepted Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`; manuscript SHA-256 is
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
This member has no `github_fetch`; local HEAD was never used as remote
freshness evidence. The coordinator must fetch fixed main again before any
integration review.

All proofs are self-contained list/finite-order arguments using the accepted
actual definitions. No external code or new external mathematical source was
used. Repository and pinned Mathlib are Apache-2.0. O4--O6 were not touched.
