# d1 / O1: canonical rectangle arcs from actual agreement paths

## Result and scope

`SquareIce/Components/ActualCircuitRectangleExtraction.lean` supplies the
missing list/index layer between an actual signed-agreement path or circuit and
the accepted infix crossing constructor.  Suppose a start contact at index `s`
precedes an end contact at index `e`, both relative to the same `x`, `n`, and
`d`.  The proof chooses

* the first index `j` at or after `s` with progress `crossingStart n d + n`,
  using `Nat.find`; and
* the last index `i ≤ j` with progress exactly `crossingStart n d`, using
  `Nat.findGreatest`.

It returns `i`, `j`, their vertices, the literal slice
`(γ.take (j + 1)).drop i`, index bounds, both contact-minimality facts, and a
literal `CrossesFrom (SignedAgreementPath h) x n d sign z`.  The slice's head
and last vertex, infix relation, signs, and rectangle support are all proved.
No rectangle arc or desired support is input.

The proof works at every natural scale, including `n = 0`.  At that scale the
minimum/maximum choices collapse to the supplied contact; the strictness used
inside the two excursion arguments is needed only off the diagonal `i = k = j`.
The four `Fin 4` direction cases, including the two with negated progress, come
from `crossingProgress_step`.

For the opposite traversal, an original end contact at `e ≤ s` is sent to
`rs = len γ - 1 - s` and `re = len γ - 1 - e` in `γ.reverse`.  Exact reverse
index arithmetic gives `rs ≤ re`, and forward extraction on the accepted
reversed signed-agreement path produces a crossing in the required start-to-end
orientation.  This reverse theorem returns the crossing witness; the detailed
index/minimality metadata is exposed in the forward theorem.

### Retained geometric premise

The transverse order coordinate of every **input** vertex is assumed to lie in
`[-24 n, 24 n]` (with the named dependent `getElem` bound).  This is not
progress support in disguise: the proof derives the progress bounds on the
selected slice.  If progress dips below the start between `i` and `j`, discrete
intermediate value produces a later start contact, contradicting maximality of
`i`.  If it rises above the end, discrete intermediate value between `i` and
that vertex produces an earlier end contact after `s`, contradicting minimality
of `j`.  `mem_crossingRectangle_iff` then combines the derived progress window
with the retained transverse premise.  Input transverse excursions outside the
order band cannot be discarded without a further rectangle-separation premise.

There is no premise that the input is monotone, nodup, a rectangle arc, or
already contained in the rectangle.  A path is enough; circuit specializations
use only its accepted actual signed path field.  No source-count family, full
`hpaths`, Jordan nesting family, `qip`, `MainMomentStatement`, or `thm:main`
claim is made.

## Literal nondegenerate client

`ActualCircuitRectangleExtractionClient.lean` defines a closed radius-four
positive diamond of 17 entries for `flatOddHeight`, proves it is an actual
`SignedAgreementCircuit`, and checks every transverse coordinate.  Starting
from the start contact at index `3` and the end contact at index `14`, the
canonical constructor proves that `j = 14`; the other possible start contact is
`i = 3`, but maximality rejects it because index `13` is another start contact.
The selected arc is exactly `[(1, -3), (2, -2)]`, is a contiguous infix of the
diamond, and gives the literal `CrossesFrom`.  Thus eleven intermediate
excursion entries are genuinely discarded.  A second client calls the
end-before-start theorem at indices `e = 2` and `s = 3`.

This is a finite geometric client, not a probability bound or a nested
alternating-circuit construction.

## Verification

`tests/square_ice/ActualCircuitRectangleExtractionAudit.lean` uses module-index
inventories and elaborates a full-`@` `#check` plus an individual
`collectAxioms`/`#print axioms` check for every public and generated declaration.
The final dynamic counts are **51 source declarations** (7 named public and 44
generated helpers) and **9 client declarations** (5 named public and 4
generated helpers).  There are no private or compiler-index-only declarations;
unexpected inventories are fatal.  All 60 declarations depend only on
`propext`, `Classical.choice`, and/or `Quot.sound` as permitted.

`reproduce.sh` performs fresh direct `-DwarningAsError=true` source, client,
and audit builds in a new private cache containing regular-file copies of the
accepted project OLEans.  It checks exact accepted revision and manuscript
hashes, fingerprints accepted source/cache inputs and Git status before and
after, checks the private dependency-copy hashes before adding new OLEans, and
runs nested-comment-stripped forbidden scans.  It does not install into the
canonical tree, mutate Git, run a full-tree build, or run the registry.

## Provenance

All reused source is in the same repository, not third-party code copied here:

* repository: `https://github.com/tuan-minh-nguyen/RWs-in-square-ice.git`;
* accepted worktree revision, locally read:
  `eab1ec58986e19087f5f937598d69a1c69001ac3`;
* reused paths:
  `SquareIce/Components/ActualCircuitRectangleArcs.lean` (accepted infix
  constructor), `SquareIce/TorusLimit/DiagonalFirstContactSplice.lean`
  (accepted signed-path reversal), and
  `SquareIce/TorusLimit/WiredRadiusCalibration.lean` (`flatOddHeight`), with
  their transitive pinned imports;
* repository license: Apache License 2.0 (`LICENSE` in that revision);
* toolchain: Lean 4.33.1, Mathlib
  `0df444a360eaa60ab8c11dca51a86af692955474`;
* manuscript SHA-256:
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.

The task reports that main was fetched at
`40e4e3e0a4864861c85c0e4225175f1f7300ded0` immediately before launch and that
the accepted revision was fetched and pushed.  This member has no
`github_fetch`; those remote statuses are provenance supplied by the task, not
a new remote check by this member.  A coordinator fetch was requested on the
board before submission/integration.  This package makes no remote-freshness,
canonical-installation, full-registry, or global O1/O2/O3 completion claim.
