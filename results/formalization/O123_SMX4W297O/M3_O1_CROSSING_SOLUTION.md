# O1 deterministic same-scale crossing bridge

## Outcome and trust boundary

This is a checked **bounded O1 result**, not an unconditional construction of
`ActualSameScaleCrossingInterface` and not a completion of O1. It proves a new
physical-component count dictionary for actual band data and isolates the
literal ordered-path premise needed for the existing crossing-tail consumer.
The ordered rectangle counter is `actualOrderedCrossingZ`; no zero `Z`, unrelated
radius/arm counter, or statistical argument is substituted for the geometry.

The new additive files are:

- `deliverable/SquareIce/Components/ActualSameScaleCrossingBridge.lean`;
- `deliverable/SquareIce/Components/ActualSameScaleCrossingBridgeClient.lean`;
- `deliverable/tests/square_ice/ActualSameScaleCrossingBridgeAudit.lean`.

No canonical file, umbrella, registry, accepted dependency, root file, or other
member's file was edited. Installation and full project gates remain for the
coordinator.

## Proved mathematics

### 1. Activity has exactly the source interval

`isActiveAt_iff_rootedActive` identifies `AEActualBandData.IsActiveAt` with
`RootedActive` on the same normalized height, seed, face and interval
`(B.scale, 2*B.scale]`. This is only the already-existing `rootedActive_iff`
expanded on the actual definitions; in particular, activity supplies its own
finite-component witness.

### 2. Duplicate marks count as one physical component

For seed-complete `B : AEActualBandData D ι`,
`sourceSameScaleCount_eq_card_component_image` proves

```lean
sourceSameScaleCount (normalizedHeight ω) x B.scale =
  ((B.components x ω).image (fun i =>
    complementComponent (normalizedHeight ω) (B.seed i))).card
```

The proof constructs an explicit equivalence from the source's active quotient
classes to the subtype of this finite component image.

- **Injectivity:** equality of the image components is precisely the setoid
  relation, so `Quotient.sound` identifies the two classes.
- **Surjectivity:** an active marked seed is converted to `RootedActive`, then
  `exists_rooted_candidate_class_of_active` supplies its source candidate
  class. Seed completeness is used in the reverse direction to mark the odd
  representative of every active source class.

Thus the proof handles the actual duplicate-free convention rather than
identifying the number of marked seeds with the number of components. It needs
no all-environment finiteness field and no probability hypothesis.

The named native client
`actualSaturatedBandData_sourceSameScaleCount_eq_card_component_image`
specializes this equality to `actualOddFiniteField` and
`actualSaturatedBandData`, with seed completeness obtained from the existing
odd-seed saturation theorem. This is a literal `Environment` client, not a
replacement field or toy component model.

### 3. Literal ordered rectangle counting

`sourceSameScaleCount_le_two_add_actualOrderedCrossingZ_of_hasOrderedCrossings`
applies the existing arbitrary-initial-sign deletion theorem: an ordered actual
signed-agreement path family of length `N_t(x)` and initial sign `±1` gives
`N_t(x) ≤ 2 + Z_d`. The two deleted paths account for a negative first path and
a possible unpaired last path.

`sourceSameScaleCount_le_two_add_sum_actualOrderedCrossingZ` bounds one literal
rectangle counter by the sum of the four counters. This step uses direct natural
number monotonicity; no probability or scale arithmetic is needed.

### 4. Conditional interface assembly

`actualSameScaleCrossingInterface_of_ordered_paths` takes exactly:

1. pointwise identification `E.Z ω x t d = actualOrderedCrossingZ ω x t d`;
2. for every actual `ω`, face `x` and real `t ≥ 32`, a direction `d`, an initial
   sign `±1`, and `HasOrderedCrossings` of length
   `sourceSameScaleCount (normalizedHeight ω) x t`.

It then returns the literal `ActualSameScaleCrossingInterface D E`. The premise
is geometric, not the numerical conclusion, but it is deliberately strong and
remains undischarged. Consequently this theorem is a reduction/assembly, not a
claim that a general interface realization has been found.

## Precise remaining obstruction

`CrossingArmTails` declares `Z` abstractly; its fields do not identify `Z` with
`actualOrderedCrossingZ`. That identification and the rectangle probability
bound remain explicit inputs for any eventual realization.

The ordered-path premise still requires the real geometric construction:
obtain strictly nested external circuits for all active **physical** components,
choose a direction from the innermost circuit's diameter, extract crossings of
the corresponding literal short rectangle, prove their start-side order and
signed alternation, and delete at most two end paths. The ordinary manuscript
argument extracts two arcs per circuit before selecting the ordered subfamily.

`ExternalBoundaryNesting` already has a same-scale sign-alternation theorem, but
it requires the explicit `DKKLMFullPlaneInterface` and enumerates a marked
finite family. It does not construct the rectangle paths. Its marked-family
convention must not silently replace the source quotient; the new component
image dictionary addresses only this count-identification issue. No E4 nesting
realization, external-circuit construction, two-arc cutting theorem, or ordered
path family is proved here.

No statistical tail is claimed as a deterministic proof. There is also no new
`CrossingArmTails` realization or nonempty unconditional model of the full
interface in this submission. Those are the exact next obligations, not hidden
assumptions discharged elsewhere in the module.

## Verification

Two final fresh invocations passed:

```bash
bash reproduce.sh member-pass-2
# from repository root:
bash .ultramath/smx4w297o/m3/reproduce.sh root-pass-2
```

Their run directories are `runs/reproduce-member-pass-2` and
`runs/reproduce-root-pass-2`. Each run:

- pinned accepted HEAD `38596d60cf234508a4e43326224d78d5bfe2d4c0` before and
  after, with launch remote-main record
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`;
- checked all 21 accepted source/cache/manuscript/green-gate hashes together
  with complete accepted and suspended-root statuses before and after;
- copied the accepted dependency cache into a private regular-file overlay
  (1,875 regular OLEans), without building or modifying the accepted tree;
- built source, literal client and dynamic audit afresh with direct
  `lean --root=. -DwarningAsError=true` and regular private output OLEans;
- checked all five generic literal client signatures byte-for-byte and the
  actual saturated-band client;
- scanned comments-and-strings-stripped Lean text for `sorry`, `admit`, `axiom`,
  `native_decide`, `unsafe`, `opaque`, `constant`, `proof_wanted`, heartbeat or
  recursion increases, linter suppression and warning suppression.

The source and client logs are empty. The dynamic audit inventories **5 source
public declarations, 0 generated, 0 private, 0 compiler-index-only**, plus **1
client public declaration**. It emits full-`@` signatures and individual
`#print axioms` for all six and independently runs `collectAxioms` on each. Only
`propext`, `Classical.choice` and `Quot.sound` occur. The final source/client/
audit logs and all three private OLEans are byte-identical across the two runs.

Final source hashes:

```text
b685f9537ee4fa11d5c8f287b432302a0c0c7f5740ba905a3889e78240754785  ActualSameScaleCrossingBridge.lean
9cf609a076e48c194b4843ce96f9a8f97dcec8da687297d871de08c04b58f2e3  ActualSameScaleCrossingBridgeClient.lean
c2148ab53a97daa233f0e25146ae211160c90abc29a335e9d02c265a44279574  ActualSameScaleCrossingBridgeAudit.lean
```

## Base, imports and external material

The accepted source is commit `38596d…`; no `github_fetch` capability is
available to this member, so remote freshness was **not** rechecked locally.
A coordinator fetch was requested on the board. Local HEAD was never used as
remote evidence. Pre-existing accepted status changes and the suspended root
were preserved by exact before/after comparisons.

Imports are the accepted
`ActualFullPlaneComponentStatistics`, `ExternalBoundaryNesting`, and
`OrderedRectangleCrossings` modules; the client imports the new source and the
audit additionally imports `Lean.Util.CollectAxioms`. The toolchain is Lean
4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Manuscript
`paper/main.tex` SHA-256 is
`84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
The proofs use ordinary path/finite-set quotient arguments and the accepted
crossing deletion theorem. No new external code or external mathematical
source was introduced; the repository is Apache-2.0 and pinned Mathlib is also
Apache-2.0.

No full-tree, registry, HLFET, O1/O2/O3 completion, `qip`,
`MainMomentStatement`, or `thm:main` verification is claimed. O4--O6 were not
touched.
