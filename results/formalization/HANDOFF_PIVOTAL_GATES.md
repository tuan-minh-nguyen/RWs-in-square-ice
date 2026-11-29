# ChatGPT handout: the next pivotal gates

## Mission and current verified baseline

Solve a **bottleneck-governing probability or semantic-input problem**, rather
than producing another conditional wrapper. Do not declare the paper complete
because an existing gate, finite enumeration, or new helper compiles.

Repository: <https://github.com/tuan-minh-nguyen/RWs-in-square-ice>. Work on
current `main` and fetch the published tip before editing. The ordered-probability
checkpoint preceding this handout is
`d58cc0f118caade1a8014e772f470d02d61c487b`.

- Public registry: **1,660 modules / 1,046 audits**; **27,267 permitted
  nonempty axiom groups and 385 axiom-free declarations**.
- Machine record:
  [final-1660-gate.json](verification/final-1660-gate.json).
- New bridge ledger: [ORDERED_PROBABILITY_INTEGRATION.md](ORDERED_PROBABILITY_INTEGRATION.md).
- Manuscript: [main.tex](../../paper/main.tex), with [main.pdf](../../paper/main.pdf).
- Source delta: [PAPER_SOURCE_MAIN5.md](PAPER_SOURCE_MAIN5.md). Sections 3 and 5
  materially changed and must be read, not inferred from older notes.
- Angular obstruction: [ACTUAL_CUT_ARM_OBSTRUCTION.md](ACTUAL_CUT_ARM_OBSTRUCTION.md).

`qip`, `thm:main`, `MainMomentStatement`, the complete common-D crossing/arm
law, changing-cell statistics, physical small-mass response, normalized
bracket/FCLT/covariance assembly all remain open.

## Read these existing results before doing new work

The latest canonical modules are **verified tools, not grounds for completion**:

1. `SquareIce/TorusLimit/HighestOrderedExploration.lean`:
   `HighestStartPrefixFrom`, `highestStartObservation`,
   `HasPathCrossingAtStartIndex`, exact actual signed paths, unique maximal
   observations, and clopen reveal cells. The still-missing part is DKKLM's
   full geometric highest-path/below-path exploration, not another start-list.
2. `TorusLimit/OrderedPairDecrement.lean`:
   `zeroWinding_measureReal_next_le_of_fiberwise_block`. Given `N⊆O`, a
   protective `B⊆O∩E` disjoint from `N`, and an every-fibre local mass estimate,
   this produces the multiplied-through decrement together with exact odd/even
   accountancy. It does not supply that protective set or estimate.
3. `TorusLimit/ZeroWindingAdaptiveExteriorDLR.lean`:
   `AdaptiveZeroWindingObservationRule`, exact adaptive-to-fixed exterior
   fibres, normalized conditional kernels and exterior-stable boundary support.
   Instantiate the geometric condition on the real path; do not merely state a
   new structure carrying the conclusion.
4. `TorusLimit/ZeroWindingTwoGauge.lean`:
   exact arrow marginal, two-height-representatives, `8Z` period gains and
   ordered-event equal-weight comparisons. This is not the full weighted
   auxiliary-edge Definition 18.1 or torus FKG. A checked slope example also
   proves `4Z` is not interchangeable with `8Z`.
5. `Components/ZeroWindingFibreFiniteEnergy.lean`:
   complete complementary-spin fibres, legal sign pairing and
   `N+FP=2P+FM`. A one-spin lower bound requires a volume-uniform frozen-minus
   to frozen-plus comparison, which remains unproved.
6. `TorusLimit/PartialCircuitBlocking.lean`: deterministic signed trace and
   opposite-spin/Jordan obstruction and zero mass for incompatible joint
   events. It proves no *positive* partial-circuit lower bound.
7. `Probability/ActualCutArmDyadic.lean`: its arm-family restriction is a real
   premise, not an unconditional planar theorem.
8. `Probability/ActualCutArmAngularObstruction.lean`: a deterministic actual
   `arrowOfHeight` counterexample has
   `2 ≤ actualCutArmK environment seed 16 4` while
   `actualCutArmK environment seed 16 8 ≤ 1`. This refutes the proposed
   fixed-`Complex.arg` nested-dyadic comparison, not DKKLM.

The mathematical source used for the next probability argument is DKKLM
arXiv:2603.06268v1, especially Lemmas 18.4–18.6, 19.1 and 19.4–19.7.
Remark 18.3 and Lemma 18.5 show why E8 is essential; do not substitute generic
zero-winding FKG. Lemma 19.1's small-width finite-energy and large-width
partial-circuit routes are genuinely different.

## Gate 1 — Make the arm counter faithful to the published cyclic order

**Problem:** the repository currently requires strict increase of a fixed
branch of `Complex.arg`. The explicit counterexample shows this fails at the
negative-real-axis boundary when restricting to dyadic annuli. This is not a
minor indexing issue and cannot be solved by assuming planar restriction.

**Required solution, in one of two forms:**

1. Introduce and prove a genuine circular-order formulation and a faithful
   equivalence to the intended DKKLM event, then carry that formulation through
   `alternatingArmNumber`, `actualCutArmK`, the radius trapping and normalized
   same-scale interfaces; or
2. Implement a justified angular cut/gauge (for example, an order after a
   rotating branch cut rather than a permanently fixed branch) and prove that
   this is the same event intended by the paper. Show its exact signs, inversion
   and translation/gauge behaviour, not just that some finite example passes.

A rotating-order candidate has to be checked rigorously, not used as a new name
for the old strict linear ordering. If a global change of `actualCutArmK` is
proposed, preserve the valid zero-counter/radius statements or prove the exact
translation to the new counter. Do not silently replace `K` while leaving old
K-equalities asserted under the old definition.

**Gate 1 completion test:** the relevant dyadic/nested reduction is proved
against the exact repaired counter, with the failure of the former fixed-angle
approach understood and no vacuous `if`/`max`/cut condition. A conditional
arm-restriction theorem alone does not close this gate.

## Gate 2 — Establish the full conditional E8/FKG comparison

The existing two-gauge law is only the narrow subset used by ordered events.
The full weighted auxiliary-edge ensemble of Definition 18.1 is not yet
constructed or identified with their law on both-zero-winding tori.

**Required native work:**

1. Define the actual auxiliary samples and finite-volume weights with their
   proper carriers, not a new record holding the desired probabilities.
2. Prove the normalized relation to the actual both-zero-winding arrow law,
   both gauges, zero-period gains, and all necessary E8 conditions. Compute the
   explicit normalization; no inverse-cardinality-as-asymptotics shortcut.
3. Establish the torus conditional Markov and FKG statements on the correct
   even/polar event classes. Preserve positive denominators and forward/negated
   signs. Include the reduction to two independent Ising components used by
   Lemma 18.5, or prove the missing probabilistic route independently.
4. Prove that conditional partial circuits/circuit estimates survive in the
   required event class with a **volume-uniform** positive lower bound.

Do not infer these from plain height monotonicity or from the elementary
four-torus certificate. If arbitrary auxiliary open-edge configurations are
required rather than height-induced agreement edges, retain that distinction.

**Completion test:** a precise conditional statement suitable for Lemma 19.4
is proved on the actual E8 carrier, including positive lower normalization and
the worst-case boundary/event restrictions. Additional facts about all-odd
component finiteness, GoodSeeds, or CBC are not equivalent substitutes.

## Gate 3 — Produce the adaptive highest-path local blocker

This is the critical finite-volume step from DKKLM's Lemma 19.1/19.4 to our
ordered-pair consumer.

**Required construction:** for each allowable rectangle and remote event `E`
(at least the source `n/5` buffer), identify the revealed highest plus crossing,
its nested below path, the explored exterior domain, and the protective event
which blocks a further negative crossing. Then prove the stable geometric
premises needed by `AdaptiveZeroWindingObservationRule` and
`ZeroWindingExteriorStable`.

**Required probabilistic step:** apply the appropriate exterior/polar-domain
Markov and Lemma 19.4 comparison to derive a **volume-independent positive
lower bound** on that partial circuit. Apply it to create an actual `B` in the
odd-minus-even residual and bound every fixed exterior-height fibre needed by
`zeroWinding_measureReal_next_le_of_fiberwise_block`.

The DKKLM small- and large-width routes must not be conflated:

- **Small width:** derive a uniform plus-spin conditional lower bound adapted to
  the retained remote fibres. The finite-energy reduction gives its normalized
  `1/(q+1)` form, but one still has to prove that frozen comparison on the full
  auxiliary ensemble.
- **Large width:** iterate the partial-circuit reduction with the literal
  `floor(100*rho)` estimate and FKG, retaining the aspect-ratio/cylinder size
  restriction `L≥2(48+1/5)n`.

If a highest-start-index path is not the same as DKKLM's highest geometric path,
prove the translation or select the correct geometric object directly. Exact
clopen history cells alone do not imply the requested unrevealed conditional
law.

**Completion test:** a real protective `B`, with inclusions and disjointness,
satisfies the local estimate `δ*κ(O∩E) ≤ κ(B)` for each intended fibre on all
admissible volumes, with `0<δ<1` independent of width, centre, direction,
volume and remote event. Then instantiate the existing ordered-pair decrement
without hiding its remaining premise.

## Gate 4 — Assemble the literal tail and geometry interfaces on common `D`

Only after Gates 1–3 are in place should the final common-law input be packaged.
With the sourced `H` and maximal-colouring uniqueness `U`, working on
`D = (commonLimitCertificate H U).balancedPlaneLimit.model`:

1. Prove the uniform finite-volume geometric tail/decrement on the actual
   both-zero-winding sequence, including normalized finite-domain restrictions,
   remote events and both gauges.
2. Transfer it using
   `tendsto_zeroWinding_orderedCrossingEvent`,
   `zeroWindingProbability_orderedCrossingEvent` and the established clopen
   event transport. The zero-winding positive-even sequence has side
   `2*(k+1)` and the exact ordering convention; use it literally.
3. Construct a true `CrossingArmTails` record with `K=actualCutArmK` (after
   Gate 1), exact four-direction ordered `Z`, `β>0`, `0<q<1`,
   `4≤r≤R/2` and `β*m²` indexing, plus `32≤t`. No bounded-width-only `q_N`
   qualifies as a uniform final rate.
4. Establish the actual radius/circuit and same-scale ordered interfaces and
   transport any independent radius-moment/count statement. Quality comes from
   an actual K-tail and compatible counting theorem, not an added field in a
   target record.

The resulting common-D geometric package then feeds `actualOddFiniteField`,
`ActualRadiusCircuitInterface`, `ActualSameScaleCrossingInterface` and the
existing component-tail/moment machinery. It is not a proof of the physical
response, changing-cell recurrence, corrector limits or QIP. Those remain
separate gates: full changing-cell `celiso/celshort/celwide/celall`, spectral
transference, small-mass response, brackets/tightness/covariance and the final
moment statement.

## Rejected shortcuts (do not repeat)

- Inverse-cardinality or N=4-only positivity treated as a uniform lower floor;
- first pair implies multi-pair decay (disproved by a checked plateau example);
- first-pair/dual trace blocking treated as a positive circuit-production law;
- generic zero-winding FKG in place of Definition 18.1's extra E8 argument;
- calling an arbitrary conditional event independent of a frozen exterior;
- a full-tail conclusion renamed as a smaller `hbound`, a structure or an
  interface with the same conclusion as premise;
- a bounded-width rate `q_N` presented as width-and-volume uniform;
- retaining the failed fixed-rotation/non-cyclic dyadic restriction as a global
  hypothesis;
- assuming DKKLM's cyclic order from strict fixed-branch `Complex.arg` order;
- finite-orbit, Dirac/product-marginal/independent-geometry/Gaussian or Wick
  replacements, arbitrary zero-winding completions and stationary absolute
  height.

It is appropriate to stop a route that supplies another definitive obstruction
and show it by a kernel-checked counterexample. It is not appropriate to hide
that obstruction by weakening the target.

## Lean verification and delivery

Keep Lean 4.33.1/compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Work only in a private
overlay while another root gate is active. Compile source and audit with
`-DwarningAsError=true` from source. Every new public, private, or local
declaration gets a full-`@` `#check` with full names, universes and explicit
binders and individual `#print axioms`. Only `propext`, `Classical.choice` and
`Quot.sound` (plus legitimate axiom-free reports).

Use no sorry/admit/custom axioms/native_decide/unsafe/opaque/proof_wanted/
declaration constant/unqualified choice/debug.skipKernelTC/open Classical.
Use local `classical` only as necessary. Perform comment/string-stripped scans,
private source/imported-artifact before-after hashes, and root integration
once. Register every audit and then run, on the complete merged checkout:

```bash
mkdir -p .scratch/tmp
export TMPDIR="$PWD/.scratch/tmp"
python3 scripts/build_square_ice.py --incremental
python3 scripts/verify_square_ice_additions.py --jobs 1
```

A private green audit is not a root checkpoint. Preserve exactly what remains
unproved in `PROOF.md`, `SCOPE.md`, and your handoff. Reused public Lean code
must have repository, full commit, exact path, licence, toolchain and source
hash; re-elaborate it locally rather than importing foreign compiled evidence.

**Commit and push the verified work to current `main`, then fetch and read back
its exact tip.** Every new paper revision must also update `paper/main.tex`
and rebuild `paper/main.pdf` from that exact file, committing both to GitHub,
as recorded in `paper/README.md`.

The strict completion condition is the actual gate definition, not merely the
existence of a new declaration named after it. Main `thm:main` stays open
until its entire model/probabilistic/analytic chain is discharged.
