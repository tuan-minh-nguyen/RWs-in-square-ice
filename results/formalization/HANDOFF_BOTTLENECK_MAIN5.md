# ChatGPT handoff: the actual square-ice formalisation bottleneck

## Start here

Work on the **same repository and current `main` branch**:
<https://github.com/tuan-minh-nguyen/RWs-in-square-ice>.
Fetch and inspect the published tip rather than assuming any earlier commit is
current. The paper synchronization commit preceding this handout was
`f46fb88aad3b6accc6adbf5d9bc60bd3b2ade0a2`.

The current manuscript is [`paper/main.tex`](../../paper/main.tex), with its
compiled [`paper/main.pdf`](../../paper/main.pdf). This is the supplied
`main-5.tex`; **Sections 3 and 5 changed materially**, not just cosmetically.
Read the comparison [PAPER_SOURCE_MAIN5.md](PAPER_SOURCE_MAIN5.md), the exact
native gap ledger [REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md), and
the mathematical route [PROOF_BLUEPRINT.md](PROOF_BLUEPRINT.md).

**Toolchain is fixed:** Lean 4.33.1, compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Do not upgrade, clean or migrate
the dependencies.

`qip`, literal `thm:main`, `MainMomentStatement`,
`SmallMassMassiveResponseLogBounds`, complete changing-cell statistics, and
the full corrected-process/J1/covariance chain remain **open**. No module
count, closed swarm board, accepted conditional theorem, or final interface
name changes that fact.

## Baseline versus private work

The **published combined checkpoint** is now **1,660 modules / 1,046 audits**,
with 27,267 permitted nonempty axiom groups and 385 axiom-free reports. It
contains Gate A's backward comparison, ordered crossing geometry and eight
newly integrated bridges covering 259 declarations. See
[GATE_A_BACKWARD_COMPARISON.md](GATE_A_BACKWARD_COMPARISON.md),
[HANDOFF_ORDERED_CROSSINGS.md](HANDOFF_ORDERED_CROSSINGS.md) and
[ORDERED_PROBABILITY_INTEGRATION.md](ORDERED_PROBABILITY_INTEGRATION.md).
The uniform decrement, full weighted E8/FKG circuit estimate and the complete
tail record remain open. **Do not duplicate Gate A, the ordered embedding or
these new canonical bridges, and do not assume a different private module is
imported on public `main`.**

The recent first-pair/crossing/radius geometry packages listed below were
independently read and replayed, but are private accepted fragments during
Gate A, not yet a canonical crossing-tail theorem. Their mathematical
nonclaims are essential. Read their source and `PROOF.md`/`SCOPE.md` if those
workspaces are available; otherwise do not invent local `.ultramath` paths on
a fresh clone.

## Required semantic warning for the arm-tail route

The current fixed-`Complex.arg` representation of alternating arms is not the
published cyclic-order relation compatible with the dyadic reduction. A
reviewed actual square-ice environment violates that proposed monotonicity:
its counter at `(16,4)` is at least two and at `(16,8)` at most one. Read
[ACTUAL_CUT_ARM_OBSTRUCTION.md](ACTUAL_CUT_ARM_OBSTRUCTION.md) before using
Lemma 19.5/19.7. The auxiliary arm-dyadic decomposition remains conditional on
an explicit restriction now proved unavailable generally; do not drop that
premise. This blocks one formal representation, not DKKLM's original theorem.
Repair/bridge circular order or an angular cut first, without changing the
rectangle obligations below.

## The bottleneck in one sentence

All downstream packages need a **single intended plane law** with the actual
DKKLM crossing/arm probabilities, compatible component-radius trapping and
nested rectangle counting. We have many conditional consequences of that
input, but have not constructed it on the common square-ice model.

Set, wherever these sourced inputs are available,

```lean
D := (commonLimitCertificate H U).balancedPlaneLimit.model
```

with the actual `H : RectangularTorusLimitInput` and maximal-colouring
uniqueness input `U`. The target is a **genuine**

```lean
A : CrossingArmTails Environment Lattice Lattice D.π
```

together with `ActualRadiusCircuitInterface D A` and, for the full component
statistics, `ActualSameScaleCrossingInterface D A`. Merely constructing a
record whose fields are the desired estimates as hypotheses is not a solution.
`H,U` themselves remain explicit sourced inputs unless you actually
construct them.

The authoritative existing interfaces are:
- `SquareIce/Components/Tails.lean`: exact `K`, four-direction `Z`, `β>0`,
  `0<q<1`, the quadratic arm tail and rectangle tail in full quantifier form;
- `SquareIce/Components/ActualFullPlaneComponentStatistics.lean`: exact
  `ActualRadiusCircuitInterface`, `ActualSameScaleCrossingInterface`, radius
  tails, all-odd AE finiteness and the common component-statistics consumer;
- `SquareIce/Probability/ActualCutArmNonvacuous.lean`: literal
  `actualCutArmK`, including raw angle order, floors/ceilings and scales;
- `SquareIce/TorusLimit/Bridge/CommonLimitClient.lean`: canonical common-law
  transport and genuine zero-winding sequence identification.

## Primary assignment: the finite-volume probability law

**Prove the intended finite-volume crossing/arm estimates with uniform
constants on the actual both-zero-winding square-ice sequence, then transfer
them to common `D`.** This is the first result that would remove an actual
bottleneck rather than another wrapper around it.

The required arm-tail shape, for the literal counter and every admissible
`4 ≤ r ≤ R/2`, is the common-law quadratic bound with prefactor `2` and
exponent `β*m^2`; the rectangle shape uses all four directions, `32 ≤ t`, the
literal `crossingN t` convention and `2*q^m`. Do not silently replace
`actualCutArmK`, the exact published cyclic crossing counter, or their scales
by easier variables.

A lawful route is to formalize the actual DKKLM Lemma 19.1 / Theorem 19.7
mechanism on the correct finite model and use the proved weak-limit/clopen
transfer. A useful conditional result may make a **specific remaining analytic
or geometric premise** visible; it may not hide the full finite-volume bound
behind `hbound`, `q`, a new structure or a renamed `DKKLMInput`. Conversely,
literature citation alone is not a Lean proof of a missing theorem: clearly
separate a conditional transfer from a formal proof of the cited statement.

### What the latest accepted packages really supply

These are tools to reuse, **not** that finite-volume law:

1. **First-pair probability bridge (m6).** The literal all-plus left-boundary
   cylinder is clopen; its exact finite zero-winding expectation converges to
   common `D`. Alternating crossings are incompatible with it, giving the
   sum bound of crossing and blocking masses. An eventual all-plus mass floor
   and cofinite `LeftBoundaryPlusBranching` still supply the decrement
   `(c^(48n+1))⁻¹`. The floor/branching premises are **not proved**. Source:
   `.ultramath/smx16vcm8/m6/overlay/SquareIce/TorusLimit/CommonLimitFirstPair.lean`.
2. **Finite-volume support (m5).** An explicit periodized zero-winding torus
   representative lies in the source-scale odd-tent cylinder for every
   `m ≥ 19`, with literal `actualCutArmK = 0`. Its measure is positive and at
   least inverse cardinality. **Cardinality-dependent bounds may vanish**, so
   this gives no uniform limit mass. Source:
   `.ultramath/smx16vcm8/m5/overlay/SquareIce/Probability/PeriodicOddTentWitness.lean`.
3. **Four-direction enlarged counter (m3).** Exact `Nat.findGreatest`
   dictionary with geometric packing bound `48n+1`, literal four-rectangle
   isometry transport, conditional finite-volume-to-common-`D` transfer, and
   successive-pair recursion. It deliberately omits some published cyclic
   ordering/outermost-sign data, so **do not identify it with DKKLM's exact
   `Z_hor` without proving that identification**. Source:
   `.ultramath/smx16vcm8/m3/overlay/SquareIce/Probability/ActualRectangleCrossingTail.lean`.
4. **Radius trapping and translation (m4).** Exact even-translation/gauge
   transport. A zero gauged counter does trap radius independently of the
   missing gauge-minus-one arm-count equality. Full `A` plus only the
   critical-scale `K = actualCutArmK` identity constructs the radius
   interface. It supplies neither `A` nor positive zero-K mass. Source:
   `.ultramath/smx16vcm8/m4/SquareIce/Probability/ActualCutArmTranslation.lean`.
5. **Signed/open blocking (m8).** Actual transverse path traces are disjoint;
   unequal-winding events therefore have mass sum at most one on common `D`.
   This is **not a primal/dual rectangle alternative** and proves no dual-path
   existence or positivity. Sources:
   `.ultramath/smx16vcm8/m8/SquareIce/Probability/ActualSignedOpenPlanarBlock.lean`
   and `ActualCommonSignedOpenPlanarBlock.lean`.
6. **MGF-to-second-moment comparison (m1).** Exact
   `∫X² ≤ (exp 1 - 1)c` from a sub-Gaussian MGF and literal zero-winding
   height specialization, plus conditional common-`D` regularized upper
   logarithmic moment. The **uniform finite-torus sub-Gaussian MGF family is
   an unproved input**. No lower DCHLRR bound is obtained. Sources:
   `.ultramath/smx16vcm8/m1/overlay/SquareIce/TorusLimit/PositiveLogMomentComparison.lean`
   and `PositiveLogMomentComparisonClient.lean`.

The active live direction at the time of writing is m2 on frozen-residual
signed mass (`smx16vcm8`, d2). **Inspect that board before taking the same
direction.** Its exhaustive four-torus calculations suggest a residual
comparison only at N=2; a finite calculation does **not** prove a uniform
branching theorem or common-`D` nondegeneracy.

### Required mathematical restrictions

- A first-pair bound does **not** imply the geometric multi-pair tail. m3's
  explicit two-atom plateau example rules out that inference. The needed
  successive estimate is, for every `j`, an inequality from threshold
  `2*(j+1)` to threshold `2*j+1`, with the conditional exploration argument,
  not a product-of-marginals assumption.
- DKKLM's remote/cylinder and FKG hypotheses must be transported with their
  precise event classes and size restrictions. In particular, do not
  substitute a generic zero-winding FKG theorem for the extra E8 restriction
  used in DKKLM Definition 18.1/Lemma 18.5.
- No Dirac, finite-orbit, flat-periodic-flip, product-marginal,
  independent-geometry, independent-sign, Gaussian/Wick or free-fermion
  replacement. No invented stationary absolute height when only increments
  are stationary.
- No arbitrary local-pattern zero-winding completion or a uniform spectral
  gap in period.
- Positive mass at every finite volume is not a persistent lower floor;
  bounded finite checks and an accepted board are not common-law limits.
- Do not claim `K = 0` has positive probability from a single example,
  from one blocking inequality, or from m5's inverse-cardinality bound.

### Useful intermediate deliverable if the full probability proof stalls

Produce one **new, unconditional** declaration on actual normalized
zero-winding square-ice heights, quantified over the full intended sequence
(not one N), that advances the successive-pair/circuit conditional estimate
or the exact published `K/Z` identification. State its remaining external
inputs individually and exactly. A theorem that still starts from the entire
desired common-`D` tail as a premise is not progress on this bottleneck.

## Secondary gate A: use the revised Section 3 correctly

The new manuscript explicitly proves the augmented component/potential/
radius equivariance, defines the **relative selected-spin** sigma-algebra,
establishes `relcomm`, and derives the conditional sign-moment identity in
both phases. Formalize these as one coherent law on actual components, not
independent fair signs on arbitrary marked classes. Existing saturated-band
and selected-field flips are reusable only after this interface is checked.

The new local-mixing subsection also supplies an argument identifying the
joint arrows/origin-colour law as `π ⊗ Unif{0,1,2}`, via Ray--Spinka
ergodicity and colour permutation together with DKKLM uniqueness of the
appropriate flip-invariant ergodic Gibbs law. Then it gives finite exterior
independence, decrement/two-step exploration, scale termination, finite
agreement, product-law and weak-limit steps. Treat every one as a native
proof obligation. The relevant new labels are:

- `eq:mixing.finite.exterior`
- `eq:mixing.decrement`
- `eq:mixing.two.iterations`
- `eq:mixing.scale.exit`
- `eq:mixing.finite.agreement`
- `eq:mixing.product.law`

Do not relabel the earlier abstract coupling or finite Ray--Spinka clients as
the intended measure-theoretic theorem. Conversely, keep the new manuscript's
identification argument in view: an old work order saying "the manuscript
merely asserts the joint law" is now **stale**.

## Secondary gate B: use the revised Section 5 without redoing `celj`

The core `celk`, `celmin`, `celfree` and `celj` statements are algebraically
retained, with the explicit residual form
`ν/2 ||F-R_U||²`. Do not rewrite the already verified grid duality layer
merely because the paper expanded its exposition.

The new proof instead isolates intermediate work worth formalising:
- `eq:cell.euler`: primal and adjoint Euler equations;
- `eq:cell.restriction.harmonicity`: zero-extension of Dirichlet tests,
  including the boundary/exterior-plaquette justification;
- `eq:cell.gradient.comparison`: stationarity with `celj` and gluing produces
  the global/local gradient comparison of order `2(g_j-g_n)`;
- the `celfm` flux bound with explicit terms `8*C_0(g_j-g_n)` and
  `4*ε²|p|²`, then detailed cutoff, level and localization/absorption steps;
- the perturbation factor `1+2δ/ν` and operator-norm estimate `2δ`.

These remain finite-cell/contraction work orders, **not** claims of complete
`celdec`, `celshort`, `celwide`, `celall`, `celiso`, changing-scale moments or
small-mass response. The intended statistical model and changing-field
conditions must be supplied, not replaced by a constant finite-cell datum.

## Ordering and completion contract

1. Reconcile the current GitHub baseline and the newest paper update; do not
   redo Gate A, core `celj`, or the reviewed finite-support wrappers.
2. Spend the main effort on the **finite-volume crossing/arm probability
   input** or a precise missing conditional geometric estimate on the real
   sequence. Section 3 identification/mixing is the next source-fidelity
   dependency if that is where you can make actual progress.
3. Only after the common geometric statistical inputs exist should the
   component count/radius statistics, changing-cell and small-mass response,
   normalized brackets, tightness/J1 and exact covariance be assembled.
4. Report exactly which input remains open. A conditional reduction is useful
   only if its hypotheses are explicit, genuinely weaker and not synonymous
   with the desired conclusion.
5. Never call `qip`, `thm:main`, Gate B, Gate 2 or the whole bottleneck solved
   from an accumulated conditional interface or a green root build alone.

## Lean verification and integration

Use a private overlay under your assigned work directory; do not write
competing artifacts into a running root gate. Re-elaborate every new source,
client and audit with `-DwarningAsError=true`. For **every** public, private
and local declaration, provide a full-`@` `#check` with full names, universes
and explicit binders and an individual `#print axioms`. Only `propext`,
`Classical.choice` and `Quot.sound` are permitted. No `sorry`, `admit`, custom
axioms, `native_decide`, `unsafe`, `opaque`, `proof_wanted`, declaration
`constant`, unqualified `choice`, or `debug.skipKernelTC`. Scan stripped
comments/strings and preserve canonical source/artifact hashes.

For any reused external Lean source, record repository, exact 40-character
commit, path, licence, toolchain and source hash and re-elaborate natively;
do not trust its `.olean`. Preserve all external theorem hypotheses and
sample-space conventions.

A private compile is not root integration. Before claiming a canonical
checkpoint, integrate once, eliminate namespace/instance collisions without
weakening statements, register the audit, and run:

```bash
mkdir -p .scratch/tmp
export TMPDIR="$PWD/.scratch/tmp"
python3 scripts/build_square_ice.py --incremental
python3 scripts/verify_square_ice_additions.py --jobs 1
```

The registry is serial on the small shared VM. A completed member report is
not permission to skip that root gate or the per-declaration audit. State the
result cache mode and any checks that did not complete.

## Required GitHub synchronization

Commit and push the finished, checked changes to the connected `main`, then
fetch and verify its exact tip. Do not silently force-push, overwrite other
work, or claim that a local commit is already public.

**Every future manuscript update must update both [`paper/main.tex`](../../paper/main.tex)
and [`paper/main.pdf`](../../paper/main.pdf) on GitHub.** Preserve the new
attachment for provenance, replace the tracked LaTeX source exactly,
rebuild the PDF from that exact file with `latexmk -pdf
-interaction=nonstopmode -halt-on-error`, check diagnostics and substantive
proof changes, and commit/push both together. The durable instruction is in
[`paper/README.md`](../../paper/README.md). Synchronizing the paper is a
separate deliverable, not evidence that its theorem has been formalised.
