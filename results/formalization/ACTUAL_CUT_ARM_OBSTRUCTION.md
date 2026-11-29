# Fixed-angle obstruction for the current `actualCutArmK`

## Finding

The repository's current `AlternatingArms` definition orders arms by strict
increase of `Complex.arg` in the fixed branch $(-\pi,\pi]$. This is not a
correct formalization of DKKLM's cyclic order for the dyadic/arm reduction.

A reviewed explicit square-ice environment (an actual `arrowOfHeight` of a
normalized one-Lipschitz height) satisfies
$$2\le \texttt{actualCutArmK environment seed 16 4},\qquad
\texttt{actualCutArmK environment seed 16 8}\le1.$$
Here `seed = (1,0)`. Both scale pairs are admissible. The exact source-index
counterexample has base radius four, dyadic exponent two and inner dyadic index
one. Hence the proposed nested dyadic comparison for the **current fixed-angle
Lean definition** is false.

## Why it happens

In the larger arm annulus $(5,15)$, the constructed path pair is disjoint,
alternately signed and has strictly increasing fixed-branch start angles, so
the arm number is at least two. In $(9,15)$, the first positive arm must start
at the unique plus-support west point $(-8,0)$, whose displacement from the
seed is $(-9,0)$ and whose fixed-branch angle is $\pi$. A second arm would be
required to have a strictly larger `Complex.arg`, impossible since every such
value is at most $\pi$. The small arm number therefore vanishes and the second
counter is at most one.

The environment is not a probability substitute: the displayed height is
exactly zero at the origin, is one-Lipschitz because every nearest-neighbour
face edge joins even and odd faces, and is the normalized height of the actual
square-ice `arrowOfHeight` environment. No probability, support or positive
mass statement is assigned to this deterministic example.

## Scope: an obstruction to our formal event, not to DKKLM

This does **not** refute DKKLM's original cyclic-order counters, Lemma 19.5 or
Theorem 19.7. It blocks applying their dyadic reduction with the repository's
fixed-`Complex.arg` event without a semantic bridge.

The companion `ActualCutArmDyadic` bookkeeping proves exact zero normalization,
circuit-pair preservation under nested annuli, finite-box ceilings, and a
comparison conditional on an explicit arm-family restriction. That restriction
is *not* available universally: the counterexample rules it out. The exact
Dyadic module therefore must not be used with an omitted or unconditional
premise claiming this planar restriction.

The required repair is genuine circular order, or an angular cut/gauge which
rotates the angular branch before comparing, carried consistently through
`alternatingArmNumber` and `actualCutArmK`. Merely permuting a particular
family, renaming it, or retaining the failed restriction as a global
assumption is not a proof. The repaired counter still needs identification
with the paper's original event before it can be used for a formal radius/tail
claim.

## Native files and review evidence

Canonical modules:

- `SquareIce/Probability/ActualCutArmAngularObstruction.lean` — 34 declarations;
- `SquareIce/Probability/ActualCutArmDyadic.lean` — 17 declarations.
The original reviewed `PROOF.md` and `SCOPE.md` are preserved in the m2 private project directory.

The coordinator independently reran the member's `reproduce.sh`: four serial
warning-fatal direct Lean elaborations, all **51 full-`@` declarations and
individual axiom reports** (47 permitted nonempty groups and four axiom-free
reports), stripped scans and canonical before/after hash checks passed. The
canonical baseline for this replay was
`ee0a3de5fcc25b2d5d524beac4125d56b5d16687`. This is a mathematical
counterexample to a proposed reduction, not a claim that the earlier root contained a false unconditional dyadic theorem.
The modules have since been integrated and covered by the 1,660-module /
1,046-audit registry; see
[ORDERED_PROBABILITY_INTEGRATION.md](ORDERED_PROBABILITY_INTEGRATION.md).

The source comparison is DKKLM arXiv:2603.06268v1, equation (341), physically
checked in `.scratch/public-review/ordered-probability/dkklm.pdf`, whose hash
is `fe9ec40ea8b09c17ac0d762a7af9f0e744e7a06111f427bc1d047448727a4627`.

## Consequences for current priorities

1. Do **not** require future members to prove DKKLM's fixed-index dyadic
   reduction for the current unmodified fixed-angle definition.
2. Repair or bridge the angular convention first, and audit every downstream
   `K`/radius/same-scale statement for its precise counter definition.
3. The ordered **rectangle** event, two-gauge law, adaptive exterior DLR and
   finite-energy partial reductions from `smx1kf1ad` are separately useful
   but remain private, conditional and do not supply a volume-uniform
   successive-pair bound.
4. The main crossing/arm law, its probabilities and `thm:main` remain open.
