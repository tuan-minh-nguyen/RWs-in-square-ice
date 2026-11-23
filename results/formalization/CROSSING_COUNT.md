# Actual finite short-crossing packing (E5 preliminary input)

## Outcome and source fidelity

`CrossingCount.lean` proves a deterministic finite packing estimate for actual
signed agreement paths, and derives probability-zero saturation bounds. It
proves neither DKKLM Lemma 19.1 nor Theorem 19.7.

The geometry follows Nguyen's attached `main.tex`:

* lines 1093--1113 introduce alternating horizontal/vertical paths and the
  maximum counts `Z_hor`, `Z_ver`;
* lines 1116--1133 state (but here do not assume) the crossing/arm tails;
* lines 1164--1179 define `R_E=x+[n,2n]x[-24n,24n]` and use `Z_hor` for the
  east rectangle. Accordingly, `EastShortCrossing` goes **left to right**, not
  bottom to top.

`integerToPlane_mem_crossingRectangleE_iff` proves that the new integer
rectangle is exactly `integerToPlane`-membership in the already integrated
`crossingRectangleE`; no separate rectangle geometry is substituted.

## What is proved

For `EastShortCrossing h kappa x n gamma`:

* `gamma` is the existing actual `SignedAgreementPath h kappa`;
* it is self-avoiding (`Nodup`), all its vertices lie in the exact discrete
  east rectangle, and its head/last vertices lie respectively on the left and
  right sides. Thus this is a discrete short-crossing representation.

The main declarations are:

* `exists_fst_eq_of_isChain`: discrete intermediate value for the actual
  `DiagonalAdjacent` relation. Weak endpoint inequalities include `n=0`.
* `eastShortCrossing_meets_middleLine`: every such path meets the vertical
  integer line at relative abscissa `n + floor(n/2)`.
* `EastShortCrossingPath.sign_eq_of_crossing` and `sign_eq_one_or_neg_one`:
  the selected sign is unique and really is `+1` or `-1`; the classical choice
  used to expose it adds no sign freedom.
* `middleVertex_injOn_of_pairwiseDisjoint`: middle vertices of disjoint paths
  are distinct.
* `card_pairwiseDisjointCrossingFamily_le`: every finite pairwise-disjoint
  family has cardinality at most `48*n+1`, the exact cardinality of the
  vertical segment. Signs may be arbitrary, so alternating families are
  covered by forgetting their extra data.
* `AlternatingEastCrossingList`: keeps actual disjoint paths and the
  consecutive selected-sign relation `tau=-kappa`. It deliberately omits
  cyclic-order and outermost-sign requirements, enlarging the event safely
  for upper bounds.
* `disjointEastCrossingCountAtLeast_of_alternating`: the alternating-list
  event implies the finite disjoint-family event with the same threshold.
  Pairwise disjointness proves `Nodup`, hence `toFinset` preserves length.
* `not_disjointEastCrossingCountAtLeast` and
  `not_alternatingEastCrossingCountAtLeast`: no at-least-`m` event occurs when
  `48*n+1<m`.
* `expect_disjointEastCrossingCountAtLeast_eq_zero` and
  `expect_alternatingEastCrossingCountAtLeast_eq_zero`: the corresponding
  indicator has expectation zero under every finite uniform law.
* `conditional_disjointEastCrossingCountAtLeast_expect_eq_zero`: the same
  conclusion on the actual integrated uniform law of
  `(E.condition g).Config`, where configurations are normalized square-ice
  heights. This is a model-independent consequence of deterministic
  impossibility, not an independence or mixing assumption.

All results hold for `n=0`; DKKLM's nondegenerate regime `n>=1` is included.

## Exactly what remains for E5

This is only a high-threshold saturation estimate. Still missing are:

1. the log-linear rectangle tail at meaningful scales, including its exact
   even-spin/full-plane or cylinder measure, conditional exterior events and
   square-ice arrow-law transport;
2. the quadratic arm tail and its precise exponent/radius hypotheses;
3. a continuum trace of the discrete paths, cyclic geometric ordering,
   outermost-sign and even-count data if an exact `AltHor`/`AltVer` structure
   is desired rather than the proved larger linear-alternating event;
4. rotations to all four rectangles, circuit arc clipping, and the actual
   inclusion `N_t(x) <= 2+Z_d(R_d)`;
5. any weak-limit or mixing conclusion.

Consequently E5 remains open. This file supplies no `q_cr`, no `beta`, no
nontrivial probability below the deterministic saturation threshold, and no
crossing-tail estimate for the full-plane square-ice measure.

## Integration and verification

The source was checked against the integrated `.lake` oleans without changing
coordinator-owned files. In this member directory run:

```bash
./verify.sh
```

The script recompiles `CrossingCount.lean`, checks `Audit.lean`, and rejects
placeholder/custom-axiom tokens. `verification.out` records the successful
run. Every audited declaration depends only on `propext`,
`Classical.choice`, and `Quot.sound`.

For project integration, the coordinator can place the unchanged source at
`SquareIce/Components/CrossingCount.lean`, import that module from the root,
and change the audit's first line to
`import SquareIce.Components.CrossingCount`. No new Lean axioms, definitions
of probability, or external library dependencies are needed. Integration
itself was not performed here.
