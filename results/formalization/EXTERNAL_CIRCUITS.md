# E4/E5 handoff: actual agreement circuits, dual fills, and finite counts

This is a **partial deterministic advance**, not a proof of `thm:main`, of
DKKLM boundedness, of either crossing/arm tail, or of the full-plane nesting
theorem. No `sorry`, external axiom, or unproved named theorem is used.

## Build and dependencies

From `.ultramath/smwpz7vmp/m3/` run `./verify.sh`. It uses Lean 4.33.1 and the
project's existing Mathlib and `SquareIce` build, and adds the accepted m1 E3
modules on `LEAN_PATH`. In particular, the actual `AgreementDiagonal`,
`complementComponent`, bounded `componentPotential`, and `zeroEvenHeight`
constructions are not duplicated here. No root/coordinator file was edited.
The script compiles all three modules and audits the declarations listed in
`Audit.lean`; `verification.out` records only the standard axioms `propext`,
`Classical.choice`, and `Quot.sound` (some theorems use fewer).

## Exactly proved in `DualFill.lean`

For an actual normalized-height agreement component, the *discrete dual fill*
is the set of faces with no `componentForm`-zero path to the explicit exterior
anchor. This is a formal planar-dual candidate for `Fill(C) ∩ ℤ²`; its equality
to the paper's continuum fill is deliberately **not** asserted.

* `dualFill_finite` and `dualFill_subset_excluded`: the fill is finite.
* `support_subset_dualFill`: every primitive normalized at the exterior anchor
  is supported there. Consequently the actual `componentPotential` is.
* `complementComponent_subset_dualFill`: every odd face of the component is in
  the fill, using m1's proved potential parity, not a support assumption.
* `planeFill` embeds these integer faces in `ℝ × ℝ`, and `dualRadius` uses
  `1 + Metric.diam planeFill`. This is an exactly specified **discrete radius
  model**, not a silently substituted continuum radius.
* `dualRadius_le_of_planeFill_subset_closedBall`: if the plane fill is trapped
  in a ball of radius `L/8` and `L ≥ 4`, then `dualRadius ≤ L`. This is the
  metric content of the radius-tail reduction once a genuine circuit trap is
  established.
* `seed_mem_centeredFaceBox_of_active_of_dualRadius_le`: if the actual
  potential is active at `x` and the radius is at most `n+1`, the odd
  representative lies in the explicit box `centeredFaceBox x n`, whose
  cardinality is exactly `(2*n+1)^2`.

For the actual band `t < dualRadius ≤ 2*t` and injective odd representatives:

* `card_activeBand_le` and `card_sameScaleComponents_le` give the bound
  `card N_t(x) ≤ (2*ceil(2*t-1)+1)^2` for an arbitrary finite index family.
  Overcounting repeated components is harmless; no sign or independence law is
  hidden in the count.
* `card_sameScaleComponents_small` gives `N_t(x) ≤ 127^2` for `1 ≤ t < 32`,
  the small-scale input needed by `Components.Tails.ComponentCountData`.
* `sameScaleSet_finite` removes the global `Fintype` hypothesis. Even with an
  infinite ambient index, the same-scale set is finite, and
  `ncard_sameScaleSet_le` gives the same explicit bound. The per-component
  finiteness proof `hC` remains an input; this does not prove DKKLM almost-sure
  boundedness.

## Exactly proved in `CircuitGeometry.lean`

A `SignedAgreementPath` is a list of selected faces with an actual
`AgreementDiagonal` between consecutive entries and the prescribed selected
spin. A `SignedAgreementCircuit` is closed, has `dropLast.Nodup`, and has at
least four non-closing vertices.

* `disjoint_signedAgreementPath_one_neg_one` and its circuit corollary:
  opposite-sign paths/circuits have disjoint vertex sets.
* `height_eq_of_mem_signedAgreementPath`: the normalized height is constant
  along any actual agreement chain. The proof transports equality across each
  diagonal using the checked local spin/height equivalence.
* `crossingN t = floor(t/8)` and `crossingRectangle` define the paper's four
  translated rectangles with short side `n` and long side `48n`, in the four
  rotations.
* `crossingRectangle_floor_subset_closedBall`: for `t ≥ 32`, every rectangle
  is contained in the closed `ℓ∞` ball of radius `3*t`.
* `two_t_le_twentyFour_crossingN`: for `t ≥ 32`, `2*t ≤ 24*n`, exactly the
  strip inclusion needed when clipping the two circuit arcs. Coordinate
  bounds for arbitrary points in every rotated rectangle are also proved.

These constructions do **not** define a circuit interior or claim to extract
crossings from nesting alone.

## Nonempty concrete instance in `ZeroEvenCircuit.lean`

Using m1's normalized zero-even heights (zero on even faces, `±1` on odd
faces), all complementary components are singletons.

* `signedAgreementCircuit_unitSelectedLoop` constructs an explicit four-edge
  actual selected agreement circuit around every odd seed.
* Every non-component face has an explicit zero-form path to exterior; when a
  vertical route would meet the seed, a one-step horizontal detour avoids it.
  Thus `dualFill_zeroEvenHeight = {seed}` and
  `dualRadius_zeroEvenHeight = 1`, including absence of holes.
* `componentPotential_zeroEvenHeight_at` evaluates every singleton potential
  as the singleton indicator.
* `rep_eq_of_active_of_active_zeroEven` proves that two components active at
  the same face must coincide. Nesting and consecutive-sign alternation are
  therefore instantiated in a genuine, though degenerate, model.
* No member of this model lies in a strict same-scale band when `t ≥ 1`.

## Remaining exact gaps

See `GapSources.md` for the primary-source statements and a four-stage gap
decomposition. In brief, what remains is:

1. continuum traces/Jordan interiors, external-boundary identification and the
   comparison between this discrete fill/radius and continuum `Fill(C)`;
2. the DKKLM level-line-tree parent argument giving strict nesting and
   consecutive external-sign alternation, then its finite-to-full-plane
   transfer;
3. clipping two arcs of every nested external circuit and proving
   `N ≤ 2 + sum_d Z_d`, with at most two crossings removed to start with `+`
   and leave an even count;
4. the actual square-ice specialization and measure transport of DKKLM Lemma
   19.1 and Theorem 19.7. Neither a quadratic-arm nor a rectangle-crossing
   probability estimate is assumed anywhere in these files.

No code was ported from an external project. The cited DKKLM preprint is used
only to identify mathematical inputs; m1's swarm modules are build dependencies
rather than copied code.
