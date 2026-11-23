# Finite balanced conditioning and both-zero-winding laws

## Scope and source fidelity

This is a new finite-volume Track 6 result, not a proof of full DKKLM limit
identification and not a proof of `thm:main`.

Primary source: Duminil-Copin, Kozlowski, Lammers and Manolescu,
*Gaussian free field convergence of the six-vertex model with
$-1\leq\Delta\leq-1/2$*, [arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1),
submitted 6 March 2026. Definition 2.1 and the paragraph immediately after
(5), pp. 7--8, say that every ice configuration has the same number of left
arrows in each vertical column, and call it **balanced** when this number
equals the number of right arrows in every vertical column. At square ice,
`a=b=c=1`, the weight is uniform on ice configurations. Section 18, paragraph
after (321), identifies this event with zero height gain on circuits winding
vertically but not horizontally. Theorem 2.2 concerns conditioning on this
one balanced event; it does not define balancedness as both components of the
Lean `ZeroWinding` predicate.

The implementation consequently keeps the following two conditions distinct:

* `Balanced`: every signed column sum of horizontal arrows vanishes;
* `ZeroHorizontalWinding`: every signed row sum of vertical arrows vanishes.

Their conjunction is exactly the existing `ZeroWinding` predicate.

## Lean results

`BalancedConditioning.lean` imports the integrated
`SquareIce.TorusLimit.ZeroWindingWeakLimit` and Mathlib's conditional
probability module. It proves, without new axioms:

1. `balanced_iff_base` and `zeroHorizontalWinding_iff_base`: ice conservation
   reduces each all-row/all-column condition to one base line.
2. `balanced_iff_vertical_period`: balancedness is exactly zero height gain
   across the vertical period.
3. `zeroWinding_iff_balanced_and_horizontal_period`: both-zero-winding is
   balancedness plus zero height gain across the horizontal period.
4. `uniformPmfMeasure_map_subtype`: for a nonempty subtype of a nonempty
   finite type, pushing forward its uniform PMF measure gives the ambient
   uniform measure conditioned on the subtype. The proof computes the exact
   finite cardinalities and ENNReal normalizations.
5. `zeroWindingMeasure_map_val` and `balancedMeasure_map_val`: the actual
   inclusion maps identify the two finite sector laws with conditional
   probabilities of `uniformMeasure`.
6. `zeroWindingFiniteVolumeMeasure_eq_cond` and
   `balancedFiniteVolumeMeasure_eq_cond`: the same identities hold after the
   actual `periodicLift` to full-plane cylinder space.
7. `uniformMeasure_cond_balanced_cond_zeroHorizontalWinding` and
   `zeroWindingFiniteVolumeMeasure_eq_balanced_then_horizontal_cond`:
   conditioning the unconditioned torus law first on balancedness and then on
   the other winding constraint is exactly conditioning on `ZeroWinding`.

The new `balancedMeasure` and `balancedFiniteVolumeMeasure` are probability
measures under the explicit nonemptiness hypothesis. The existing checkerboard
proves `balancedPositiveEvenNonempty`, so every positive even square torus has
both balanced and zero-winding instances. No new stochastic model,
independence assumption, or limiting measure is introduced.

## Verification

From this member directory run `./verify.sh`. It writes only in this directory,
uses Lean 4.33.1 with the integrated root `.lake/build/lib/lean` and installed
Mathlib, builds `BalancedConditioning.olean`, and runs
`BalancedConditioningAudit.lean`.

The checked `audit.out` reports only `propext`, `Classical.choice`, and
`Quot.sound` for all eleven principal theorems. A token scan found no `sorry`,
`admit`, or custom `axiom` declaration. The script also checks the positive
even nonemptiness and probability-measure instances.

## Exact remaining inputs

This finite result does **not** supply any of the following:

* DKKLM Theorem 2.2's sequential finite-cylinder limit of the balanced laws;
* equality of that limit with the unconditioned rectangular-torus limit;
* uniqueness of weak cluster points or identification of the existing
  positive-even both-zero-winding subsequence with either DKKLM route;
* the DCHLRR logarithmic variance estimates, full `pi` identification, or any
  later analytic/probabilistic input to `thm:main`.

The next limiting argument must use the actual rectangular generalization
(or prove the required comparison), not silently infer limit uniqueness from
these square-torus conditional identities.
