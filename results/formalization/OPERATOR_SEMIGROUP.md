# Bounded-generator Laplace–resolvent port

## Outcome

A sorry-free Lean 4.33.1/Mathlib development is provided in namespace
`SquareIce.Analysis`. It verifies the bounded-generator Laplace representation
of the inverse resolvent and adds a bundled operator API, quantitative inverse
bounds, and the two-mass resolvent identity.

This is an analytic component for a future SquareIce proof, **not a proof of
`thm:main`**. In particular, the model-specific contraction property remains an
explicit input.

## Source and attribution

`OperatorSemigroup.lean` is adapted from
`.scratch/references/Lattice-Probability/LatticeProb/Analysis/OperatorSemigroup.lean`
at commit `0b6994229ccf31047ae7b654ecbec59496594700`. The unmodified source is
retained as `OperatorSemigroupUpstream.lean`; its SHA-256 is
`de2db23ee9f071e1532b07ad485e55724eb5edc0c228015229ed2f569e0d7224`.
The byte-for-byte upstream clone has the same hash and also compiles unchanged
under Lean 4.33.1.

The port changes only the source header and replaces namespace
`LatticeProb.Analysis` by `SquareIce.Analysis`; see `build/port.diff`.
Apache-2.0 attribution and change notices are in the source header. The upstream
license and notice are retained in `license/Apache-2.0.txt` and
`license/UPSTREAM-NOTICE.txt` (Copyright 2026 Ahmed Bou-Rabee; software developed
at Anthropic, PBC). The additions in the other modules carry the same license.

## Modules and mathematical content

### `OperatorSemigroup.lean`

For a complex Hilbert space `E`, a bounded `G : E →L[ℂ] E`, and positive real
`lambda`, define

- `operatorSemigroup G t = NormedSpace.exp (t • G)`;
- `resolventOperator G lambda = lambda • id - G`;
- `dampedOrbit G lambda u t = exp (-lambda*t) • operatorSemigroup G t u`;
- `laplaceVector G lambda u = ∫ t in Ioi 0, dampedOrbit G lambda u t`.

Assuming `∀ t ≥ 0, ‖operatorSemigroup G t‖ ≤ 1`, the file proves orbit
derivatives, generator/semigroup commutation, norm domination, integrability,
decay at infinity, both inverse identities

```text
resolventOperator G lambda (laplaceVector G lambda u) = u
laplaceVector G lambda (resolventOperator G lambda u) = u
```

bijectivity and the continuous linear equivalence, and the scalar Green–Kubo
identity `integral_inner_operatorSemigroup_eq_resolvent`.

### `OperatorBounds.lean`

Adds:

- `continuous_operatorSemigroup_apply` and `operatorSemigroup_zero_apply`;
- `laplaceVector_norm_le`:
  `‖laplaceVector G lambda u‖ ≤ lambda⁻¹ * ‖u‖`;
- `resolventEquiv_symm_opNorm_le`: the inverse has operator norm at most
  `lambda⁻¹`;
- `BoundedContractionGenerator`, bundling `generator` and its nonnegative-time
  contraction proof;
- bundled `resolvent` and `inverse` maps, both inverse equations,
  `inverse_apply`, `inverse_injective`, and vector/operator-norm bounds;
- `resolvent_sub`, `inverse_sub_inverse`, and
  `inverse_resolvent_identity`, proving
  `R_lambda - R_mu = (mu - lambda) • R_lambda.comp R_mu`;
- `integral_correlation_eq`, the Green–Kubo identity in the bundled API.

The norm estimate is proved by Bochner-integral domination and evaluation of
`∫ t in Ioi 0, exp (-lambda*t) = lambda⁻¹`. It is not an added resolvent-bound
assumption. The resolvent identity follows from injectivity and the two inverse
equations.

### `OperatorSemigroupExamples.lean`

Constructs `zeroGenerator` as a value of `BoundedContractionGenerator` and
proves the computational normalization check

```text
(zeroGenerator E).inverse hlambda u = lambda⁻¹ • u
```

Examples instantiate both inverse identities at that generator.

### Normalization relative to the paper

Damping is exactly `exp (-lambda*t)` and no factor of `lambda` is inserted into
`laplaceVector`. The complex inner-product identity uses Mathlib’s `⟪u,v⟫_ℂ`
convention. It is the scalar resolvent ingredient, not the paper’s full tilted
finite-state second-derivative formula `lambda² D(lambda) = 2 + 2 * ...`.
The zero-generator computation independently checks the `lambda⁻¹` constant.

## Verification and axiom ledger

Run `./check.sh` from this directory. It compiles, in order:

1. the unchanged upstream source;
2. `OperatorSemigroup.lean`;
3. `OperatorBounds.lean`;
4. `OperatorSemigroupExamples.lean`;
5. `Axioms.lean`, writing `build/axioms.log`.

The last full run completed with Lean 4.33.1, exit status zero and no warnings
in the four deliverable modules. A source scan found no `sorry`, `admit`, or
axiom declaration. Every one of the 29 audited theorems, including all main
inverse, Green–Kubo, norm, resolvent-identity, and concrete-example results,
depends only on `[propext, Classical.choice, Quot.sound]`. No `sorryAx` or
project-specific axiom occurs. Exact hashes and the namespace diff are in
`build/sha256sums.txt` and `build/port.diff`.

## Remaining gaps for `thm:main`

- `BoundedContractionGenerator.semigroup_contractive` remains to be constructed
  for the actual square-ice/tilted environment semigroup on its chosen Hilbert
  space. Packaging it is an interface, not a model-specific proof.
- `E` is assumed complete and the generator is bounded. This module does not
  perform an unbounded-generator closure or core argument if the intended model
  requires one.
- The module does not construct the tilted generator, differentiate its
  characteristic function, or identify the paper’s `Phi_i` and `D(lambda)`.
- It proves no energy/variational estimate, no finite-cell comparison, and no
  Tauberian passage or time bound. There are no hidden placeholders for those
  steps; they are simply outside this component’s scope.
