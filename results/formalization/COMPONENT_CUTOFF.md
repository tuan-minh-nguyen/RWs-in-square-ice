# Finite component nesting and cutoff covariance

## Outcome

`SquareIce/ComponentCutoff.lean` is a standalone Lean 4.33.1 module for the finite deterministic and conditional-sign parts of the square-ice component cutoff argument. It imports the reviewed `SquareIce.Probability.Rademacher` module. It contains no `sorry`, `admit`, or custom axiom and does not state or prove `thm:main`.

## Exact interfaces

`Geometry ι A V` has three types: a finite component index type `ι` in applications, a planar ambient pseudo-metric space `A`, and a vertex type `V`. Its fields are:

- `toAmbient : V → A`, the vertex embedding;
- `potential : ι → V → ℤ`;
- continuum `fill`, exterior-circuit `interior : ι → Set A`;
- integer `boundarySign`, together with a proof that every value is either `1` or `-1`;
- boundedness of every filled set.

The radius is definitionally

```text
radius C = 1 + Metric.diam (fill C).
```

`V` is not given a metric and is never used to compute this diameter. Thus a lattice-trace diameter is not silently substituted for the continuum one. For the literal lattice statement, `A = ℝ × ℝ` has the product (supremum) metric, `V = ℤ × ℤ`, and `integerToPlane` is the coordinate-cast embedding. `dist_integerToPlane` proves that ambient distance equals the real-valued `lInfinityDist` used in the covariance corollary.

`Active C x` means `potential C x ≠ 0`, and `componentsAt x` is the finite set `C_x`. The cutoff uses exactly `[1,L]`; a general band uses its supplied radius set, and `(R,L]` is used for the cutoff difference.

## Named external inputs, not discharged results

1. **`PlanarSupportInput G`.** If a potential is nonzero at a vertex, its ambient image lies in both `fill C` and `interior C`. This isolates the support input from planar duality in `prop:comp.rep` and part (i) of `lem:nested.external.circuits`.
2. **`DKKLMInput G`.** For components active at one vertex, it assumes precisely strict interior trichotomy, strict fill inclusion induced by strict interior inclusion, and sign reversal between consecutive active exterior circuits. These are the finite level-line-tree facts used in part (ii). No DKKLM theorem, Jordan curve argument, or finite-to-full-plane limit is asserted as a Lean theorem here.
3. **`EdgeReconstructionInput G`.** This supplies the unique contributing component on an oriented edge, its signed height-increment reconstruction, vanishing for every other component, and `|dh(e)| = 1`. It is an interface to the local component-potential result, not a proof of that result.
4. **Actual square-ice geometry and law.** Constructing these structures from the reviewed height modules remains external to this module. So do boundedness in the actual model, the almost-sure full-plane nesting statement, and the identification of the actual conditional law with the finite uniform-sign model below.

No radius-tail, crossing/arm-tail, E5, or external-circuit diameter-comparison statement is assumed or proved.

## Proved consequences

### Nesting and radius order

- `activeLinearOrder` constructs a genuine `LinearOrder` on the subtype of components active at `x`; strict order is strict interior inclusion.
- `enumeration` enumerates all active components from innermost to outermost.
- `enumeration_prec` proves strict nesting for every pair with increasing indices.
- `enumeration_boundarySign_succ` proves the displayed successor formula `s_{j+1} = -s_j`. The successive entries are proved consecutive using the order isomorphism; only the sign-reversal parent rule is imported through `DKKLMInput`.
- `fill_ssubset_of_prec`, `radius_le_of_prec`, and `radius_mem_Icc_of_between` prove strict fill nesting, radius monotonicity, and the order-interval property for a closed radius condition. Strict radius growth is deliberately not claimed.

### Finite signed fields and cutoffs

- `expect_signedField_zero` and `expect_cutoff_zero` give conditional centering.
- `expect_disjoint_signedField_observable_mul` proves factorization of *all* real observables of two disjoint radius bands, using the already-proved Boolean-product Rademacher argument.
- `cutoffComponents_sdiff` and `cutoff_sub_cutoff` prove exactly
  `ψ_{R,L} = h_{≤L} - h_{≤R}` for `R ≤ L`.
- `signedFieldIncrement_mask` proves `dψ_I(e) = dh(e) 1_{r(C(e))∈I}`.
- `abs_signedFieldIncrement_le_one` proves the one-edge bound.

### Covariance range

`expect_cutoff_mul` first proves the exact frozen-geometry formula

```text
Eε[h_{≤L}(x) h_{≤L}(y)] =
  ∑ C with radius C ≤ L, χ_C(x) χ_C(y).
```

If both potentials in a summand are nonzero, `dist_le_radius_sub_one` gives the sharp inequality

```text
dist (toAmbient x) (toAmbient y) ≤ radius C - 1.
```

Together with `radius C ≤ L`, this contradicts ambient distance greater than `L`. The ensuing theorems are:

- `Geometry.expect_cutoff_mul_eq_zero_of_dist`: frozen finite geometry;
- `Geometry.expect_cutoff_mul_eq_zero_of_lInfinityDist`: integer vertices embedded canonically in the continuum;
- `FiniteGeometryLaw.expect_cutoff_mul_eq_zero_of_dist`: arbitrary normalized finite geometry marginal with independent uniform signs at each fixed geometry;
- `FiniteGeometryLaw.expect_cutoff_mul_eq_zero_of_lInfinityDist`: the corresponding literal lattice/continuum statement.

`FiniteGeometryLaw.expect` is a direct finite weighted sum of uniform Boolean expectations. Nonnegative weights sum to one and `expect_const_one` checks normalization. It is not presented as an infinite measure-theoretic conditional-expectation construction.

## Verification

Run from this member directory:

```bash
scripts/build_component_cutoff.sh
```

The script freshly compiles the reviewed Rademacher source and this module into the local `.scratch/build`, independently compiles `tests/ComponentCutoffAudit.lean`, and rejects any `sorryAx` appearing in the audit. The successful end-to-end run showed only non-fatal linter warnings from the reviewed dependency. `#print axioms` for all six key theorems reports only:

```text
[propext, Classical.choice, Quot.sound]
```

The latest audit output is `.scratch/component-cutoff-audit.log`; the complete build output is `.scratch/build-run.log`.
