# Component radius and same-scale count tails (direction d1)

These modules conditionalize the component-size/counting subsection of
`attachments/autoformalise-the-lean-code-rnuv/main.tex` without asserting any
of its geometric or DKKLM probability inputs.

## Files

- `ComponentTails.lean`: abstract crossing/arm data, radius-tail reduction,
  four-rectangle union bound, and uniform exponential tail for `N_t(x)`.
- `TailMoments.lean`: self-contained geometric layer-cake/Tonelli argument and
  all natural moments for a measurable Nat-valued variable with exponential
  tail. The scalar series is proved summable, and the moment function is proved
  Bochner integrable.
- `ComponentMoments.lean`: fixed-`(x,t)` bridge and the uniform moment corollary.
- `Audit.lean`: `#print axioms` checks of the principal declarations.

## Exact remaining inputs

`CrossingArmTails` has the following fields, all explicitly unproved data:

1. `beta_pos`, `0 < q < 1`.
2. `quadratic_arm_tail`: for `4 ≤ r ≤ R/2` and `m : ℕ`,
   `μ {ω | m ≤ K ω v R r} ≤ ofReal (2 * (r/R)^(beta*m^2))`.
3. `rectangle_crossing_tail`: at `t ≥ 32`, for each of four directions,
   `μ {ω | 2*m ≤ Z ω x t d} ≤ ofReal (2*q^m)`. This is the exact specialized
   input needed for `lem:interface.to.crossing`; it is not a claim to formalize
   the full DKKLM alternating-arm or rectangle propositions.

`RadiusTailData` adds only the deterministic trapping statement
`K ω v (L/8) 4 = 0 → radius ω v ≤ L` for `L ≥ 64`.

`ComponentCountData` adds:

- the pointwise large-scale interface `N ≤ 2 + ∑ d : Fin 4, Z` for `t ≥ 32`;
- a natural finite-box bound `N ≤ smallScaleBound` for `1 ≤ t < 32`.

The final moment theorem additionally requires `IsProbabilityMeasure μ` and
`Measurable (fun ω => N ω x t)` for every `x,t`. Measurability is not silently
inferred from a tail inequality.

## What is proved

- `measure_radius_gt_le`: the exact bound `2*(32/L)^beta` for `L ≥ 64`.
- `radius_tail`: the paper's `C*L^(-beta)` form with
  `C = 2*32^beta`.
- `measure_count_ge_le_pow`: `P(m ≤ N) ≤ 8*q^crossingIndex m`, where
  `crossingIndex m = (m-2)/8` in Nat arithmetic. The proof gives the finite
  inclusion into the four crossing events and uses only subadditivity.
- `measure_count_ge_le_exp`: for every `1 ≤ t` and `m : ℕ`, the bound is
  `uniformTailPrefactor D * exp (-countRate D*m)`, where
  `countRate = -log q/8` and
  `uniformTailPrefactor = 8*exp(9*countRate) +
      exp(countRate*smallScaleBound) + 1`.
  The small-scale and large-scale branches are both included.
- `summable_geometricLayer`: the real weighted geometric series used in the
  moment constant is summable (rate `c/2`). Thus all constants are finite real
  numbers, not a possibly-infinite ENNReal bound.
- `lintegral_rho_pow_le`: finite geometric telescoping, level-set integration
  and Tonelli interchange are explicit.
- `integrable_moment`, `integral_moment_le`: for each `p : ℕ`, the real `p`-th
  power is integrable and has expectation at most `momentBound E p`.
- `exists_uniform_moment_bound`: one finite constant `Cp`, uniform in every
  `x` and every `1 ≤ t`, satisfies `∫ (N : ℝ)^p ≤ Cp`.

The moment code uses `rho = exp(c/2)`. The factor
`p!/(c/2)^p` comes from `Real.pow_div_factorial_le_exp`. The geometric identity
is in a semiring, so it requires no ENNReal subtraction. All infinite sums and
measure interchanges are explicit in the source.

## Not discharged

The alternating circuit construction, Jordan/nesting geometry, DKKLM arm and
crossing tails, odd-face box-cardinality proof, and component measurability are
separate inputs. Nothing here proves `thm:main`, the balanced-six-vertex/GFF
claim, E5 from scratch, conditional Rademacher independence, or the transverse
band moments.

## Replay

From this directory, with the supplied Lean 4.33.1/Mathlib environment:

```bash
lean -o ComponentTails.olean ComponentTails.lean
lean -o TailMoments.olean TailMoments.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o ComponentMoments.olean ComponentMoments.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean
```

The audit reports only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound` for the principal declarations.
