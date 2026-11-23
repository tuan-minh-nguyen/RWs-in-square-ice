# Nested radial-tent components and an actual child-flip moment

## Result

`NestedTent.lean` constructs `height : ℤ × ℤ → ℤ` by a radial tent profile and proves `height_oneLipschitz`, `height_zero`, and `normalizedHeight : NormalizedHeight`. It imports the existing square-ice development, with no new third-party code or copied source.

The main compiled conclusions are:

- `radius_eq_of_oddOpenStep` and `radius_eq_of_mem_complementComponent`: an actual `OddOpenStep` preserves Manhattan radius. The proof compares the two even common neighbours; no Jordan-curve input or packaged component geometry is used.
- `finite_complementComponent`: every complementary component of this height is finite. `componentPotential_eq_zero_on_east_axis` gives zero exterior potential using the actual canonical zero-form path.
- For the components at `seedInner = (3,0)` and `seedChild = (5,0)`, `potential_inner_axis` and `potential_child_axis` calculate the genuine `componentPotential` values. On the east axis these are respectively `(2 at 0, 1 at 3, 0 at 4)` and `(-2 at 0, -2 at 3, -2 at 4, -1 at 5, 0 at 6)`.
- `inner_child_disjoint` and `inner_child_active_at_inner_face`: these are distinct bounded components and both potentials are nonzero at the inner face. `parent_child_exterior_sign_alternation` gives exterior signs `+1` at radius four and `-1` at radius six.
- `childConfiguration false` is the original normalized height; `childConfiguration true` is its actual component reversal, `flippedNormalizedHeight`. The depth `(4,5,6)` values change from `(4,3,2)` to `(4,5,6)`. `child_repeated_cost` proves the two following increments are both `-1` in the first state and both `+1` in the second.
- For the fair average of these two implemented normalized heights, `expect_child_even_sq = 20`, `expect_childIncrement = 0`, and `expect_childIncrement_sq = 4`. `child_even_value` identifies the even value exactly as `4 + 2 * ComponentSigns.spin b`.

## Exact remaining inputs

This is a nondegenerate finite component/depth identification, not a completion of the external level-line tree or of `thm:main`.

1. The module proves radial confinement, not the full equality of each component with an odd Manhattan sphere. It does not prove the general strict `dualFill` inclusion or a `Components.DKKLMInput` instance; those still require the exterior-circuit/fill argument. The words parent and child here refer to the explicit active axial pair at depths three/five with exterior depths four/six.
2. The Boolean fair average is the explicit two-state average of the base configuration and its actual child flip. It is not asserted to be sampled from the missing full-plane square-ice conditional sign law. Independence from other component signs and conditioning on the complete agreement-edge sigma-field remain external probabilistic inputs.
3. No tail estimate, uniqueness of an infinite nested tree, asymptotic variance, or logarithmic growth is claimed.

## Verification

Run from `.ultramath/smwq7ag31/m3/`:

```bash
LEAN_PATH="../../../.lake/build/lib/lean:$LEAN_PATH" \
  lean -o NestedTent.olean NestedTent.lean
LEAN_PATH=".:../../../.lake/build/lib/lean:$LEAN_PATH" \
  lean NestedTentAudit.lean
```

Both commands exited successfully. `Verification.log` records the build, audit, and placeholder scan. The source contains no `sorry`, `admit`, or `axiom` declaration. Every audited main result reports exactly `[propext, Classical.choice, Quot.sound]`.
