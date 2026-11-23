# One-site positive-component merging and exact sign probability

## New proved result

For nonnegative torus-height profiles `ξ`, `η`, `ProfileInsertion ξ η v` says
that `ξ(v)=0`, `η(v)>0`, and the two profiles agree at every other torus
vertex. The old positive support embeds in the new one, giving a genuine graph
homomorphism and a map

`Φ : PositiveComponent ξ → PositiveComponent η`.

If an old positive vertex `u` is adjacent to `v` in `torusGraph`, then
`Φ(component u)` is the component of the inserted vertex. Consequently, for a
nonempty finite family `S`, all of whose components have such an adjacent
representative, `Φ '' S` is a singleton. This is graph merging, not only a
cardinality inequality.

The main theorem
`insertion_merging_cylinder_probabilities_with_boundary` adds an arbitrary
pre-existing positively wired set `B`. Suppose `v ∉ B`, `B` is compatible with
strict positivity on `ξ`, and all components in `S` avoid `B`. It proves the
exact identities

- under the actual normalized boundary-fiber law on `(ξ,B)`, the probability
  that all components in `S` have positive sign is `2 ^ (-S.card)`;
- under the actual normalized boundary-fiber law on `(η, B ∪ {v})`, the
  probability that every component in `Φ '' S` has positive sign is `1`.

The inequality form is
`insertion_merging_cylinder_probability_le_with_boundary`.

## Actual height operation

This comparison is not based on an abstract graph extension.
`raisedNonnegativeTorusHeight` constructs

`η(x) = ξ(x) + if vertexMod n x = v then 2 else 0`.

Under `ξ(v)=0` and `v ≠ vertexMod n 0`, it is proved to be a periodic,
nonnegative, normalized unit-jump height. The adjacency calculation uses that
every neighbour of the old zero site has height one.
`profileInsertion_raised` shows that this construction satisfies
`ProfileInsertion`. Every graph neighbour of a zero site is shown to belong to
the old positive support, and `raised_singleton_cylinder_probabilities` gives
the direct fair-sign-to-wired-sign instantiation `1/2 → 1`.

## Files and verification

- `OneSiteComponentMerging.lean`: complete Lean development and proofs.
- `OneSiteComponentMergingAudit.lean`: `#print axioms` and exact-type checks.
- `OneSiteComponentMerging.build.log`: successful module build (empty output).
- `OneSiteComponentMergingAudit.log`: all standard-axiom reports.
- `verify.sh`: reruns both commands and the forbidden-placeholder scan.

From the project repository root, run:

```bash
bash .ultramath/smwq7ag31/m6/verify.sh 2>&1 | tee .ultramath/smwq7ag31/m6/verification.log
```

Equivalently, from this directory:

```bash
export LEAN_PATH="$(cd ../../.. && pwd)/.lake/build/lib/lean:$LEAN_PATH"
lean -o OneSiteComponentMerging.olean OneSiteComponentMerging.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean OneSiteComponentMergingAudit.lean
```

Lean 4.33.1 compiled the module and audit with exit status zero. Every main
result depends only on `propext`, `Classical.choice`, and `Quot.sound`. There
are no `sorry`, `admit`, or custom `axiom` declarations. The only imported
project module is the existing `SquareIce.TorusLimit.BoundarySignProbability`;
no third-party code was copied or added.

## Exact remaining inputs and non-claims

This is a finite fixed-profile conditional-sign comparison. It requires the
stated adjacency/representative hypothesis for `S`, freeness from `B`, and
compatibility of positivity with `B`; none is hidden as a global assumption.
It does not identify the outer distribution of the inserted profile `η`, sum
over the `2^k`-weighted profile mixture, or prove a measure-level coupling.
Thus it does **not** prove full weighted absolute-height Holley/FKG, CBC,
logarithmic variance growth, or a full-plane theorem. Those require the outer
profile comparison and measure assembly in addition to this exact fiber step.
