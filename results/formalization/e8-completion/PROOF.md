# Proof of the E8 odd-spin completion count and supporting layers

## 1. Modulo-eight sign fields

`DKKLMModEightSigns.lean` defines the two fields by the table

| odd residue | first sign | second sign | odd spin |
| --- | --- | --- | --- |
| 1 | + | + | + |
| 3 | + | - | - |
| 5 | - | - | + |
| 7 | - | + | - |

The integer proofs establish the product formula, checkerboard parity,
constancy at plus/minus even faces, and both unit-square change statements.
`DKKLMModEightForward.lean` evaluates these fields on actual E8 gauge
heights. The literal `8Z` period-gain condition makes the descended torus
fields independent of representatives. Under auxiliary admissibility, a
change of the first field forces membership in `openPlusEdges`; a change
of the second forces membership in `openMinusEdges`. The complementary
field is constant, and constancy follows outside the corresponding set.

## 2. Inverse residue reconstruction

`E8ModEightInverse.lean` reconstructs parity-compatible unit-step
`ZMod 8` residues from compatible sign pairs. The inverse table fixes odd
residues. At an even face it uses the even spin and the common
complementary sign. The explicit transition table checks every oriented
edge case.

The integer lift chooses a representative `±1` of each residue increment.
The plaquette identity proves the one-form closed; integration therefore
produces a one-Lipschitz integer height whose cast is the original residue
field. Periodicity of the residues forces every closed height gain into
`8Z`. `sign_eq_faceSpin_of_intCast_eq` identifies the residue spins with
the repository's canonical `faceSpin`.

Equal spin fields force equal local increments. The difference is then
constant over the whole lattice, and its value at the origin is either zero
or four modulo eight. Thus `spinFibreEquivBool c : Bool ≃ SpinFibre c`
packages the exact two-to-one ambiguity, with fixed-point-free shift four.

## 3. Odd graphs and component counting

`E8ComponentSignCount.lean` defines sign fields constant on connected
components and identifies them with Boolean assignments on the component
type. Their number is `2^f`.

For two graphs on one nonempty finite vertex type, `spinPair` is the
Boolean sign product. Simultaneous negation preserves it. If the union is
preconnected, equal products imply equality of the pairs or equality after
one simultaneous flip: each pointwise difference is constant on the union.
Every product fibre has exactly two elements.

`DKKLMOddGraphs.lean` defines the odd faces of an even square torus and the
square-indexed odd diagonal graph. Two diagonal steps give horizontal or
vertical displacement by two. The natural induction and the two parity
forms of odd vertices prove connectivity of the full graph, including the
period-two torus. Since the signed open sets are disjoint, their two
deleted-edge graphs have the full graph inside their union, hence their
union is also connected. Consequently the component-sign product has
`2^(fPlus + fMinus - 1)` possible values.

## 4. Identification of the actual completions

`DKKLMOddSpinCompletionCount.lean` proves that this sign-range cardinal is
also the literal completion count, not merely a graph-theoretic analogue.

1. Three-edge local paths around each even face show the local constancy
   required by the inverse residue reconstruction. At plus even faces the
   relevant squares cannot be minus-open; at minus even faces they cannot
   be plus-open.
2. The reconstructed residue field is periodic. A normalized zero/two
   integer anchor and a zero/four residue shift yield the literal E8
   witness, including its one-Lipschitz lift and `8Z` gains.
3. Fixed even spins determine the even agreement set. Outside `B`, both
   graph edges are available, so both signs—and their product—agree across
   the odd diagonal. This proves the remaining auxiliary cover and hence
   `ValidOddSpinCompletion`.
4. For any valid completion, the canonical E8/gauge equivalence supplies an
   environment whose forward signs reconstruct the same odd spins. Equal
   completion states correspond exactly to equal component-sign products.
   The forward/inverse round trip proves surjectivity.
5. Every completion fibre is equivalent to a component-product fibre and
   therefore has two elements. Sigma-fibre counting divides by exactly
   one factor of two.

The final rewrite through `oddSpinCompletionCount_eq_card_subtype` gives
`oddSpinCompletionCount_torusSpin` with D's literal `oddSpinCompletionCount`.

## 5. Normalization and adaptive fibres

`DKKLMCompletionNormalization.lean` proves raw finite sums of the form
`v*N` and normalized event masses `v*N/Z`, with support-gated filter atoms
and a separate literal both-zero-winding normalizer.

`DKKLMReveal.lean` formalizes Definition 15.3's exact reveal cylinders and
endpoint support. It proves finite measurability, the open-positive,
open-negative, and closed partition, support iff positive reveal
normalization, exact reveal mass and conditional atoms, and only the
explicit `c^|A|` ferromagnetic-factor lattice inequality.

`AdaptiveOrderedPairDecrement.lean` expands total probability over adaptive
exterior fibres, identifies the stable adaptive and fixed kernels, and sums
multiplied-through local inequalities with nonnegative atom weights. The
concrete start-side blocker supplies inclusion and disjointness, but no
positive uniform `δ`; that input remains explicit.
