# Square-ice configurations and heights (member m2)

## Result

`Height.lean` is a standalone, sorry-free Lean 4 module (`import Mathlib` is its only import). It formalizes the full-plane algebraic part of Section 2.1 of Nguyen's paper:

* the `±1` arrow fields, the exact ice rule, translations, and global reversal;
* the four-arrow local states, the exact list of six states, and equivalence of the ice rule with two outgoing arrows;
* discrete signed line integrals and normalized primitives of curl-free integer one-forms on `ℤ × ℤ`;
* existence and uniqueness of the normalized square-ice height;
* a two-way equivalence `Environment ≃ NormalizedHeight`, with both inverse proofs;
- the translated/re-anchored height formula `h(x+z)-h(z)`;
- the parity identity `h(x) ≡ x₁+x₂ [ZMOD 2]`.

There are no external mathematical hypotheses and no added axioms. The axiom audit in `axioms.log` reports only `propext`, `Classical.choice`, and `Quot.sound` where applicable.

## Verification

From the repository root:

```bash
lean .ultramath/smwpwshfn/m2/Height.lean
```

Result: exit status 0, no output. `compile.log` is the captured empty output. The same command was also run as `lean Height.lean` from this directory. Checked with Lean 4.33.1 and the installed Mathlib.

File SHA-256 at verification:

```text
25afb971b903d92582ea40e6132a23a810422d83e71bc37f1237c7318108b64d
```

A placeholder scan found no `sorry`, `admit`, or `axiom` declaration. A copy of the source with `#print axioms` commands was compiled to produce `axioms.log`.

## Source-formula map

Checked against `attachments/autoformalise-the-lean-code-rnuv/main.tex`, especially lines 388–445 and the translation observation at lines 1364–1373.

| Paper formula | Lean declaration |
|---|---|
| ice rule, `eq:ice.rule` | `Environment.ice` |
| environment translation, `eq:def.translation` | `translate`, `translate_translate` |
| height relation, `eq:height` | `HeightRep`, `normalizedHeight_rep` |
| existence and uniqueness of normalized height | `exists_unique_height`, `normalizedHeight_unique` |
| one-Lipschitz heights, `eq:graph.hom` | `OneLipschitz`, `environmentHeightEquiv` |
| parity statement after `eq:graph.hom` | `height_modEq_two`, `normalizedHeight_modEq_two` |
| two outgoing arrows and six local states | `outgoing_eq_two`, `iceLocal_iff_six`, `iceLocal_of_outgoing` |
| translated/re-anchored height in Section 4 | `heightRep_translate`, `normalizedHeight_translate` |
| global arrow reversal | `reverse`, `normalizedHeight_reverse` |

The paper's nearest-neighbor condition `|x-y|=1` is represented by `Adjacent`: the four equalities `y=x±e_i`, with both orientations included. On integer lattice points this is exactly the same edge set, without choosing a norm on the product type.

The height signs were checked with `diagonalHeight h(x)=x₁+x₂`: it produces `ω₁=1` and `ω₂=-1`, one of the enumerated valid local states. No sign or normalization mismatch was found in the checked source formulas.

## Main reusable declarations

* `intSum_succ`, `intSum_pred`, `intSum_succ_sub`: signed integer integration and telescoping.
* `potential_e1`, `potential_e2`, `potential_unique`: primitives of closed discrete one-forms.
* `arrowOfHeight`, `arrowOfHeight_rep`: construct an environment from a one-Lipschitz height.
* `oneLipschitz_of_heightRep`: every height representation has exact unit jumps.
* `normalizedHeight`, `normalizedHeight_rep`: canonical height and its two arrow equations.
* `environmentHeightEquiv`: the exact equivalence between environments and normalized one-Lipschitz heights.
* `iceLocal_iff_six`: explicit enumeration, not merely a cardinality assertion.
* `outgoing_eq_two_of_iceLocal`, `iceLocal_of_outgoing`: both directions of the local ice-rule characterization.

## Scope and remaining gaps

This is deliberately the full-plane deterministic layer. It does **not** claim the Gibbs measure, its torus limit, logarithmic height variance, proper-3-coloring lifting, spin/component representation, or any part of the main diffusion theorem. Those remain separate dependencies.

No global primitive is asserted on a torus. A periodic arrow configuration can have nontrivial height periods; a periodic height must be assumed separately when needed, as the paper does in its finite-volume stream identity. The six local tuples are enumerated, but the figure's numbering 1–6 and the `a,b,c` weight partition are not assigned here.

No code was copied from public repositories. Inspection of the suggested `openai/math` paths did not lead to a directly reusable proved height primitive; all declarations in this file are proved locally against Mathlib.

## Integration

The file can be copied to an appropriate module path under the coordinator's `SquareIce/` directory. It already opens `namespace SquareIce` and requires no generated files, project-local imports, or addition of this directory to `LEAN_PATH`.
