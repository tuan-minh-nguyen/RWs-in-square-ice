# Square-ice deterministic stream layer (member m6)

## Deliverable and build

`Stream.lean` is self-contained: it imports only `Mathlib` and has no dependency on this scratch directory, other swarm members, or a custom project file.

```bash
cd .ultramath/smwpwshfn/m6
lean Stream.lean
```

Tested with **Lean 4.33.1** (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) against the installed fully built Mathlib. Exit code: **0**. There are no linter warnings or errors; Lean prints one informational `ring_nf` normalization suggestion. The file contains no `sorry`, `admit`, or `axiom`.

Frozen-file SHA-256:

```text
0b486f9d4f64bb07a63aa738ed4f1efb6863a4485ea9c4881c3d8f5bb2397203
```

To integrate, copy `Stream.lean` into the coordinator's chosen module path and compile it there unchanged. Its declarations are in namespace `SquareIce.Stream`; no import rename is needed because its sole import is `Mathlib`.

## What is proved

The indexing type is `Torus n = (ZMod n) × (ZMod n)`. Finite-sum results carry `[NeZero n]`; pointwise algebraic results deliberately omit that instance. Faces use vertices
`z, z+e₁, z+e₁+e₂, z+e₂` counter-clockwise.

The checked declarations cover the following source formulas in Section 3.4, plus the height ice rule and jump rate:

| Paper formula / statement | Lean declaration |
|---|---|
| ice rule for height-derived arrows | `heightOmega_ice_rule` |
| total jump rate two | `jumpRate_heightOmega` |
| diagonal differences and plaquette Jacobian | `Dplus`, `Dminus`, `jacobian` |
| Jacobian antisymmetry | `jacobian_swap`, `jacobian_self` |
| `K₀ = pqᵀ - qpᵀ` is skew | `K₀_transpose` |
| height-curl identity in the proof of `prop:stream.identity` | `height_curl_identity` |
| `Jacobian.null.Lagrangian` | `sum_jacobian` |
| `stream.gauge.invariance` | `jacobian_gauge_invariance` |
| unscaled algebraic core of `face.Jacobian` | `rawFaceGradient_K₀` |
| `face.Jacobian` with both `2^(-1/2)` normalizations | `faceGradient_K₀` |
| `face.edge.energy` | `sum_faceGradient_dot` |
| `edge.weak.form` for arbitrary ±1 arrows | `component_weak_form`, `generator_weak_form` |
| `prop:stream.identity` on the torus | `stream_identity` |
| diagonal Dirichlet form | `stream_identity_self` |
| `local.skew.matrix` and local action | `localSkewMatrix`, `localStreamMatrix_action` |
| `stream.local.form` | `stream_local_form` |
| diagonal local face energy | `stream_local_form_self` |

The generator uses rates `(1+ωᵢ(x))/2` forward and `(1-ωᵢ(x-eᵢ))/2` backward, exactly as in `quenched.generator`. `arrowCurl` is the positive-edge sum of `ωₑ(g(x)+g(y))∇ₑf`. The inner product is the unnormalized finite `ℓ²` sum, and the weak form has the same overall factor `2` as the paper.

`heightOmega` uses
`ω₁(z)=h(z)-h(z-e₂)` and `ω₂(z)=h(z-e₁)-h(z)`, exactly paper equation `height`. The `stream_identity` hypothesis says these values are `1` or `-1` at every vertex and coordinate. Thus a periodic integer one-Lipschitz height is a special case; the algebraic proof also permits real-valued heights.

## Axiom audit

`axiom-audit.log` records a fresh `#print axioms` run on the exact frozen source for ten key declarations. Every one reports only:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` and no custom assumption. `compile.log` is the corresponding final compiler output.

## Fidelity notes and remaining gaps

* **`ZMod 0` caveat.** In Lean, `ZMod 0` is `ℤ`, not a finite one-element torus. Finite sums therefore require `[NeZero n]`. This is a formalization prerequisite, not an added hypothesis of the paper's nonempty tori.
* **Affine coordinate convention.** The source writes `ℓξ(x)=ξ·x` immediately after its torus formulas and identifies `Dℓξ` with `Rξ`. A nonconstant real affine coordinate is not globally periodic, hence is not literally a function on `(ZMod n)²`. The periodic stream identities proved here do not need `ℓξ`. For a faithful next layer, state the affine identity on `ℤ²`/the universal cover, or treat `Rξ` as a separate algebraic macroscopic datum. This run does not claim that false global-torus interpretation.
* **Boundary domains.** The paper's additional finite-plaquette-domain assertions with test functions vanishing on the vertex boundary are not proved here. The torus case, including all boundary cancellation, is proved.
* **No analytic/probabilistic inputs.** The square-ice Gibbs measure, infinite-volume limit, height variance theorem, environment process, Green–Kubo resolvent analysis, spin decomposition, finite-cell contraction, comparison scheme, and Tauberian passage are outside this module and remain unformalized here. Nothing in this file assumes or discharges them.
* **Main theorem.** The target two-sided bounds for `λ²D(λ)` and `E|X_t|²` are not proved by this dependency layer and are not claimed.

## Source checks

The direct substitution check gives
`rawFaceGradient g ⋅ K₀(rawFaceGradient f) = jacobian g f`.
After scaling each gradient by `faceScale = 1/√2`, the identity `2 * faceScale² = 1` yields exactly the paper's factor in `face.Jacobian`; no missing factor or sign mismatch was found in the checked stream formulas.
