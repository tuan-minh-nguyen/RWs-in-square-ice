# Full-plane Dirichlet energy and bounded dissipative resolvent

## Result

`DirichletEnergy.lean` proves the Dirichlet energy identity and the positive-mass dissipative resolvent theory for the **actual** operator `D.G`, where `D : SquareIce.InfiniteVolume.StationaryModel` and `D.H = Lp ℂ 2 D.π`. There are no new structures standing in for the full-plane generator and no hypotheses beyond the already supplied `StationaryModel` and vectors in its Hilbert space.

Define

```lean
D.dirichletEnergy v =
  (1 / 4 : ℝ) * ∑ i : Axis,
    (‖D.translateL (step i) v - v‖ ^ 2 +
     ‖D.translateL (-step i) v - v‖ ^ 2)
```

This is exactly the normalization of `eq:S.energy` in `main.tex`.

### Proved declarations

* `re_inner_axisSymmetric`: for every lattice vector `z`,

  ```lean
  re ⟪D.translateL z v + D.translateL (-z) v - (2 : ℂ) • v, v⟫_ℂ =
    -(1 / 2 : ℝ) * (‖D.translateL z v - v‖ ^ 2 +
      ‖D.translateL (-z) v - v‖ ^ 2)
  ```

* `re_inner_explicitSymmetric`, `re_inner_symmetricPart`, and `nonpositive_symmetricPart`:

  ```lean
  re ⟪D.explicitSymmetric v, v⟫_ℂ = -D.dirichletEnergy v
  re ⟪D.symmetricPart v, v⟫_ℂ = -D.dirichletEnergy v
  re ⟪D.symmetricPart v, v⟫_ℂ ≤ 0
  ```

  Thus the paper's `eq:S.energy` is proved for the genuine nearest-neighbor symmetric generator.

* `dissipativeSkewPair`: an instance of the existing proved `Analysis.DissipativeSkewPair` whose `S` and `A` are definitionally `D.symmetricPart` and `D.skewPart`. `dissipativeSkewPair_generator` identifies its generator with `D.G`.

* `re_inner_G` and `nonpositive_G`: skew-adjointness removes the skew part from the real quadratic form, giving

  ```lean
  re ⟪D.G v, v⟫_ℂ = -D.dirichletEnergy v
  re ⟪D.G v, v⟫_ℂ ≤ 0
  ```

* `lambda_sub_G_bijective`: for every real `lambda > 0`, the bounded operator

  ```lean
  (lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G
  ```

  is bijective on the real full-plane Hilbert space `D.H`. This is obtained by applying the already proved coercive/Lax–Milgram theorem to the actual pair `(D.symmetricPart, D.skewPart)`, not to a replacement generator.

* `resolventEquiv`: a continuous linear equivalence whose value on `f` is the solution of the resolvent equation. `resolventEquiv_spec` proves

  ```lean
  ((lambda : ℂ) • ContinuousLinearMap.id ℂ D.H - D.G)
    (D.resolventEquiv hlambda f) = f
  ```

* `re_inner_resolvent_equation`: for **any** solution `u` of
  `(lambda : ℂ) • u - D.G u = f`, with real `lambda`,

  ```lean
  re ⟪f, u⟫_ℂ = lambda * ‖u‖ ^ 2 + D.dirichletEnergy u
  ```

  This is `eq:resolvent.energy`; it does not assume invertibility. `re_inner_resolventEquiv` specializes it to the bounded solution constructed above.

* `resolventEquiv_norm_le` and `dirichletEnergy_resolventEquiv_le`:

  ```lean
  ‖D.resolventEquiv hlambda f‖ ≤ lambda⁻¹ * ‖f‖
  D.dirichletEnergy (D.resolventEquiv hlambda f) ≤ lambda⁻¹ * ‖f‖ ^ 2
  ```

## Proof mechanism

Translation unitarity gives `‖D.translateL z v‖ = ‖v‖`. The identity `norm_sub_sq` therefore expands each nearest-neighbor difference square into a mass term and an inner product. Summing the two directions proves `re_inner_axisSymmetric`; multiplying by `1/2` and summing over the two axes proves the exact Dirichlet formula. The imported skew-adjoint identity gives `re ⟪D.skewPart v, v⟫ = 0`, so `G` has the same real quadratic form. Coercivity supplies the bounded inverse. Finally, the exact resolvent identity, nonnegativity of the energy, and `re_inner_le_norm` give the two quantitative bounds.

## Verification

Run from `.ultramath/smwq7ag31/m4/`:

```bash
ROOT=$(realpath ../../../../repo)
export LEAN_PATH="$PWD:$ROOT/.lake/build/lib/lean:$LEAN_PATH"
lean -o DirichletEnergy.olean DirichletEnergy.lean
lean Audit.lean
```

`build-final.log` records the successful substantive build (exit 0, no output). `axioms.log` records the successful audit of 14 central declarations. Every one reports exactly the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no `sorry`, `admit`, or custom axioms.

The module imports only existing project/mathlib sources. In particular, the abstract coercive machinery is the existing `SquareIce/Analysis/DissipativeSkewOperator.lean`; its header supplies its provenance (`nitromannitol/Lattice-Probability`, commit `0b6994229ccf31047ae7b654ecbec59496594700`) and Apache-2.0 licence. No external code was copied into this contribution.

## Precisely remaining inputs

This completes the actual dissipative/resolvent-energy input, **not** the main theorem or the probabilistic Green–Kubo bridge.

1. A `StationaryModel` is supplied as the context, just as in `InfiniteVolume/Dissipative.lean`; this module does not independently construct the physical infinite-volume stationary square-ice law.
2. The resolvent here is constructed coercively. It still has to be identified with the outgoing-walk semigroup/Poisson exponential and its Laplace integral to obtain the paper's probabilistic resolvent representation.
3. To prove `thm:Green.Kubo`, one must still connect the actual local drift `Phi_xi` (including its mean-zero statement) and the tilted-generator second derivatives to this resolvent and derive the displayed trace formula. None of those identities is claimed here.
4. Continuous-time displacement asymptotics, cell/effective-response comparisons, and all component/FKG inputs remain untouched.
