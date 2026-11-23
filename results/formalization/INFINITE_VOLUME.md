# Infinite-volume stationary local observables

Compiling Lean 4.33.1 modules for direction (4). The source files
`SquareIce/Height.lean` and `SquareIce/Analysis/FiniteResolvent.lean` are exact
copies of the reviewed coordinator-owned components, used only so this member's
modules compile standalone. New work is under `SquareIce/InfiniteVolume/`.

## Constructed

- `Basic.lean`: the arrow-induced cylinder sigma-algebra on actual full-plane
  `SquareIce.Environment`; bounded cylinder observables; complete complex
  `L²`; isometric translations and bounded multiplication; expectation and
  translation change of variables.
- `LocalOperators.lean`: actual forward/backward rates and jump operators
  `B`, `C`, bounded `G`, local `phi`, conservation, `G_one`, drift on constants,
  `mean_B_sub_C_correlation` (translation compensation / `eq:G.first.mean`),
  `expectation_G` (stationarity by the ice-rule divergence), `mass_two`, and
  reversal-conditional `expectation_phi`.
- `Auxiliary.lean`: an independent product `π ⊗ ν`, explicit auxiliary-variable
  type and measure, isometric arrow-only inclusion, and invariance of that
  subspace under enlarged translations and the actual enlarged `G`.
- `GreenKubo.lean`: the positive-mass local-observable Green--Kubo identity
  using the reviewed finite-coordinate resolvent theorem, which in fact accepts
  any complete Banach `E`.

No height function is asserted to be an element of stationary `L²`; the drift
and rates are built solely from bounded arrow observables. `B` and `C` are
actual positive and backward jump operators, not merely their difference.

## Exact residual hypotheses

`StationaryModel` consists of a probability measure `π` on full-plane ice
environments and `MeasurePreserving (translate z) π π` for every lattice `z`.
This is a real dependency: **the full-plane square-ice Gibbs law is not
constructed here**. Arrow-reversal centering additionally takes explicit
`MeasurePreserving reverse π π`.

`greenKubo_stationary_fullPlane` additionally assumes
`0 < lambda` and

```lean
IsUnit (algebraMap ℂ (D.H →L[ℂ] D.H) (lambda : ℂ) - D.G)
```

The infinite-volume contraction semigroup, this resolvent invertibility, the
quenched characteristic-function identification, and the main moment theorem
are not claimed here. Auxiliary randomness is independent `π ⊗ ν`; no extra
sign variables are sampled.

## Build and audit

From this member directory:

```bash
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/Height.olean SquareIce/Height.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/Analysis/FiniteResolvent.olean SquareIce/Analysis/FiniteResolvent.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/InfiniteVolume/Basic.olean SquareIce/InfiniteVolume/Basic.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/InfiniteVolume/LocalOperators.olean SquareIce/InfiniteVolume/LocalOperators.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/InfiniteVolume/Auxiliary.olean SquareIce/InfiniteVolume/Auxiliary.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean -o SquareIce/InfiniteVolume/GreenKubo.olean SquareIce/InfiniteVolume/GreenKubo.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Audit.lean
```

The completed build has no warnings or `sorry`. `Audit.lean` prints the axiom
dependencies of six main results: only `propext`, `Classical.choice`, and
`Quot.sound` appear.
