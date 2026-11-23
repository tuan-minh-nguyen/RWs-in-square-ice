# Finite-state/bounded-operator Green–Kubo bridge

## Deliverables

- `FiniteResolvent.lean` — self-contained, new Lean code (no upstream port and no external source files).
- `Audit.lean` — imports the compiled module and prints the axioms of the main declarations.
- `build/audit.txt` — output from that audit on Lean 4.33.1 with the installed Mathlib.

The central theorems are:

- `FiniteGreenKubo.hasDerivAt_deriv_ringInverse`
- `FiniteGreenKubo.hasDerivAt_deriv_tiltCharacteristic`
- `FiniteGreenKubo.neg_deriv_deriv_markov_characteristic`
- `FiniteGreenKubo.greenKubo_finite_coordinates`
- `FiniteGreenKubo.greenKubo_finite_coordinates_real`

## Mathematical scope and normalization

For a bounded operator `G` on a Banach space, put
`M(p) = algebraMap λ - G(p)` and `R(p) = Ring.inverse (M(p))`.
The code proves, using Mathlib's `hasFDerivAt_ringInverse` and openness of units,
the actual derivative formula

```
R'' = 2 R v R v R - R w R,
```

where `v` is the pointwise first derivative of `M` and `w = v'(0)`.
For a coordinate tilt

```
G(t) = G + (exp(i t) - 1) • B + (exp(-i t) - 1) • C,
```

it proves `G'(0) = i • (B - C)` and `G''(0) = -B - C`.  The signs therefore agree with the paper's resolvent expansion for `M = λ - G(t)`.

The common `multiCharacteristic` is exactly the operator expression
`μ ((λ - G(p))⁻¹ 1)`, through `operatorExpectation μ 1`.  Its coordinate derivatives use `deriv (deriv ...)` of this same function along `Function.update 0 i t`; these are not names for assumed derivatives.

For real `lambda > 0`, `greenKubo_finite_coordinates_real` concludes

```
(lambda : ℂ)^2 * Σ i, (-second_coordinate_derivative i)
  = 2 + 2 * Σ i, corr (phi i) ((λ - G)⁻¹ (phi i)).
```

This is the exact coefficient and inverse-power normalization in `main.tex`, `eq:Green.Kubo`.  The hypotheses have the following meanings:

- `hu`: the base resolvent is a unit. `isUnit_algebraMap_sub_of_bijective` supplies it from a bijective bounded resolvent, as obtained from a contraction-semigroup argument.
- `hG : G 1 = 0`: conservation.
- `hstat : μ ∘ G = 0`: stationarity, without reversibility.
- `hdrift : (B i - C i) 1 = phi i`: the local drift.
- `hmean : μ ((B i - C i) v) = corr (phi i) v`: the environment/translation identity `eq:G.first.mean`.
- `hmass : Σ i, μ ((B i + C i) 1) = 2`: total instantaneous second-moment mass/total rate normalization.

The code derives both `R 1 = λ⁻¹ • 1` and `μ (R v) = λ⁻¹ μ v` from these data; neither is an extra assumption. `hmean` is deliberately explicit: stationarity of an arbitrary finite-state additive functional does **not** by itself imply the paper's forward/backward drift identity.

`corr` is complex bilinear. For the paper's real `Phi` on complexified real `L²(π)`, this is the bilinear pairing whose real value agrees with the usual sesquilinear Hilbert inner product.

## Nonvacuity test

`FlatWalkExample.flatWalk_greenKubo` instantiates the theorem on the one-state space `ℂ`. In each of two coordinates the positive and negative jumps have rate `1/2`, so the total rate is `2`, drift and corrector vanish, and the theorem returns `lambda^2 D = 2`. This is a genuine executable instantiation, not a consistency argument by choosing vacuous mass assumptions.

## What is not claimed

This module proves the bounded/finite-dimensional resolvent-Hessian and Markov-algebra part. It does **not** construct the square-ice environment, translations, `G`, `B`, `C`, or their stationary measure; it does not prove their `hmean` identity. It also does not identify the operator characteristic with the time-integrated probabilistic characteristic function: the semigroup identity, Jensen contraction estimate, jump-clock second moment, and differentiation under the Laplace integral remain interfaces to the relevant specialist developments. The `IsUnit` hypothesis can be discharged by a separate contraction-semigroup/bijectivity proof, but that proof is not reproduced here.

Accordingly this is not a proof of `thm:main`, of either `D(lambda)` asymptotic bound, or of the pointwise time bounds. No main-theorem hypothesis is assumed as a conclusion here, and no external analytic fact is hidden behind a named second derivative.

## Verification and axioms

Run from this directory:

```sh
lean FiniteResolvent.lean
mkdir -p build
lean -o build/FiniteResolvent.olean FiniteResolvent.lean
LEAN_PATH="$PWD/build:$LEAN_PATH" lean Audit.lean
```

The source compiles without warnings. `rg` finds no `sorry`, `admit`, `axiom`, or `unsafe` declarations. The printed axiom dependencies for all six audited declarations are exactly the standard logical axioms:

```
propext, Classical.choice, Quot.sound
```
