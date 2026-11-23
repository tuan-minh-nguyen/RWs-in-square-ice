# Finite-torus Poisson/semigroup instantiation

Lean 4.33.1 modules, all proved without `sorry`, `admit`, or custom axioms.
The reviewed root files `Environment/Finite.lean`, `Analysis/OperatorSemigroup.lean`,
`Analysis/OperatorBounds.lean`, and `Probability/PoissonClock.lean` are used.
The root working tree was not modified.

## Modules

* `FinitePoisson.lean`: generic rate-two Poisson subordination
  `sum_n P(N_t=n) Q^n = exp(2t(Q-I))`; contraction; actual four-jump torus
  kernel `Q_p`; exact paper tilted generator; one-step normalized energy
  contraction; semigroup contraction bundled for `GreenKuboBridge`.
* `FinitePaths.lean`: explicit length-k paths `Fin k -> Jump`, with path-dependent
  product masses and phases, final environment, and universal-cover integer
  displacement. Proves mass normalization, renewal `pathCharacteristic = Q_p^k`,
  phase = total-displacement phase, and the time-t Poisson/path identity.
* `FiniteMoments.lean`: actual quenched path second moment and the bound
  `(2t)^2+2t`, plus zero-tilt normalization.
* `FiniteLaplace.lean`: Markov preservation of one; positive-mass Laplace/path
  integral identification and both resolvent inverse identities, using the
  constructed contraction bundle rather than an assumed premise.

The Hilbert norm is counting-space Euclidean. `probabilityEnergy` retains the
uniform probability normalization `1/card(IceEnvironment n)` explicitly.

## Scope and residual work

This is an actual **finite-torus** construction for every positive `n` (`NeZero n`),
not an infinite-volume theorem. It does not construct a Borel law on cadlag path
space: instead, it constructs all finite skeleton trajectory laws and their exact
Poisson mixture, which is sufficient for the displayed semigroup/Laplace identities.
Differentiation under the frozen-mass time integral is **not** claimed or proved.
The quenched second-moment bound needed for its dominated-convergence input is
constructed here. Infinite-volume extension, annealing over the torus measure,
and the second-derivative interchange remain separate steps.

## Verification

From this directory, with `R` denoting the repository root:

```sh
export LEAN_PATH="$R/.lake/build/lib/lean:$LEAN_PATH"
lean -o FinitePoisson.olean FinitePoisson.lean
export LEAN_PATH=".:$LEAN_PATH"
lean -o FinitePaths.olean FinitePaths.lean
lean -o FiniteMoments.olean FiniteMoments.lean
lean FiniteLaplace.lean
```
