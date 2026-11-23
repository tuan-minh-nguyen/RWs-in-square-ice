# Finite-torus quenched Poisson-subordinated square-ice walk

`TorusWalk.lean` compiles under Lean 4.33.1, imports the reviewed
`SquareIce.Environment.Finite` and `SquareIce.Probability.PoissonClock`, and
contains no `sorry` or custom axioms.

## Construction

For a fixed `n` with `[NeZero n]` and fixed quenched `ω : IceEnvironment n`,
a `Choice` is a pair `(i,b)` selecting `+e_i` or `-e_i`. `currentRate` is the
actual paper forward/backward rate, with no symmetrization. The identity
`currentRate_sum` proves total rate two and `choiceWeight_sum` proves that
rates divided by two form a PMF.

`nextChoiceKernel` evaluates these outgoing rates at the vertex reached from
earlier choices. `skeletonLaw` is the resulting Ionescu--Tulcea probability
measure on infinite choice sequences. `walkState` folds the choices into a
torus position and a separate integer displacement. Hence every realization,
not just almost every realization, is a nearest-neighbour path:
`isUnitStepPath_displacement`, `displacement_eq_sum`, and
`displacement_add`.

`quenchedGenerator_eq_paper` identifies the forward/backward generator, and
`skeleton_mean_step` proves

```
sum_c (rate(c)/2) * f(x+jump(c)) = f x + quenchedGenerator(f,x)/2.
```

The time-`t` law samples an independent Poisson(`2t`) variable `N` and a
skeleton sequence, then returns the state/displacement after exactly `N`
choices (`jointClockSkeletonLaw`, `timeStateLaw`, `timeDisplacementLaw`).
These are probability instances. `clock_renewal` proves the exact Poisson
convolution law, while `skeleton_renewal` gives Markov composition of finite
partial trajectories.

For arbitrary ordered finite time tuples, `incrementPoissonLaw` uses
independent Poisson increments for the successive durations, `countThrough`
forms their cumulative sums, and `finiteDisplacementLaw` is the corresponding
joint displacement law at `elapsedTime d`. It is also a proved probability
measure. `finitePathDisplacement_eq_sum` identifies each coordinate with its
exact sequence of skeleton jumps.

## Integral results

For every integrable Banach-valued observable `F`,
`integral_timeDisplacementLaw` proves

```
E_omega[F(X_t)] = tsum_k rateTwoPoissonWeight(t,k) • E_omega[F(Y_k)].
```

The proof uses the actual product law, Fubini, and Mathlib's Poisson integral,
not an abstract clock interface. Integrability of squared displacement follows
from the pointwise nearest-neighbour bound and the rate-two second moment.
Consequently `integral_sqNorm_timeDisplacementLaw` gives the exact mixture
formula and `quenched_sqNorm_le` proves

```
integral_z sqNorm(z) under timeDisplacementLaw <= (2*t)^2 + 2*t
```

with constants `(2*t)^2 + 2*t = 4*t^2 + 2*t`.

## Verification

From this directory:

```bash
ROOT=$(git rev-parse --show-toplevel)
export LEAN_PATH="$ROOT/.lake/build/lib/lean:$LEAN_PATH"
lean -o TorusWalk.olean TorusWalk.lean
lean Audit.lean
```

The source is 515 lines. `rg 'sorry|admit|axiom|TODO|FIXME' TorusWalk.lean`
returns no matches. The audit of the main declarations prints only the standard
Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Residual scope

This is a finite-torus construction for a **fixed quenched environment**. It
does not assert the infinite-volume result, annealed Tonelli step, quenched
invariance principle, semigroup/Laplace identification, or a càdlàg path-space
law. Arbitrary finite-dimensional joint laws are constructed, but consistency
under dropping/merging time coordinates is not packaged as a formal projective
family; their relation to the infinite-volume Gibbs environment remains open.
