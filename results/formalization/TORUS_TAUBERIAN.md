# Finite-torus Tauberian inputs for the constructed walk

`TorusTauberian.lean` is a finite-volume development for the actual
`SquareIce.TorusWalk` Ionescu–Tulcea/Poisson path law. It does not assume a main
displacement bound, monotonicity, an external stationary law, or an
infinite-volume limit.

## The moment, with its exact type

For `start : Vertex n` and `t : ℝ`, put `timeCut t = max t 0`. The quenched
moment is

```
quenchedSecondMoment n ω start t =
  ∫ z : ℤ × ℤ, sqNorm z
    ∂timeDisplacementLaw n ω start (timeCut t) (timeCut_nonneg t).
```

Uniform environment weights then define

```
annealedSecondMoment n start t =
  ∑ ω : IceEnvironment n, (uniformData n).mass ω *
    quenchedSecondMoment n ω start t.
```

For nonnegative time this is literally the annealed second moment of the
constructed integer displacement, mapped to `ℝ` by `sqNorm`. The `max t 0`
extension only fixes the negative-time domain and makes the analysis continuous.

## Unconditional results

The file proves, with no probabilistic hypotheses:

* nonnegativity, `annealedSecondMoment_zero`, and the exact rate-two bound
  `annealedSecondMoment_le_of_nonneg`:
  `N(t) ≤ 4*t^2 + 2*t` for `0 ≤ t`;
* `continuous_annealedSecondMoment`. The proof expands each quenched moment as
  its genuine Poisson mixture and uses the compact-uniform summable majorant
  `exp (2*U) * k^2 * rateTwoPoissonWeight U k`;
* `intervalIntegrable_annealedSecondMoment`, on every finite interval;
* `integrableOn_exp_mul_annealedSecondMoment` for every `lambda > 0`, on `Ioi 0`,
  using the polynomial bound and exponential domination, not an asymptotic
  displacement estimate;
* `incrementPoissonLaw_map_totalCount`: by induction using the repository's
  `clock_renewal`, the sum of all independent cylinder clocks has exactly the
  one-clock law at the sum of their durations;
* `map_finiteJointLaw_last` and `annealedCylinderEndpointMoment_eq`: every
  cylinder endpoint has the original one-time law/second moment;
* `map_finiteJointLaw_zero` and `annealedCylinderIncrementMoment_zero`: the
  initial increment needs no stationarity input either;
* exact telescoping `sum_incrementOfPath`, the integer-coordinate Cauchy
  estimate `sqNorm_sum_le_card`, and cylinder integrability from the Poisson
  coordinate second moments. Consequently `quenchedCylinderEndpointMoment_le`
  proves the actual integrated path inequality before stationarity is used.

## Requirement discharged later (2026-11-21)

`SquareIce/Probability/{IncrementStationarity,DelayedMoments,CylinderStationarity}.lean`
now proves `SquareIce.TorusWalk.prove_CylinderPositiveIncrementStationarity` for
all finite nonempty tori and fixed torus starts. Consequently the finite-torus
step and block inequalities no longer need a stationarity hypothesis. The
following historical notes describe the earlier conditional interface. This is
not a full-plane Tauberian or asymptotic theorem; actual small-mass Laplace
bounds and a full-plane process transfer are still missing.

## Earlier conditional interface: the formerly remaining assumption

`CylinderPositiveIncrementStationarity n start` says exactly that for every
cylinder duration vector `d : Fin (m+1) → ℝ` with all `0 ≤ d j`, and every
strictly positive coordinate `j ≠ 0`,

```
annealedCylinderIncrementMoment n start d hd j =
  annealedSecondMoment n start (d j).
```

Here the left side is the normalized uniform-environment expectation, under
the genuine `finiteJointLaw n ω start d hd`, of

```
sqNorm (incrementOfPath (finitePathDisplacement n start q) j).
```

This is precisely the unresolved Markov/environment-process increment
identity. It is an explicit hypothesis of the final theorems, not an axiom or
an opaque model substitution. Zeroth increments and all cylinder endpoint
marginals are already proved. No monotonicity assumption enters.

## Conditional Tauberian inequalities

Under only that positive-increment identity, the file proves
`annealedSecondMoment_step_of_positive_increment_stationarity`: for
`0 ≤ s ≤ t`,

```
N(t) ≤ 2*N(s) + 2*N(t-s),
```

and `annealedSecondMoment_block_of_positive_increment_stationarity`: for
natural `m` and nonnegative `t,s`,

```
N(m*t+s) ≤ 2*m^2*N(t) + 2*N(s).
```

The proof is one integrated Cauchy estimate on the actual cylinder increments,
not an iterated application of the two-time estimate. The combined package is
`tauberian_inputs_of_positive_increment_stationarity`.

## Verification and scope

From `.ultramath/smwpywmtt/m1`:

```bash
export LEAN_PATH="$PWD/../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o TorusTauberian.olean TorusTauberian.lean
export LEAN_PATH="$PWD:$LEAN_PATH"
lean TorusTauberianAudit.lean
```

`TorusTauberianAudit.out` checks all key declarations. Each uses only Lean's
standard `propext`, `Classical.choice`, and `Quot.sound`. There is no `sorry`,
`admit`, custom axiom, or custom opaque constant. These are finite-torus
results only; they imply no Gibbs-limit, infinite-volume, Green–Kubo
asymptotic, or main-theorem displacement claim.
