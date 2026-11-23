# Full-plane quenched walk: m5 handoff

## Deliverable and scope

`FullPlaneWalk.lean` is a self-contained Lean 4.33.1 module in namespace
`SquareIce.FullPlaneWalk`. It uses the **actual** `SquareIce.Environment`,
`InfiniteVolume.Lattice`, arrows and translations, not a replacement environment
or a theorem interface. It compiles without `sorry`, `admit`, custom axioms or
`unsafe` declarations. The checked build is recorded in `build.log`.

This is a quenched, fixed-environment result. It is not yet the whole
infinite-time process or the main theorem and must not replace the finite-torus
proofs globally.

## Proved content

1. `currentForwardRate`, `currentBackwardRate`, `currentRate` are literally
   `(1+ωᵢ(x))/2` and `(1-ωᵢ(x-eᵢ))/2`. They take values 0 or 1.
   `currentRate_sum` proves total rate 2 from `Environment.ice` at every vertex.
   `currentRate_translate` identifies these with the local rates on `τ_x ω`.
2. `choicePMF`, `nextChoiceKernel`, `skeletonLaw` construct the outgoing-choice
   law by Mathlib's Ionescu–Tulcea theorem. `skeletonLaw_map_frestrictLe` gives
   every finite prefix marginal as the iterated `partialTraj` kernel;
   `nextChoiceKernel_apply` gives its conditional outgoing-rate law;
   `skeleton_renewal` gives finite-kernel composition. `skeletonLaw_map_zero`
   identifies the first-choice distribution.
3. `walkState`, `environmentSeen`, `displacement` are the deterministic path,
   `τ_{X_k}ω`, and displacement. Displacement is a sum of actual unit jumps.
4. `environmentGenerator_eq_paper` checks the real generator against the
   forward/backward expression in Nguyen's `eq:def.G` (with the rates from
   `eq:quenched.generator`). `skeleton_mean_step` proves uniformization
   `E_skeleton F = F + 𝒢F/2`.
5. `oneStepEnvironmentLaw` is the actual pushforward of `skeletonLaw`.
   `integral_oneStepEnvironmentLaw` expands it into the four outgoing rates;
   `integral_oneStepEnvironmentLaw_eq_generator` proves
   `∫F dP_one = F(τ_xω) + 𝒢F(τ_xω)/2` for measurable real `F`.
6. `jointClockSkeletonLaw` is an independent rate-two Poisson clock and the
   quenched skeleton. `timeEnvironmentLaw`, `timePositionLaw`,
   `timeDisplacementLaw` are its time-`t` pushforwards.
   `integral_timeEnvironmentLaw` and `integral_timeDisplacementLaw` prove exact
   Poisson-factorized integrals for integrable Banach-valued observables;
   `integrable_bounded_timeEnvironmentLaw` supplies the bounded-observable case.
   `clock_renewal` is the actual Poisson additivity statement.
7. For any `m` and nonnegative durations `d : Fin m → ℝ`, `finitePathLaw` is the
   joint position/seen-environment law at cumulative observation times.
   `finiteDisplacementLaw` comes from the same clock/skeleton sample;
   `finitePathLaw_map_displacement` proves the projection identity.
   `finitePathDisplacement_eq_sum` computes each coordinate as a skeleton
   prefix. No independent-increments assertion is made.
8. `integral_sqNorm_timeDisplacementLaw` is the exact second-moment Poisson
   mixture and `quenched_sqNorm_le` proves, for every `ω`, start and `t ≥ 0`,
   `∫ sqNorm(z) dtimeDisplacementLaw ≤ (2*t)^2 + 2*t`.

## Exact hypotheses and limitations

- Quenched statements assume only a fixed `Environment`, an arbitrary lattice
  start and (where applicable) `0 ≤ t` / nonnegative duration vectors.
- One-step integral formulas assume `Measurable F`; Poisson expansion formulas
  assume the observable is integrable against the explicitly constructed time
  law. The bounded helper assumes strong measurability and a global norm bound.
- `sqNorm` is squared Euclidean displacement on `ℤ × ℤ`, with the existing
  `euclideanEmbed_norm_sq` bridge if needed.
- No full-plane zero-slope Gibbs law `π` is constructed or assumed. No annealed
  expectation is defined here.
- No measurability in `ω` of the kernels is claimed, so no measurability
  obstruction is hidden before integrating over an environment law.
- No theorem says that the seen-environment or spatial increments are stationary.
  Indeed, doing so requires an environment probability law and an invariance
  argument that are outside this file.
- The module does not construct a single càdlàg process on `[0,∞)`, does not
  prove the Markov semigroup equals the `StationaryModel.G` semigroup, and does
  not identify its Laplace transform with a resolvent. The one-step identity is
  the skeleton uniformization identity only.
- No quantitative superdiffusive time bound, Green–Kubo variance limit, or main
  theorem is claimed. The only time bound is the elementary Poisson second
  upper bound above.

## Build and audit (run from this member directory)

```bash
cd .ultramath/smwq2pgcv/m5
mkdir -p .scratch
export TMPDIR="$PWD/.scratch"
export LEAN_PATH="$PWD/../../../../repo/.lake/build/lib/lean:$LEAN_PATH"
lean -o FullPlaneWalk.olean FullPlaneWalk.lean > build.log 2>&1
cat build.log
```

`lean --version` reports 4.33.1. The completed build includes eleven `#print
axioms` checks: `currentRate_sum`, `skeletonLaw_map_frestrictLe`,
`skeletonLaw_map_zero`, `skeleton_mean_step`,
`integral_oneStepEnvironmentLaw`,
`integral_oneStepEnvironmentLaw_eq_generator`, `integral_timeEnvironmentLaw`,
`clock_renewal`, `finitePathLaw_map_displacement`, `quenched_sqNorm_le`, and
`integral_sqNorm_timeDisplacementLaw`. Every successful audit lists only
`propext`, `Classical.choice`, and `Quot.sound`; none lists `sorryAx` or a custom
axiom. Earlier failed elaboration logs were overwritten and are not build
certificates.

For coordinator integration, the intended module location is
`SquareIce/Probability/FullPlaneWalk.lean`; rebuild it there against the current
coordinator tree and audit again before changing global module counts. This
handoff does not edit coordinator-owned source or the umbrella module.

## Sources, authorship and licensing

Mathematical normalization: Nguyen, attached
`attachments/autoformalise-the-lean-code-rnuv/main.tex`, especially
`eq:quenched.generator`, `eq:def.G`, and the total-rate-two/Poisson discussion.

Code by m5 in this run, with the Ionescu–Tulcea setup and several
 clock-subordination/integral proof patterns adapted from the pre-existing
project module `SquareIce/Probability/TorusWalk.lean`. The full-plane rates,
translation identities, environment law and new proofs were checked against
`SquareIce.InfiniteVolume.Basic/LocalOperators` and `SquareIce.Height`.
Pre-existing project and Mathlib sources were read/imported but not modified.

The imported `PoissonClock.lean` header attributes its Poisson formulas to
`Lattice-Probability` commit
`0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0, copyright 2026 Ahmed
Bou-Rabee). Mathlib's Ionescu–Tulcea source carries its own Apache-2.0 notice.
No LICENSE/COPYING file was found in the coordinator repository scan. No new
license grant or relicensing is asserted here; the coordinator must apply the
project's licensing policy and preserve the upstream notices on integration.
