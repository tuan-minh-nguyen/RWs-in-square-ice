# Full-plane outgoing Poisson/semigroup bridge

## Result

`FullPlanePoissonResolvent.lean` proves new all-order and continuous-time
statements for the **actual** outgoing Ionescu--Tulcea walk and the **actual**
bounded full-plane generator, for an arbitrary supplied
`InfiniteVolume.StationaryModel`.

Let
\[
 T_0=I+\tfrac12G,\qquad
 (UF)(\omega)=\sum_c\frac{r_{\omega,0}(c)}2F(\tau_{\delta(c)}\omega).
\]
The scalar kernel is defined on `BoundedObservable`, a structure requiring
only a genuinely measurable complex representative and a uniform bound. In
particular, auxiliary steps do not require cylinder functions.

The main verified conclusions are:

* `skeletonObservable_eq_observableIterate`: for every bounded measurable `F`,
  starting environment `ω`, start vertex `x`, and `k : ℕ`,
  \[
  \int F(\tau_{X_k}\omega)\,d\mathsf{skeletonLaw}(\omega,x)
    =(U^kF)(\tau_x\omega).
  \]
  This is all-order, not merely the existing one-step result.
* `outgoingT0_toL2` and `outgoingT0_pow_toL2`: on the complete complex
  `L²(D.π)` Hilbert space, `D.outgoingT0` is definitionally `I + G/2`, and its
  powers on bounded observables are exactly the scalar iterates `U^k`.
* `outgoingT0_pow_eq_skeletonObservable` and
  `annealed_skeletonObservable_eq_expectation`: the all-order identification
  holds almost everywhere and after taking the annealed expectation at the
  origin.
* `uniformizedGenerator_outgoingT0`: `2(T0-I) = G` exactly.
* `poissonOrbit_outgoingT0_eq_operatorSemigroup`:
  \[
  \sum_{k\ge0}e^{-2t}(2t)^k/k!\;T_0^k v=\exp(tG)v,
  \]
  proved from the bounded-operator power series, without a contraction
  assumption.
* `annealed_timeEnvironmentLaw_eq_poisson_expectation_pow`: the actual
  continuous-time environment-law expectation is exactly the Poisson series of
  `D.expectation (T0^k F)`.
* `annealed_timeEnvironmentLaw_eq_expectation_operatorSemigroup`: therefore
  for `t ≥ 0`,
  \[
  \int_\Omega\int F(\eta)\,d\mathsf{timeEnvironmentLaw}(\omega,0,t)\,d\pi
    =\mathbb E_\pi[\exp(tG)F].
  \]

## Mathematical proof structure

The all-order scalar identity conditions on the last outgoing choice. After
fixing the `Iic a` prefix, the trajectory law factors as
`μ.map (frestrictLe a) ⊗ₘ nextChoiceKernel a` by the proved
Ionescu--Tulcea compatibility theorem. The final-choice integral is exactly
`U`. Induction identifies every skeleton expectation with an iterate of `U`.

The complex choice-rate sum gives `U F = F + complexEnvironmentGenerator F / 2`.
The existing almost-everywhere formula for the actual `D.G` identifies the
corresponding `L²` operator with `T0`. Iteration then transports the scalar
identity to operator powers.

For continuous time, the previously constructed Poisson expansion reduces the
time law to skeleton expectations. The new joint measurability proof and the
proved measurable `skeletonKernel` make each skeleton expectation measurable
in `ω`. Since the observable bound is preserved by `U`, the nonnegative rate-two
weights dominate both the scalar integrals and the `L²` norms. Hence
`integral_tsum_of_summable_integral_norm` and `ContinuousLinearMap.map_tsum`
justify the two series interchanges; neither interchange is assumed.

## Exact verification

From this directory run:

```sh
ROOT=$(realpath ../../..)
export LEAN_PATH="$PWD:$ROOT/.lake/build/lib/lean:$LEAN_PATH"
lean -o FullPlanePoissonResolvent.olean FullPlanePoissonResolvent.lean 2>&1 | tee build-final.log
```

`build-final.log` is the successful Lean 4.33.1 output. The only diagnostics
are linter/deprecation warnings. The source contains no `sorry`, `admit`, or
custom `axiom`. Its twelve `#print axioms` reports, included in that log, show
only `propext`, `Classical.choice`, and `Quot.sound` for every audited main
result. `FullPlanePoissonResolvent.olean` is the produced substantive module.

No third-party source was added. All external mathematical dependencies are
pre-existing project/Mathlib imports and retain their existing notices.

## Precisely unproved here

* The stationary full-plane Gibbs law remains the `StationaryModel` input;
  no existence or torus-limit uniqueness result is supplied.
* This is not a global `T0`-contraction or `BoundedContractionGenerator`
  claim. The series interchanges use the stronger uniform bounds available for
  the specific bounded observables instead.
* No positive-mass Hille--Yosida resolvent inverse, full Green--Kubo formula,
  continuous-time càdlàg process construction, time asymptotic, or main-theorem
  conclusion is asserted.
* The remaining bridge to the desired full Green--Kubo resolvent is the global
  contraction/semigroup input followed by a legitimate time Laplace transform
  and the corresponding tilted-displacement identification. Those are not
  inferred from this module.
