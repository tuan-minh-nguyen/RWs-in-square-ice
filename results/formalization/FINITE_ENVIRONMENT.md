# Square-ice environment generator and Dirichlet form

Deliverable: `FiniteEnvironment.lean` (standalone; imports only Mathlib).
It was checked with Lean 4.33.1 using the installed fully built Mathlib.

```bash
cd .ultramath/smwpwshfn/m1
lean FiniteEnvironment.lean
```

Result on the final file: exit code 0, zero bytes on stdout and zero bytes on
stderr. There are no occurrences of `sorry`, `admit`, or `axiom` in the file.
`axiom-audit.txt` records `#print axioms` for the main results: each depends
only on the standard classical axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## What is proved

The first part is a finite-state translation-invariant generator theory over
an additive group action. The second part instantiates it on the subtype of
periodic arrow configurations satisfying the ice rule on
`(ZMod n × ZMod n)`, for `n > 0`, with normalized uniform mass. Translation
uses the paper's convention `τ_z ω(x) = ω(x+z)`. The all-forward configuration
proves the state space nonempty and hence the mass normalization nonzero.

| Paper formula | Checked declarations |
|---|---|
| `eq:ice.rule` | `Torus.IceAt`, `Torus.IceConfiguration`, `uniformData_iceRule` |
| `eq:def.G` | `Data.generator`; concrete expansion `uniform_generator_eq_paper` |
| `eq:G.adjoint` | `Data.paperAdjointGenerator`; `adjointGenerator_eq_paper` |
| stationarity through `∫𝒢F dπ = 0` | `Data.expectation_generator`, `uniform_expectation_generator` |
| `eq:def.S` | `symmetricPart_eq_explicit`, `uniform_symmetric_eq_paper` |
| `eq:def.A` | `skewPart_eq_explicit`, `uniform_skew_eq_paper` |
| `eq:S.A.adjoints` | `symmetricPart_adjoint`, `skewPart_adjoint`, `pairing_skew_self` |
| `eq:S.energy` | `dirichlet_eq_neg_pairing_symmetric`, `uniform_dirichlet_energy` |
| nonnegativity | `dirichlet_nonneg`, `uniform_dirichlet_nonneg` |
| quadratic part of `eq:resolvent.energy` | `resolvent_energy`, `uniform_resolvent_energy` |
| total jump rate 2 | `totalExitRate_eq_two`, `uniform_total_exit_rate` |

`Data.resolvent_energy` takes the equation `(λ-G)u = forcing` as a hypothesis
and proves `<forcing,u> = λ‖u‖² + Dirichlet(u)`. Like the algebraic step in the
paper, it requires no numeric sign condition on `λ`; existence of a resolvent
is not asserted. For `λ > 0`, coercivity/existence is a separate analytic
input.

## Algebraic convention checked

For one jump `c(ω)(f(τ_zω)-f(ω))`, its literal weighted transpose is

```
c(τ_{-z}ω) f(τ_{-z}ω) - c(ω) f(ω).
```

The two rate evaluations do not coincide in general. The compact difference
form printed as `(G.adjoint)` in the paper is obtained after collecting the
diagonal terms with the ice rule. The Lean file preserves both forms and
proves their equality under `Data.IceRule`; it does not silently perform this
cancellation. This is consistent with the paper, not a reported source error.
The normalization `1/4` in `(S.energy)` is also checked literally.

No error in the checked formulas was found. The finite torus uniform measure
is the equal-weight measure on all configurations in `IceEnvironment n`, as
appropriate to weights `a=b=c=1`; no periodic-height restriction is added.

## Deliberate remaining gaps

This is a substantial finite-volume dependency, **not a proof of `thm:main`**.
The following remain unproved and are not assumptions of a final theorem:

1. The infinite-volume square-ice measure as the weak limit of torus Gibbs
   measures, its measurability properties, and its translation/reversal laws.
2. The continuous-time quenched walk and environment process, their Markov
   semigroups, and the passage from the checked infinitesimal stationarity to
   invariance of those semigroups. No semigroup or time-indexed path space is
   constructed here.
3. The extension of the finite weighted pairings to infinite-volume `L²(π)`,
   cylinder/local functions, cores, closures, and generator domains.
4. Resolvent existence and bounds, Green–Kubo differentiation, all massive
   multiplier and cell estimates, the spin/component inputs, and Tauberian
   passage needed for the main displacement bounds.

No external probability, six-vertex, or homogenization theorem is invoked by
this file. The resolvent result is algebraic and should not be read as having
proved the resolvent's existence.
