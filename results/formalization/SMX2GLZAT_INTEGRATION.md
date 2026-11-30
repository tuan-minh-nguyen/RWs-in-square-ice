# Open-circuit, exposed-domain and both-zero obstruction integration

## Verification

Three accepted packages from `smx2glzat` are integrated from independently
reproduced private submissions. The full build covers **1,705 modules** with
four fresh elaborations (three new modules and the umbrella). All **1,085
audits** passed, covering every 1,705 local source. Only `propext`,
`Classical.choice`, and `Quot.sound` occur. The batched registry took 3:05.84,
used 109 Lean invocations including five guarded replays, and had no bundle
replays. Every 1,081 pre-existing reference-covered log matched; four new audit
logs were independently elaborated and axiom-checked.

Evidence:

- `results/formalization/BUILD_SMX2GLZAT_INTEGRATION.log`
- `results/formalization/verification/run-SMX2GLZAT-batched-summary.log`
- `results/formalization/SMX2GLZAT_INTEGRATION.sha256`

## Accepted packages and exact scope

### Geometric partial-circuit events

`GeometricPartialCircuitEvents.lean` implements genuinely open signed circuits,
not merely agreement diagonals. Actual square indices are nonvacuous on even
periods. Positive Q is a lattice event; negative U/B are decreasing in the
correct `(spins, positive edges, negative edges)` order with order dual on
negative edges. Preimages keep both winding constraints, and interior/exterior
measurability keeps explicit support. The scar-free example really has open
positive edges and positive actual mass. Its summed-projected-atom reduction
retains the complete four-point premise and both positive denominators.

**The atom inequality and general `PolarBoundary = Q ∩ B` are unproved.**
This is no proof of (329)/(331), a decrement, RSW, `qip`, or `thm:main`.

### Exposed-domain stability correction

`ExposedDomainStabilityObstruction.lean` proves that frozen exterior equality
need not preserve the complete start-index history when resampling both defect
classes. A separate top-path cell gives a genuine stable adaptive observation
rule. Both explicit states belong to that adaptive fibre, its adaptive kernel
is exactly the corresponding fixed kernel, it charges a protective state, and
the next event is not frozen. The protective real mass is strictly positive.

This is a one-cell positivity and stability example. It supplies no general
highest-path family, exterior-stability theorem, uniform numerator/ratio,
decrement, circuit estimate, `qip`, or `thm:main`.

### Projected both-zero four-point obstruction

`ProjectedBothZeroFourPointObstruction.lean` gives an actual both-zero
four-torus counterexample. Two valid square-ice states have positive source
and summed projected atoms, but zero-mass meet and join. The proof explicitly
uses the dual negative-edge lattice operation and forces contradictory
positive/negative signed edges on square ice support. Both sources have the
positive `(2,2)` edge, so the failure remains on that actual lattice cylinder.

This invalidates the late sufficient summed-projected four-point FKG route,
including after the stated positive-edge conditioning. It does **not** refute
DKKLM's particular geometric event association in (330), a different
Markov/inclusion argument, RSW, or Lemma 19.4. Another probabilistic mechanism
is still required.

The high-level targets remain `PolarBoundary` identification, geometric
highest-path exterior stability, a proof of association, the positive circuit
bound, and the protective decrement. `qip` and `thm:main` remain unproved.
