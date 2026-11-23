# Globally wired finite absolute-height FKG

## Proved result

`AbsoluteHeightWiredFKG.lean` adds a genuine finite-volume probability
inequality for **absolute values of the actual square-ice height**, on an
explicit conditional sector of the zero-winding torus law. It does not relabel
ordinary height FKG as the full `|h|` theorem.

The sector `UnisignedHeight h` consists of heights which are nonnegative
everywhere or nonpositive everywhere. This is the one-global-sign (all clusters
wired together) case of the sign-fiber construction. The actual configurations
are the subtype `UnisignedZeroWindingEnvironment n`, and
`unisignedZeroWindingMeasure n` is its uniform probability law.

The final theorem is

```lean
unisignedZeroWindingMeasure_abs_fkg
```

For nonnegative observables `f,g` which are monotone on the nonnegative
periodic-height lattice, it proves

```text
E_U[f(|h|)] * E_U[g(|h|)] <= E_U[f(|h|) g(|h|)].
```

Here `U` is precisely the globally wired sector, not the full zero-winding
measure. `unisignedAbsoluteHeight_apply` identifies the observable literally
with `|normalizedHeight (periodicLift ω.1.1) x|`.

## Argument and main declarations

* `torusHeightNeg` and `torusHeightAbs` are the actual normalization- and
  periodicity-preserving sign and absolute-value operations.
  `abs_height_sub_height` proves that absolute values retain the exact unit
  jump on every adjacent pair, including the cases next to zero.
* Nonnegative periodic heights form a distributive sublattice
  (`nonnegativeTorusHeightSublattice`).
* The origin's neighbour has `|h(1,0)|=1`. Hence a nonnegative height cannot
  also be nonpositive. This supplies the disjointness needed for
  `unisignedHeightEquiv`: the unisigned sector is exactly two copies of the
  nonnegative heights, one for each global sign. There is no exceptional
  identically-zero height in this infinite normalized one-Lipschitz model.
* `sum_unisigned_abs` turns this equivalence into the exact finite sum
  identity with factor two, and `card_unisignedHeight` gives the corresponding
  cardinality identity.
* `nonnegativeTorusHeight_fkg_sum` applies Mathlib's uniform four-functions/FKG
  theorem on the nonnegative distributive lattice.
  `unisignedHeight_abs_fkg_sum` transports it through the two-sign identity.
* `zeroWindingUnisignedEquiv` restricts the already accepted exact equivalence
  between zero-winding environments and normalized periodic heights.
  `unisignedZeroWinding_abs_fkg_sum` transports the unnormalized inequality to
  actual environments, and the final integral theorem performs the explicit
  uniform-law normalization.

The required nonemptiness follows from the existing nonemptiness of the actual
zero-winding environment. `Audit.lean` checks the resulting instances on every
positive even torus `2*(k+1)`.

## Primary-source fidelity and remaining inputs

Duminil-Copin, Harel, Laslier, Raoufi and Ray,
*Logarithmic variance for the height function of square-ice*,
[arXiv:1911.00092v2](https://arxiv.org/pdf/1911.00092v2), Proposition 2.2
(pp. 6--7) gives general `|h|`-adapted boundary conditions. Its proof assigns
an absolute height `ξ` the sign-fiber weight `2^(k(ξ))`, where `k(ξ)` counts
positive clusters which do not meet `Bpos`. Remark 2.3 discusses more general
wiring of boundary signs. The present result proves the all-wired/one-global-
sign sector directly; no arbitrary independence or sign model is introduced.

Still required for the full DCHLRR Proposition 2.2 and later logarithmic bounds:

1. finite-domain `|h|`-adapted boundary conditions `(Bpos,Bsym)` with their
   interval comparison hypotheses;
2. connected positive clusters, the exact general `2^(k(ξ))` fiber law, and
   independently signed distinct clusters;
3. the one-site conditional/Holley comparison (2.2), including the component
   count changes when a vertex is inserted and the comparison between boundary
   conditions;
4. general CBC, followed by all subsequent probabilistic crossing and
   height-difference arguments in DCHLRR Theorem 1.1.

Thus this file does **not** claim full absolute-height FKG, CBC, a logarithmic
variance estimate, or any part of `thm:main` beyond this finite component.

## Verification

Run `./verify.sh` from this directory. It rebuilds the accepted torus
prerequisite modules and `TorusHeightFKG.lean` from source into this member's
`.scratch/verify-build`, compiles the new module, audits its key declarations,
and scans it for `sorry`, `admit`, or custom axiom declarations. The complete
output is in `Verification.out`. The expected audit dependencies are only
`propext`, `Classical.choice`, and `Quot.sound`.
