# Finite zero-winding torus height FKG

This is a bounded E2 component, not a proof of DCHLRR's logarithmic variance
estimate or of `thm:main`.

## Result

`TorusHeightFKG.lean` proves FKG for the actual finite uniform measure
`zeroWindingMeasure n` on `ZeroWindingEnvironment n`, using the genuine
pointwise partial order on normalized heights.  With nonnegative monotone
observables `f,g : TorusHeight n → ℝ`, `zeroWindingMeasure_fkg` states

```
(∫ ω, f (zeroWindingHeight ω) ∂zeroWindingMeasure n) *
    (∫ ω, g (zeroWindingHeight ω) ∂zeroWindingMeasure n) ≤
  ∫ ω, f (zeroWindingHeight ω) * g (zeroWindingHeight ω)
    ∂zeroWindingMeasure n.
```

`Nonempty (ZeroWindingEnvironment n)` is needed to normalize the finite sum.
`Audit.lean` instantiates this assumption on every positive even torus
`2*(k+1)`, using the integrated checkerboard construction.  The unnormalized
finite-counting theorem `zeroWinding_uniform_fkg_sum` needs no nonempty
hypothesis.

## Construction and exact normalizations

* Heights keep the existing `h(0,0)=0` normalization.  This selects one
  representative of each constant-equivalence class and preserves all height
  differences.
* `normalizedHeightSublattice` proves closure of normalized one-Lipschitz
  heights under pointwise `max` and `min`.  The arithmetic uses the established
  parity identity `h(x) ≡ x₁+x₂ [ZMOD 2]` on each edge.
* `PeriodicHeight n h` explicitly requires both
  `h(x+(n,0))=h(x)` and `h(x+(0,n))=h(x)` at every plane point.
* `normalizedHeight_periodic_of_zeroWinding` derives these identities from
  the actual zero-winding arrow conditions and translation of `periodicLift`.
  Integer multiples, including negative multiples, are proved separately.
* `torusHeightIceEnvironment` restricts a periodic height's arrows to the
  finite torus.  Its ice rule is proved, and
  `torusHeightEnvironment_eq_periodicLift` proves exact recovery of the
  original full-plane arrow environment.
* `zeroWindingHeightEquiv` is a two-sided equivalence between the actual
  finite zero-winding configurations and these normalized periodic heights.
* `torusHeight_uniform_fkg` applies Mathlib's distributive-lattice
  four-functions/FKG theorem with weight exactly one on every configuration.
  `zeroWinding_uniform_fkg_sum` and `zeroWindingMeasure_fkg` transport that
  inequality back to the actual finite configurations and probability law.

All order operations are on heights, not on a pointwise ordering of arrows.

## Source and scope

Duminil-Copin, Harel, Laslier, Raoufi and Ray,
[arXiv:1911.00092v2](https://arxiv.org/abs/1911.00092v2), Theorem 1.1 (p. 3)
uses the zero-winding torus height and fixes values up to a constant; Proposition
2.1 (pp. 5--6) states positive association for the pointwise height order.
The present theorem proves that association directly with the
four-functions theorem, rather than assuming Holley's criterion.  The exact
Mathlib dependency is `Combinatorics/SetFamily/FourFunctions.lean`, especially
`four_functions_theorem` and `fkg`.

Not proved or assumed here:

* DCHLRR's lower or upper logarithmic second-moment estimate;
* comparison between different boundary conditions (CBC);
* the more delicate FKG theorem for `|h|` (Proposition 2.2);
* crossing/RSW estimates, full-limit uniqueness, or DKKLM identification;
* any height-variance bound for an infinite-volume law.

The result is an order-theoretic and finite-counting input to that remaining
probability argument, not a substitute for it.

## Verification

Run `./verify.sh`.  It compiles the seven integrated `SquareIce/TorusLimit`
modules into an isolated directory under this member workspace, compiles
`TorusHeightFKG.lean`, and runs `Audit.lean`.  It does not modify the
coordinator-owned source tree or root build.  `Audit.out` reports only
`propext`, `Classical.choice`, and `Quot.sound` for every audited declaration;
there are no custom axioms, `sorry`, or `admit` in the submitted Lean sources.
