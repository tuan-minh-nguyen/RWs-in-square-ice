# Direction 4: band moments and transverse energy

Two standalone Lean 4.33.1 modules, with no `sorry` and no custom axioms:

- `BandMoments.lean` imports the reviewed `SquareIce.Probability.Rademacher` module.
- `Transverse.lean` imports only Mathlib.
- `Audit.lean` prints the axiom dependencies of the principal final declarations.

## Band moments

At a fixed point, `ι` is a finite component index type, `s ω` a finite support,
`ρ ω i` a radius, and `a ω i` a frozen component potential. For each `ω`, signs
range over the uniform Boolean product. The outer average is uniform over a
nonempty finite `Ω`, so the iterated average is exactly the uniform joint law
on `Ω × (ι → Bool)`.

The module proves:

1. Conditional centering, the exact second moment, and sharp even-moment
   Khintchine estimates for every finite radius band.
2. Zero conditional cross-moment for disjoint bands and exact cutoff
   subtraction `h≤L - h≤R = ψ(R,L)`.
3. `S ≤ 4N` from `|a i| ≤ 2` and a finite same-scale count bound.
4. A constructive dyadic cover: `I₀=[1,2]`, and otherwise
   `Iⱼ=(2ʲ,2ʲ⁺¹]`. For `r>2`, the chosen index is
   `Nat.clog 2 ⌈r⌉₊ - 1`.
5. Explicit finite intersecting-index sets and the stronger cardinality bounds
   `card(bandIndices R L) ≤ 1 + ceil(log₂(L/R))` and
   `card(cutoffIndices L) ≤ 1 + ceil(log₂ L)`. The paper's bounds with `2+`
   follow. The extra search-range index at `L=1` is handled explicitly.
6. Deterministic energy domination by the sum of dyadic energies, the finite
   power-sum/Jensen step, outer expectation interchange, and final band and
   cutoff point-moment estimates.
7. An explicit conversion to the cutoff's natural-log normalization. With
   `cutoffLogFactor = 3 * (1 + 1/log 2)`, the final constant is
   `oddDF p * C * cutoffLogFactor^p`.
8. The reduction from dyadic-energy moment bounds to same-scale count moments.

The exact external probabilistic input in the principal theorems is named
`hdyadic`:

```
∀ j, (𝔼 ω : Ω,
  energy (s ω) (ρ ω) (dyadicInterval j) (a ω) ^ p) ≤ C
```

The assembly theorem also takes the proved-cover form as an explicit argument;
the band and cutoff theorems discharge that argument using the constructive
cover above. No geometric tail bound is invented or asserted.

## Transverse energy

`Transverse.lean` defines the exact complex symbols `A1`, `A2`, the complex
gradient symbol, and the multiplier. It proves

```
|A1|² + |A2|²
----------------- = 4 * (1 - 2ab/(a+b)),
|z₁-1|² + |z₂-1|²
```

for `a=sin²(θ₁/2)`, `b=sin²(θ₂/2)`, away from the zero mode, together with
`4 - Λ/2 ≤ mtr ≤ 4`. The `physicalEnergySum_bounds` theorem integrates these
bounds over any finite nonnegative spectral weight with zero mode excluded:

```
4*massSum - (1/2)*physicalGradientMassSum
  ≤ physicalEnergySum ≤ 4*massSum.
```

This is a finite spectral-sum interface, not a construction of the translation
spectral measure. Identification of `massSum` with `E ψ²` and of the gradient
mass with the first-difference moment remains a caller-supplied spectral input.

## Deliberate remaining gaps

This directory does **not** construct DKKLM complementary components, prove
component-potential properties for square ice, derive its conditional sign law,
prove exponential arm/arm-tail bounds, take infinite-family limits, construct
augmented translation spectral measures, or prove `thm:main`. The uniform finite
outer law is an exact finite interface; replacing it by `π` requires the usual
measure-theoretic tower/Fubini and finite-support justifications.

## Rebuild and audit

From this directory (`.../.ultramath/smwpxo740/m3`):

```bash
export LEAN_PATH="$(cd ../../.. && pwd)/.lake/build/lib/lean:$LEAN_PATH"
lean -o BandMoments.olean BandMoments.lean
lean -o Transverse.olean Transverse.lean
export LEAN_PATH=.:$LEAN_PATH
lean Audit.lean
```
