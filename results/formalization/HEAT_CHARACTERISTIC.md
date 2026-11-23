# Classical walk: Bessel series, Laurent characteristic, and product convolution

## Scope

`HeatCharacteristic.lean` extends the integrated
`SquareIce.Analysis.HeatMultiplier` development.  It addresses the classical
walk in `main.tex`, lines 1728--1736.  It does **not** claim `lem:mult`, the
Mikhlin theorem, transference, `hcenter`, order monotonicity, or the
one-dimensional semigroup law.

The file defines the usual integer-order series directly:

```
modifiedBessel s n = ∑' j, s^(2*j+n) / j! / (j+n)!
oneDimHeatKernel s k = exp(-2*s) * modifiedBessel s k.natAbs
```

Thus `modifiedBessel s n = I_n(2s)` and `oneDimHeatKernel s k` is exactly the
paper's `p_s^(1)(k) = exp(-2s) I_|k|(2s)`.  No Bessel library theorem or
normalization axiom is used.

## Unconditional proved results

For `0 ≤ s` and `0 < r, r₁, r₂`:

* absolute summability of every Bessel row and of the weighted integer
  series;
* nonnegativity and evenness of the one-dimensional kernel;
* the exact one-dimensional Laurent characteristic

  ```
  ∑' k : ℤ, oneDimHeatKernel s k * r^k
    = exp(s * (r + r⁻¹ - 2));
  ```

* total mass `∑' k, oneDimHeatKernel s k = 1`;
* summability and the corresponding exact joint Laurent characteristic of the
  actual product kernel:

  ```
  ∑' z : ℤ × ℤ, productKernel (oneDimHeatKernel s) z * r₁^z.1 * r₂^z.2
    = exp(s * (r₁ + r₁⁻¹ + r₂ + r₂⁻¹ - 4));
  ```

* total mass one of that two-dimensional product kernel;
* the general coordinate factorization `discreteConv_productKernel` for four
  summable real kernels.

On the unit torus `r_j = exp(i θ_j)`, the displayed joint multiplier is
`exp(-sΛ(θ))` with the paper's `Λ = 4 - 2cos θ₁ - 2cos θ₂`; this comparison of
normalizations explains the result but is not asserted as an additional Lean
Fourier-inversion theorem.

The proof uses the explicit equivalence

```
(j,k) ↦ (j + k.toNat, j + (-k).toNat),
(R,L) ↦ (min R L, (R:ℤ) - (L:ℤ)).
```

It transports each Bessel summand into a product of Poisson summands.  Absolute
summability justifies reindexing, factorization, and sum interchange.  The
negative-integer powers and the factor `exp(-2s)` are explicit in the checked
statements.

## Exact interface to the existing `hP`

`productHeat_eq_discreteConv_square` proves the product convolution-square
identity **from only** the one-dimensional half-time identity

```
oneDimHeatKernel s =
  discreteConv (oneDimHeatKernel (s/2)) (oneDimHeatKernel (s/2)).
```

This one-dimensional identity remains unproved.  It is a theorem premise, not
an axiom, and no semigroup result is claimed unconditionally.

Consequently, to instantiate the integrated theorem
`summable_and_tsum_abs_double_product_difference_le` with the actual classical
walk, this development supplies `hp`, `hpe`, `hp0`, `hpmass`, and the product
summability.  The precise remaining premises are:

1. `hpm`: nonincreasing modified Bessel orders, hence
   `oneDimHeatKernel u (n+1) ≤ oneDimHeatKernel u n` for `n : ℕ`;
2. `hcenter`: `oneDimHeatKernel u 0 = returnAmplitude u`, the
   Fourier-inversion/Jacobi--Anger identification;
3. the one-dimensional half-time semigroup identity displayed above, which
   then gives `hP` by the proved product factorization.

No third-order symbol estimate, discrete Mikhlin estimate, or
Calderón--Coifman--Weiss transference result is supplied here.

## Compilation and audit

From this member directory:

```bash
export LEAN_PATH="$PWD:$PWD/../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o HeatCharacteristic.olean HeatCharacteristic.lean
lean HeatCharacteristicAudit.lean
```

Both commands completed successfully under Lean 4.33.1.  The full outputs are
in `build.log` and `audit.out`.  All 19 declarations audited with `#print
axioms` use only `propext`, `Classical.choice`, and `Quot.sound`.  A source scan
found no `sorry`, `admit`, `axiom`, or `unsafe` declaration.  Compiler output
has non-fatal unused-simp/sequence-focus linter warnings only.
