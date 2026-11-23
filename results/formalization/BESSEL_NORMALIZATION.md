# Exact Bessel-series normalization for the classical heat walk

## Result

`BesselNormalization.lean` defines the standard integer-order modified Bessel
coefficient by

```
modifiedBessel x n = ∑' j, (x/2)^(2*j+n) / (j! * (j+n)!)
```

and the paper's one-dimensional walk kernel, with its normalization written
explicitly, by

```
classicalWalkKernel s k = exp (-2*s) * modifiedBessel (2*s) k.natAbs.
```

The main unconditional theorems are:

* `hasSum_pairTerm`: the product of two exponential series on `ℕ × ℕ` has sum
  `exp (2*r)`;
* `hasSum_besselSeries`: the diagonal slices satisfy
  `HasSum (fun k : ℤ => besselSeries r k.natAbs) (exp (2*r))`;
* `hasSum_classicalWalkKernel`: for **every real `s`**,
  `HasSum (classicalWalkKernel s) 1`;
* `summable_classicalWalkKernel`, `tsum_classicalWalkKernel`,
  `classicalWalkKernel_neg`, and, for `0 ≤ s`,
  `classicalWalkKernel_nonneg`;
* `classicalWalkKernel_summable_even_nonneg_mass`, which packages precisely
  these regularity and mass hypotheses.

The proof is genuine series rearrangement, not a probability axiom.  The maps
`j ↦ (j+n,j)` and `j ↦ (j,j+n)` are constructed as equivalences between `ℕ`
and the positive and negative fibers of `(a,b) ↦ (a:ℤ)-b`.  Fiberwise summation
of the absolutely summable product exponential series then gives the Laurent
generating identity at `t=1`.  In particular, no Fourier inversion, Bessel
monotonicity, unproved Bessel API, or semigroup identity is used.

The factorial series matches DLMF 10.25.2 at nonnegative integer order, and
its Laurent generating function is DLMF 10.35.1 (there for complex argument and
nonzero complex `t`): <https://dlmf.nist.gov/10.25.E2> and
<https://dlmf.nist.gov/10.35.E1>.  These pages were checked only to verify the
formula and hypotheses; the real `t=1` statement is proved directly here.

## Consumption by the integrated heat layer

`HeatMultiplierAdapter.lean` imports the coordinator-owned
`SquareIce.Analysis.HeatMultiplier` and proves:

* `tsum_productKernel_classicalWalkKernel`: the actual two-dimensional product
  kernel also has mass `1`;
* `tsum_abs_product_difference_direction_classicalWalkKernel`: the exact total
  variation is `2 * classicalWalkKernel s 0`, with only order monotonicity as a
  premise;
* `tsum_abs_product_difference_direction_le_classicalWalkKernel`: the existing
  `4 / sqrt (1+s)` bound, with precisely order monotonicity and `hcenter` left
  as premises;
* `summable_and_tsum_abs_double_product_difference_le_classicalWalkKernel`: the
  existing `32 / (1+s)` bound, with precisely order monotonicity, `hcenter`,
  and the half-time convolution-square identity `hP` left as premises.

Thus summability, evenness, nonnegativity, and `hpmass` are now discharged for
the actual Bessel walk.  **Not proved here:** order monotonicity, the
central-value identity
`classicalWalkKernel s 0 = returnAmplitude s`, the convolution-square
identity, any characteristic-function identity, `lem:mult`, Mikhlin
multipliers, transference, or any square-ice probability estimate.  The latter
three downstream adapters are deliberately conditional and do not hide those
inputs.

## Build and audit

From this directory, with the repository's `.lake/build/lib/lean` already built:

```bash
./build.sh
```

The script compiled `BesselNormalization.lean`, then
`HeatMultiplierAdapter.lean` against the integrated `HeatMultiplier.olean`,
then ran `Audit.lean`.  The final run exited `0`; the adapter build and base
build produced no diagnostics.  `Audit.out` checks twelve central declarations.
Every one depends only on `propext`, `Classical.choice`, and `Quot.sound`.
The script also rejects `sorry`, `admit`, and `axiom` tokens in the two
substantive sources.  No declaration in this development introduces a custom
axiom or an opaque assumption.

The ongoing full-tree rebuild was not rerun or modified by this member.
