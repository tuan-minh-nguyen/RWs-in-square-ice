# Classical walk semigroup and product convolution-square

## Deliverable

`BesselSemigroup.lean` imports the canonical integrated definitions from
`SquareIce.Analysis.BesselNormalization` and the heat estimates through
`SquareIce.Analysis.HeatMultiplierAdapter`.  It does not introduce a second
Bessel function, a second walk kernel, a stochastic model, or a generic
semigroup interface.

The attached primary source, `attachments/autoformalise-the-lean-code-rnuv/main.tex`,
defines in the proof of `lem:mult` (especially the displayed formula at line 1732)
```
p_s^(1)(k) = exp(-2s) I_|k|(2s),    p_s(x) = p_s^(1)(x_1) p_s^(1)(x_2).
```
The next paragraph uses the half-time semigroup identity to factor second
differences.  These are exactly the conventions consumed below.

## New checked theorems

For every real `a`, `b`, and `s`:

* `besselSeries_natAbs_discreteConv` proves the full two-sided integer Bessel
  addition law
  ```
  discreteConv (fun k => besselSeries a k.natAbs)
               (fun k => besselSeries b k.natAbs)
    = fun n => besselSeries (a+b) n.natAbs.
  ```
* `classicalWalkKernel_discreteConv_add` proves the corresponding semigroup law
  for the actual normalized kernel.
* `classicalWalkKernel_convolution_square` proves
  ```
  classicalWalkKernel s =
    discreteConv (classicalWalkKernel (s/2))
                 (classicalWalkKernel (s/2)).
  ```
  In particular the requested statement for `s ≥ 0` follows by specialization;
  no nonnegativity hypothesis is needed for the algebraic identity itself.
* `productHeat_classicalWalkKernel_convolution_square` proves the actual product
  kernel `hP`, not a conditional version with a one-dimensional premise.
* `summable_and_tsum_abs_double_product_difference_classicalWalkKernel_of_center`
  consumes the integrated second-difference theorem.  Both its former `hP` and
  `hpm` premises are discharged (the latter by the already accepted
  `classicalWalkKernel_succ_le_nat`).  Its only remaining analytical premise is
  the explicitly named central-value identity `hcenter`.

## Proof architecture

The proof is a direct coefficient computation, not a Fourier or Laurent
inversion argument.

1. The accepted `pairTerm` is the product of two exponential-series terms on
   `ℕ × ℕ`.  Its diagonal fibers under
   `poissonDiff (R,L) = (R:ℤ) - (L:ℤ)` are exactly `besselSeries` by the
   accepted `tsum_diagonal` theorem.
2. On `(ℕ × ℕ) × (ℕ × ℕ)`, `productPairTerm a b` is absolutely summable.
   The new general `tsum_fiber_comp` implements Tonelli for a composite map
   using an explicit `fiberCompEquiv` and absolute summability.
3. Fibering first by the pair of integer differences and then by integer
   addition gives precisely the signed `discreteConv` of the Bessel
   coefficients.  `integerAddFiberEquiv` sends `k` to `(k,n-k)`; thus negative
   integers are never discarded or mapped artificially to naturals.
4. Fibering instead by coordinatewise sums of the four Poisson indices gives
   two finite antidiagonals.  `sum_antidiagonal_expTerm` proves their Cauchy
   product from `add_pow` and `Nat.cast_choose`, and another application of
   `tsum_diagonal` gives the Bessel coefficient at `a+b`.
5. The two raw fiber expressions are equal because their maps are equal.
   Multiplying by `exp(-2a)exp(-2b)=exp(-2(a+b))` yields the normalized walk
   semigroup.  The final product theorem applies the proved coordinate
   factorization to `productKernel` with its known summability.

The earlier member file `.ultramath/smwq085mh/m4/HeatCharacteristic.lean` uses
its own `oneDimHeatKernel` and left its semigroup as a theorem premise.  This
module does not import or restate that development: it works directly with the
accepted canonical `classicalWalkKernel`, so no competing Bessel bridge is
needed for the semigroup result.

## Verification

From `.ultramath/smwq1kjtr/m3/`:

```bash
export LEAN_PATH="../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o BesselSemigroup.olean BesselSemigroup.lean
export LEAN_PATH=".:$LEAN_PATH"
lean BesselSemigroupAudit.lean
```

Both commands completed successfully under Lean 4.33.1.  `build.log` is empty
(no errors or warnings); `audit.out` prints the principal theorem types and the
axiom audit of eleven key declarations.  Every audited declaration depends
only on `propext`, `Classical.choice`, and `Quot.sound`.  The source scan in
`placeholders.out` found no `sorry`, `admit`, `axiom`, or `unsafe` token.
`verification.log` records the successful combined check and the exact
commands.

## Exact remaining inputs

This proves the heat semigroup and `hP`; it does **not** prove all of
`lem:mult` or `thm:main`.

* The central identity still required by the conditional second-difference
  client is exactly
  ```
  classicalWalkKernel (s/2) 0 = MassiveHeat.returnAmplitude (s/2)
  ```
  with the existing normalized Fourier-integral definition.  No Fourier
  inversion theorem is assumed here.
* The discrete Mikhlin estimate, the augmented-environment transference
  argument, symbol derivative bounds, the Green-function time integration,
  and the remaining massive/cell/probabilistic inputs are outside this file.
* The unrelated Skellam generating-series declarations in the older member
  file are not integrated by this deliverable.  They are unnecessary for the
  semigroup now proved.

For coordinator integration, place the source at
`SquareIce/Analysis/BesselSemigroup.lean` with its imports unchanged, compile it
in the root build, and import that module from the aggregator.  The audit file
is member-local and imports the generated local `.olean`.
