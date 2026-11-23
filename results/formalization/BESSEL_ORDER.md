# Integer modified-Bessel order monotonicity (track 2)

This is a bounded deterministic E8 result, not a proof of `thm:main`, `lem:mult`,
or the whole classical-walk heat-kernel interface.

## Proved result

For `n : ℕ` and `x : ℝ`, `ModifiedBesselOrder.lean` defines

```
besselSeriesTerm n k y = y^(2*k+n) / (k! * (k+n)!)
modifiedBesselI n x = ∑' k, besselSeriesTerm n k (x/2).
```

Thus `modifiedBesselI` has the standard integer-specialization normalization
of DLMF 10.25.2, where `Γ(n+k+1) = (n+k)!`.
The file proves summability for every real argument and

```
modifiedBesselI_succ_le :
  0 ≤ x → modifiedBesselI (n+1) x ≤ modifiedBesselI n x
```

without any restriction on the size of `x`.  It also proves antitonicity in
natural order, nonnegativity for `x ≥ 0`, and `modifiedBesselI 0 0 = 1`.

The proof is not a termwise-ratio argument.  Put `E_k = besselSeriesTerm n k y`
and `O_k = besselSeriesTerm (n+1) k y`.  Factorial recurrence gives

```
O_k^2 ≤ E_k * E_(k+1)
```

for every real `y`.  After cancelling the common nonzero factorial factors,
this is precisely `k+1 ≤ k+n+1`.  When `y ≥ 0`, AM–GM therefore yields
`O_k ≤ (E_k + E_(k+1))/2`.  Summation and `∑ E_k = E_0 + ∑ E_(k+1)` give

```
∑ O_k ≤ (∑ E_k + ∑ E_(k+1))/2 ≤ ∑ E_k,
```

where the second inequality uses `E_0 ≥ 0`.  The convergence proof uses the
explicit exponential-series majorant
`|y|^n * (|y|^2)^k / k!`, so all `tsum` comparisons are justified.

DLMF 10.37 (paragraph 2) states order decrease for fixed `x>0` and
`0<ν<∞`; it was used to check scope, not as a Lean dependency or a substitute
for this proof.

## Actual classical-walk interface

The file defines exactly

```
classicalWalkKernel s k = exp (-2*s) * modifiedBesselI k.natAbs (2*s),
```

namely `p_s(k)=exp(-2s) I_|k|(2s)`.  For `s ≥ 0` it proves nonnegativity and

```
classicalWalkKernel_succ_le_nat hs :
  p_s ((n:ℤ)+1) ≤ p_s (n:ℤ)
```

which is syntactically the `hpm` premise consumed by `DoubleHeat.lean`.
Evenness is proved for every real `s`.  The compatibility audit imports the
integrated `SquareIce.Analysis.HeatMultiplier` and checks this exact shape.

## Precisely remaining inputs

This submission does **not** assert any of the following for the kernel:

* `hp : Summable (classicalWalkKernel s)` on `ℤ`;
* `hpmass : ∑' k : ℤ, classicalWalkKernel s k = 1`;
* `hcenter : classicalWalkKernel s 0 = returnAmplitude s`;
* the product/convolution-square `hP` semigroup identity at half-time.

Consequently it does not claim the full heat estimate by hiding those inputs.
It also proves no Mikhlin multiplier theorem, Coifman–Weiss transference, or
main-theorem displacement bound.

## Verification

Run `./verify.sh` from this directory.  It compiles all substantive Lean
sources, audits thirteen central declarations with `#print axioms`, compiles
against the integrated `HeatMultiplier.olean`, and scans for placeholders and
custom axioms.  `verification.out` records the successful run: every audited
declaration uses only `propext`, `Classical.choice`, and `Quot.sound`; there
are no `sorry`, `admit`, custom `axiom`, or custom `opaque` declarations.

Sources checked: NIST DLMF 10.25.2 (`https://dlmf.nist.gov/10.25.E2`) and
10.37 (`https://dlmf.nist.gov/10.37`), version 1.2.8, release 2026-09-15.
