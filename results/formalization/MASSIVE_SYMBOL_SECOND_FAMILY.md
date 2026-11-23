# Second-family massive-symbol derivatives (m8)

## What is proved

`SquareIce/Analysis/SecondMassiveSymbolDerivatives.lean`, generated for this
task by swarm member m8 using `moonshotai/kimi-k3.1-pro`, formalizes the
second family in Nguyen, `main.tex`, `eq:massive.multiplier.symbols` (lines
1708--1716):

```
sqrt(mu) * A_i(theta) / (mu + Lambda(theta)),   i = 1, 2.
```

The mass factor is constant under frequency differentiation.  The file keeps
it explicit in the definitions `secondSymbolOf` and `secondSymbolOfD1/D2/D3`.
The theorems `secondMassiveSymbol1_eq_paper` and
`secondMassiveSymbol2_eq_paper` identify the actual components with Nguyen's
complex `A_i` and `complexGradientSymbol`; there is no real surrogate, renamed
first-family symbol, or coordinate-swapped symbol.

For `N` with specified first three numerator derivatives `N1,N2,N3`, the file
proves exact `HasDerivAt` and `iteratedDeriv` quotient formulas.  The central
mass-weight estimate is, for `q > 0`, `mu <= q`, and `c*r^2 <= q`,

```
||sqrt(mu) * z / q^(k+1)|| <= A / (sqrt(c*r^2) * (c*r^2)^k)
```

when `||z|| <= A`.  Its proof uses only `sqrt(mu) <= sqrt(q)` and positive
denominator algebra.  This is why the estimates are uniform in every `mu>0`;
no lower bound on `mu` is inserted.

Let `c=4/pi^2`, `r=sqrt(x^2+y^2)`, and `R=sqrt(2)*pi`.  Assuming
`||N|| <= 2*r` and `||N1||,||N2||,||N3|| <= 2`, the theorem
`SecondFamily.norm_iteratedDeriv_secondSymbolOf` gives:

* order 0: `2/sqrt(c)`;
* order 1: `(2/sqrt(c) + 4/(sqrt(c)*c))/r`;
* order 2: `(2*R/sqrt(c) + 12/(sqrt(c)*c) + 16/(sqrt(c)*c^2))/r^2`;
* order 3: `(2*R^2/sqrt(c) + 16*R/(sqrt(c)*c) + 12/(sqrt(c)*c)
  + 96/(sqrt(c)*c^2) + 96/(sqrt(c)*c^3))/r^3`.

The factors of `R` merely absorb lower inverse powers of `r`; the bounds are
not claimed optimal.  The domain is exactly `|x|,|y| <= pi` and `(x,y) != 0`.
The source lower bound `Lambda >= c*r^2` is reused from the accepted
first-family module.

For the literal source numerators

```
A1(x,y) = (exp(i*y)-1)*(exp(i*x)+1),
A2(x,y) = -(exp(i*x)-1)*(exp(i*y)+1),
```

the file proves all numerator derivative formulas and the required norm
hypotheses.  Consequently
`norm_iteratedDeriv_secondMassiveSymbol1` and
`norm_iteratedDeriv_secondMassiveSymbol2` give all four estimates above for
pure first-coordinate derivatives of orders zero through three, uniformly in
`mu>0`, with no hypotheses beyond the fundamental-square domain.

## Exact limitations

This is a bounded pure-`theta_1` calculus result, not a global proof.  It does
not prove pure `theta_2` derivatives, mixed partials, a general multi-index
estimate, periodic extension away from the fundamental square, boundedness on
a larger domain, discrete Mikhlin, transference, vector `L^p` assembly,
convolution or `ell^1` coefficient bounds, `lem:mult`, a mass-zero limit, a
mixing rate, or `thm:main`.  No first-family derivative estimate is renamed as
a second-family result.  The accepted first-family file is a dependency for
normalization, denominator estimates, and elementary unit-exponential bounds.

## Source authorship and licensing

The new Lean file, audit file, and this handoff were authored in this run by
m8 using only the requested model.  No external implementation was copied.
The new work is intended for integration under the repository's existing
SquareIce Apache-2.0 licensing and notices; no separate license or third-party
notice is introduced.  The local file
`SquareIce/Analysis/MassiveSymbolDerivatives.lean` is an unchanged copy of the
coordinator-owned accepted input, made only to build a member-local `.olean`;
it is not authored by m8 and must not be integrated a second time.  The local
`Transverse.olean` is a symlink to the coordinator build, also only for local
verification.

## Reproducible build and audit

Run from `.ultramath/smwq2pgcv/m8/`, with Lean 4.33.1 and the supplied Mathlib
`LEAN_PATH`.  The overlay is necessary until the accepted first-family module
is added to coordinator-owned `.lake/build/lib/lean`.

```bash
ROOT=$(realpath ../../..)
mkdir -p SquareIce/Analysis SquareIce/Components
cp "$ROOT/SquareIce/Analysis/MassiveSymbolDerivatives.lean" \
  SquareIce/Analysis/MassiveSymbolDerivatives.lean
ln -sf "$ROOT/.lake/build/lib/lean/SquareIce/Components/Transverse.olean" \
  SquareIce/Components/Transverse.olean
export LEAN_PATH=".:$ROOT/.lake/build/lib/lean:$LEAN_PATH"

lean -o SquareIce/Analysis/MassiveSymbolDerivatives.olean \
  SquareIce/Analysis/MassiveSymbolDerivatives.lean \
  > MassiveSymbolDerivatives.local-build.log 2>&1
lean -o SquareIce/Analysis/SecondMassiveSymbolDerivatives.olean \
  SquareIce/Analysis/SecondMassiveSymbolDerivatives.lean \
  > SecondMassiveSymbolDerivatives.compile.log 2>&1
lean SecondMassiveSymbolDerivativesAudit.lean \
  > SecondMassiveSymbolDerivativesAudit.log 2>&1
```

These commands exit 0.  The first two logs contain non-fatal linter warnings;
`SecondMassiveSymbolDerivatives.compile.log` contains the final new-source
build.  `SecondMassiveSymbolDerivativesAudit.log` audits 18 declarations.  All
report exactly `[propext, Classical.choice, Quot.sound]` (with line wrapping).
There are no `sorry`, `admit`, custom `axiom`, `sorryAx`, or `unsafe` tokens in
the new substantive source.  Its SHA-256 is recorded in `verification.out`.

For integration, copy only the new source to
`SquareIce/Analysis/SecondMassiveSymbolDerivatives.lean`, add it to the normal
module build, and retain the audit file separately.  Once the accepted
first-family module is in the coordinator build, the local copy and the
`Transverse.olean` symlink are unnecessary.
