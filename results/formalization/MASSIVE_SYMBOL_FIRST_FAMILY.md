# First-family pure-`θ₂` and mixed partials (m7)

## Exact scope and source normalization

This is a verified **fragment**, not a proof of `thm:main`.  The symbol is the
actual complex first-family component from Nguyen's provided
`attachments/autoformalise-the-lean-code-rnuv/main.tex`, equation
`eq:massive.multiplier.symbols` (lines 1710--1723), in the existing accepted
normalization

```
firstMassiveSymbol μ x y = (unitExp x - 1) * A1 x y / (μ + Λ x y).
```

Thus `b = unitExp x - 1` and `i = 1`.  I imported the coordinator's
`SquareIce/Analysis/MassiveSymbolDerivatives.lean` without modifying it.  The
new work is direct differentiation, not an identification with a coordinate-
swapped symbol (which would change this nonsymmetric numerator).

## Proved results

* `MassiveSymbolYDerivatives.lean` proves the exact factorization
  `N(x,y) = (unitExp x ^ 2 - 1) * (unitExp y - 1)`, closed forms
  `firstMassiveSymbolY1/Y2/Y3`, their `HasDerivAt` rules, and their
  `iteratedDeriv 0..3` identifications.
* `MassiveSymbolYBounds.lean` proves explicit mass-uniform bounds for these
  three derivatives and packages them as
  `norm_iteratedDeriv_firstMassiveSymbol_y`.
* `MassiveSymbolMixedDerivatives.lean` proves exact formulas and `HasDerivAt`
  rules for `firstMassiveSymbolXY`, `firstMassiveSymbolX2Y`, and
  `firstMassiveSymbolXY2`.  It also identifies them with nested
  `iteratedDeriv`, respectively `∂y∂x`, `∂y∂x²`, and `∂y²∂x` (differentiation
  is done first in `x`, then in `y`).
* `MassiveSymbolMixedBounds.lean` proves explicit mass-uniform estimates for
  all three mixed formulas and packages them as
  `norm_mixedIteratedDeriv_firstMassiveSymbol`.

Together with the already accepted pure-`x` theorem
`norm_iteratedDeriv_firstMassiveSymbol`, these cover all ten coordinate
multi-indices of total order at most three, with the accepted zeroth-order
bound used once.  Every new estimate has literal hypotheses

```
0 < μ, |x| ≤ π, |y| ≤ π, (x,y) ≠ 0
```

and an explicit right-hand side `Cγ / frequencyRadius x y ^ |γ|`.
The constants in the source use `c = 4 / π²` and, where needed,
`R = sqrt(2) * π`; they do not depend on `μ`.

## Exact local build commands used

Run from `.ultramath/smwq2pgcv/m7/`:

```bash
bash verify.sh 2>&1 | tee logs/fresh-verification.log
```

The checked-in `verify.sh` contains every exact `lean -R ... -o ...` command.
It creates symlinked dependency entries only under m7's `.verify-build`, compiles
the accepted base from coordinator source if its olean is absent, otherwise
uses the already built accepted base, then compiles all four new modules in
dependency order and runs the audit.  It never writes a coordinator source or
olean.  A final run rebuilt all four new modules afresh in `.verify-build` after
the accepted base had become available as a coordinator olean.

The final run printed `Fresh build and axiom audit succeeded.`  Its logs are
`logs/rebuild/00-base.log` through `logs/rebuild/05-axiom-audit.log`, with the
overall success marker in `logs/fresh-verification.log`.  The earlier individual
build logs are also retained.  The only messages are style/linter warnings;
the final logs contain no errors.

## Audit and source checks

`MassiveSymbolFirstFamilyAudit.lean` audits 16 major factorization, derivative,
and bound theorems.  Both `logs/axiom-audit.log` and the fresh replay
`logs/rebuild/05-axiom-audit.log` report only

```
[propext, Classical.choice, Quot.sound]
```

for every audited declaration.  A scan of all four new substantive files found
no `sorry`, `admit`, or `axiom` declaration; the final build logs contain no
`error`, unsolved goal, or sorry warning.

## Remaining genuine dependencies and non-claims

This fragment does **not** prove discrete Mikhlin, transference, any `L^p` or
`ℓ¹` estimate, coefficient assembly, the second family, or `thm:main`.  It is
for this one complex first-family component with the stated `b` and `i=1`, not
an all-`i`, all-`b`, arbitrary-multiindex recursion.  It also does not state a
separate multivariate Fréchet-derivative record or a periodic extension
theorem.  Those remain genuine downstream work, not hidden hypotheses here.

## Authorship and licensing

The four new Lean modules and audit were authored in this m7 session using the
requested `moonshotai/kimi-k3.1-pro`; no external Lean code was imported beyond
the existing project and Mathlib.  Quotient-rule organization and elementary
radius/division proof idioms were adapted from the accepted
`MassiveSymbolDerivatives.lean`, with new pure-`y` and mixed formulas/proofs.
The mathematical statement comes from the user-supplied Nguyen attachment.
The project includes `SquareIce/LICENSE-APACHE` (Apache License 2.0); these new
files are intended for integration under that same project license, with no
additional restriction asserted here.
