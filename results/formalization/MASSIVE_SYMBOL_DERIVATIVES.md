# An actual massive-symbol derivative estimate

## Source and conventions

Nguyen's attached `attachments/autoformalise-the-lean-code-rnuv/main.tex` defines

- `eq:def.gradient.symbol` (lines 1399--1401):
  `Λ(θ)=|e^(iθ₁)-1|²+|e^(iθ₂)-1|²`;
- `eq:transverse.symbols` (lines 1408--1413):
  `A₁=(e^(iθ₂)-1)(e^(iθ₁)+1)`;
- `eq:massive.multiplier.symbols` (lines 1708--1716): the first family
  `b A_i/(μ+Λ)` and the second family `μ^(1/2) A_i/(μ+Λ)`.

`MassiveSymbolDerivatives.lean` chooses the legitimate first-family component
`i=1`, `b(θ)=e^(iθ₁)-1`.  The theorem
`firstMassiveSymbol_eq_paper` identifies the Lean definition with precisely
that complex quotient.  This is not the transverse multiplier and not a real
surrogate for the complex symbol.  The frequency radius is the Euclidean
`sqrt(θ₁²+θ₂²)`, and the domain is `[-π,π]² \\ {(0,0)}`.  Every estimate is
uniform over all real `μ>0`.

## Proved content

The file proves the cosine identity `Λ=4-2cos θ₁-2cos θ₂`, the Jordan lower
bound `Λ ≥ (4/π²)(θ₁²+θ₂²)`, and the exact first three `θ₁` HasDerivAt and
`iteratedDeriv` formulas.  It then proves the norm bounds assembled in

`SquareIce.MassiveMultiplier.norm_iteratedDeriv_firstMassiveSymbol`.

Writing `c=4/π²`, `r=sqrt(θ₁²+θ₂²)`, and `R=sqrt(2)*π`, the bounds have the
form

- order 0: `c⁻¹`;
- order 1: `(2c⁻¹+2c⁻¹²)/r`;
- order 2: `(4πc⁻¹+10c⁻¹²+8c⁻¹³)/r²`;
- order 3: `(8πR c⁻¹+(24π+12+2R)c⁻¹²+72c⁻¹³+48c⁻¹⁴)/r³`.

The denominator estimates use `μ+Λ ≥ Λ`; no lower bound on `μ` is inserted.
The numerator uses `|e^(it)-1|≤|t|` and `2|θ₁||θ₂|≤r²`.  Every term through
third order is expanded and estimated.  In particular, the third `c⁻²`
coefficient contains `24π+12+2R`, and the `c⁻³` coefficient is `72=48+24`.

## Verification

From this member directory, with `ROOT` set to the project repository root:

```bash
export LEAN_PATH="$ROOT/.lake/build/lib/lean:$LEAN_PATH"
lean -o MassiveSymbolDerivatives.olean MassiveSymbolDerivatives.lean
export LEAN_PATH=".:$LEAN_PATH"
lean MassiveSymbolDerivativesAudit.lean
```

Both commands exited 0 under Lean 4.33.1.  The compile log is
`MassiveSymbolDerivatives.compile.log`; the audit output is
`MassiveSymbolDerivativesAudit.log`.  The source has no `sorry`, `admit`, or
custom `axiom` declaration.  All audited declarations, including the four norm
estimates and the packaged iterated-derivative theorem, depend only on
`[propext, Classical.choice, Quot.sound]`.

## Exact remaining inputs

This is a pure-`θ₁` family `∂₁^k`, `k=0,1,2,3`, for one first-family
component.  It is not yet the complete `|γ|≤3` estimate required by Mikhlin.
Still required are:

1. pure `θ₂` partials and every mixed partial through total order three;
2. `i=2`, the second component `b=e^(iθ₂)-1`, finite linear combinations, and
   the source's sign/unimodular factors;
3. every pure and mixed estimate for the second family
   `μ^(1/2)A_i/(μ+Λ)`;
4. periodic extension away from the fundamental square;
5. the discrete Mikhlin theorem, the augmented-action transference argument,
   and the resulting `L^p` and convolution conclusions.

Nothing here proves `lem:mult`, a heat-kernel identity, a square-ice mixing
estimate, or `thm:main`.
