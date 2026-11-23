# Dissipative/skew resolvent port: verification ledger

## Deliverables

- `SquareIce/Analysis/DissipativeSkewOperator.lean`: reusable, sorry-free
  abstract Hilbert-space development in namespace `SquareIce.Analysis`.
- `SquareIce/Analysis/DissipativeSkewOperatorTest.lean`: import test, zero and
  nonzero-skew instantiations, and an axiom audit of all major results.
- `UpstreamDissipativeSkewOperator.lean`: byte-for-byte copy of the upstream
  source used for the diff, retained for provenance.
- `LICENSE-Lattice-Probability` and `NOTICE-Lattice-Probability`: upstream
  Apache-2.0 license and notice, retained without modification.

## Provenance and changes

Source: `nitromannitol/Lattice-Probability`, path
`LatticeProb/Analysis/DissipativeSkewOperator.lean`, commit
`0b6994229ccf31047ae7b654ecbec59496594700` (Apache-2.0, copyright 2026
Ahmed Bou-Rabee). The unchanged source copy has SHA-256
`91ac217febe4291bb974414a1fbe64b6e650bcbd9926a96c74d2cf2afa14c243`.

The source itself notes an earlier move from `manhattan-formalization`
(`Manhattan.Operator.Variational`). The port changes its namespace to
`SquareIce.Analysis`, adds source/license/normalization documentation, and
adds `generator`, `minus_eq_lambda_sub_generator`,
`resolventQuadratic_eq_hEnergy`, and `resolventQuadratic_lower`.
The internal energy equality in the upstream nonnegativity proof is now a
public theorem; nonnegativity is reproved from it. All other mathematical
statements and proofs are retained. `build/port.diff` records the exact diff.

## Compiled verification

Toolchain: Lean `4.33.1`, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with the installed Mathlib
through the provided `LEAN_PATH`.

From `.ultramath/smwpx53da/m1/`, the following all exited successfully:

```sh
lean ported/UpstreamDissipativeSkewOperator.lean
lean ported/SquareIce/Analysis/DissipativeSkewOperator.lean
mkdir -p build/SquareIce/Analysis
lean -o build/SquareIce/Analysis/DissipativeSkewOperator.olean \
  ported/SquareIce/Analysis/DissipativeSkewOperator.lean
LEAN_PATH="$PWD/build:$LEAN_PATH" \
  lean ported/SquareIce/Analysis/DissipativeSkewOperatorTest.lean
```

A scan finds no `sorry`, `admit`, or `axiom` token in the delivered module or
test. For `plus_bijective`, `minus_bijective`, `H_bijective`,
`resolventQuadratic_eq_hEnergy`, `resolventQuadratic_lower`,
`resolventQuadratic_nonneg`, `resolventQuadratic_le`, `variational_bound`, and
`resolventQuadratic_le_hMinusEnergy`, `#print axioms` reports exactly
`[propext, Classical.choice, Quot.sound]`. There are no added axioms or other
placeholder dependencies. The raw output is in `build/axioms.txt`.

The test constructs both the zero pair and multiplication by `i` on `ℂ` as a
nonzero skew-adjoint example. The latter explicitly checks the adjoint's
star-linear scalar convention and vanishing of the real skew quadratic form.

## What is proved

For a complete complex Hilbert space `E`, bounded `S,A : E →L[ℂ] E`, with
`S` self-adjoint and dissipative (`re ⟪Sx,x⟫ ≤ 0`) and `A† = -A`, the module
proves for every `lambda > 0`:

1. The real forms of `H = lambda I-S`, `H+A`, and `H-A` are coercive with
   constant `lambda`; consequently all three continuous linear maps are
   bijective and have bounded inverses (`plusEquiv`, `minusEquiv`, `hEquiv`).
2. If `x = (lambda I-(S+A))⁻¹ V`, the public exact energy identity is
   `re ⟪V,x⟫ = re ⟪Hx,x⟫`. Hence
   `0 ≤ re ⟪V,x⟫` and `lambda ‖x‖² ≤ re ⟪V,x⟫`.
3. Every competitor `g` obeys
   `re ⟪V,x⟫ ≤ hEnergy lambda g + hMinusEnergy (V-A g)`.
   Together with nonnegativity this is `variational_bound`; at `g=0` it gives
   the dual-energy upper bound.

All hypotheses are fields of `DissipativeSkewPair` or the standard complete
Hilbert-space assumptions. No external analytic hypothesis is hidden in a
theorem statement.

## Normalization for the paper

The forms are real parts of complex inner products, so on the paper's real
`L²` space they agree with its real inner product. With a positive gradient
operator `D`, skew-adjoint `B`, and `L_m=mI+D^*D`, set
`S=-(1/2)D^*D`, `A=-(1/2)B`, and `lambda=m/2`. Then
`minus lambda=(1/2)(L_m+B)`. For `V=F/2`, `x=(L_m+B)⁻¹F`:

- `resolventQuadratic V = (1/2)⟪F,x⟫`;
- `hMinusEnergy (F/2) = (1/2)‖L_m^{-1/2}F‖²`.

Thus the `g=0` theorem is precisely the paper's nonnormalized comparison
`R ≤ V_m`, after cancelling the common factor `1/2`. Under the Green–Kubo
stream dictionary `F=-2 Phi`, the response vector changes sign and
`resolventQuadratic Phi = (1/2) Delta_{2 lambda}`. This also explains the
factor `2` in the paper's massive-resolvent bridge.

## Remaining gaps / non-claims

This is an abstract operator interface, not a completion of `thm:main`.
It does not construct the square-ice `D`, `B`, `S`, or `A`; prove their bounded
local-model properties; instantiate their stationary `L²` space; prove the
Green–Kubo tilted-generator identity; or derive any time bound. It proves the
one-sided competitor bound and its `g=0` corollary, but not the separate exact
supremum formula `eq:lem:var`. No claim is made beyond the abstract results
listed above.
