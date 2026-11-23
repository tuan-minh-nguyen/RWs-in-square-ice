# Heat-center handoff

## Proved result

`HeatCenter.lean` proves, in `SquareIce.MassiveHeat`,

```lean
theorem classicalWalkKernel_zero_eq_returnAmplitude (s : ℝ) :
    classicalWalkKernel s 0 = returnAmplitude s
```

This uses the canonical `classicalWalkKernel` from
`SquareIce/Analysis/ModifiedBesselOrder.lean` and the actual normalized
Fourier integral `returnAmplitude` from `SquareIce/Analysis/HeatMultiplier.lean`.
It therefore discharges the `hcenter` input appearing in
`HeatMultiplierAdapter.lean` once this module is imported and the theorem is
applied.  The stronger all-real statement includes the required range `s ≥ 0`.

The supporting exact identities are:

* `cosineMoment_even` and `cosineMoment_odd`:
  `∫[-π,π] cos^(2j) = 2π (2j)! / (4^j (j!)^2)` and every odd moment is zero;
* `hasSum_integral_expCosTerm`: dominated termwise integration of the
  exponential series, with the explicit constant majorant `|2s|^n / n!`;
* `integral_exp_two_mul_cos`:
  `∫[-π,π] exp(2s cos θ) = 2π I_0(2s)`;
* `modifiedBesselI_zero_eq_cosineAverage`: the same identity with the exact
  `(2π)⁻¹` normalization;
* `returnAmplitude_eq_exp_mul_modifiedBesselI`:
  `returnAmplitude s = exp(-2s) I_0(2s)`.

The proof evaluates `Real.integral_cos_pow` directly, splits the summed
integrals using `HasSum.even_add_odd`, and cancels the nonzero factorials.  It
does **not** assume Fourier inversion, insert a complex exponential into the
real Laurent theorem, use numerical evidence, or introduce a second Bessel or
walk-kernel definition.

## Source fidelity

Nguyen's `attachments/autoformalise-the-lean-code-rnuv/main.tex`, in the proof
of `lem:mult` around lines 1729--1740, defines
`p_s^(1)(k) = exp(-2s) I_|k|(2s)` and invokes the Fourier integral at `k = 0`
for the upper bound.  This file proves that invoked center identification for
the repository's exact definitions.  It does not assert the remaining `ℓ¹`,
semigroup, Mikhlin, or transference arguments from that paragraph.

The recurrence used is the installed Mathlib declaration `integral_cos_pow`
from `Mathlib/Analysis/SpecialFunctions/Integrals/Basic.lean`; its exact
statement was checked against the Lean 4.33.1 environment.  Series interchange
uses `intervalIntegral.hasSum_integral_of_dominated_convergence`, with all
measurability, domination, summability, integrability, and pointwise-sum
premises proved in the file.

## Verification

From the repository root, no coordinator-owned file needs modification:

```bash
cd .ultramath/smwq1kjtr/m8
ROOT=$(cd ../../.. && pwd)
LEAN_PATH="$ROOT/.lake/build/lib/lean:$LEAN_PATH" lean HeatCenter.lean
```

The checked output is saved in `HeatCenter.verify.log`.  Lean is 4.33.1
(commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).  The five axiom audits in
the source each report only `propext`, `Classical.choice`, and `Quot.sound`.
There are no `sorry`, `admit`, or custom `axiom` declarations.  The file also
compiles with the default heartbeat limit.

## Remaining inputs / non-claims

There is no remaining mathematical input for the center identity itself.
Coordinator integration still requires adding this as a project module/import;
that has deliberately not been done here.  The subsequent adapter estimate can
then use `classicalWalkKernel_zero_eq_returnAmplitude` as `hcenter`.

Still open and not addressed: the actual half-time convolution/semigroup
identity and hence product `hP`, third-order symbol bounds, discrete Mikhlin,
augmented-action transference, all cell/probabilistic arguments, and `thm:main`.
The Skellam Laurent/characteristic module is not duplicated or modified here.
