# Massive multiplier / heat-kernel track (member m4)

## Scope and outcome

These five modules prove the deterministic heat-kernel and time-integration
parts of `lem:mult` in Lean 4.33.1, without `sorry` or custom axioms. They do
**not** prove `thm:main`, all of `lem:mult`, the discrete Mikhlin theorem, or
Coifman--Weiss transference. In particular, the `hcenter` and `hP` premises of
`DoubleHeat.lean` are left visible: they are precisely the Fourier/semigroup
identification steps still needed to instantiate the general heat estimates.

## Exact checked results

* `MassiveHeat.lean`
  * `hasSum_abs_adjacent_differences`: if `f : ℤ → ℝ` is summable, even, and
    nonincreasing on `ℕ`, then
    `Σ_k |f(k+1)-f(k)| = 2 f(0)` (and the series is summable).
  * `integrable_firstDifferenceWeight` and
    `integral_firstDifferenceWeight_le_sqrt`: for `μ>0`,
    `∫_(0,∞) exp(-μs)(1+s)^(-1/2) ds ≤ √(π/μ)`.
    The proof uses the exact Gamma integral with parameter `1/2`.
  * `integrable_secondDifferenceWeight` and
    `integral_secondDifferenceWeight_le`: for `μ>0`,
    `∫_(0,∞) exp(-μs)(1+s)⁻¹ ds ≤ μ⁻¹`; in particular it is finite.

* `ReturnAmplitude.lean`
  * Defines the actual normalized Fourier integral
    `R(s)=(2π)⁻¹∫_(-π)^π exp(-2s(1-cos θ)) dθ`.
  * `returnAmplitude_le_two_div_sqrt_one_add`: `R(s) ≤ 2/√(1+s)` for `s≥0`.
    The proof uses Jordan's cosine inequality and the Gaussian integral, not
    a named local-CLT statement.

* `DiscreteConvolution.lean`
  * Constructs convolution of summable real sequences on any additive
    commutative group and proves summability, absolute summability, and the
    `ℓ¹` Young inequality.
  * Proves both translation-distribution identities and the exact identity
    `D_b D_a (H*H) = (D_a H)*(D_b H)`.
  * `tsum_abs_difference_neg`: opposite steps have the same absolute `ℓ¹`
    sum, without an evenness assumption.

* `ProductHeat.lean`
  * Factors the two coordinate product-kernel first-difference sums exactly.

* `DoubleHeat.lean`
  * Defines `CardinalDirection`, exactly the four vectors in the paper's
    `𝒰={e₁,-e₁,e₂,-e₂}`.
  * `tsum_abs_product_difference_direction_le`: for a normalized even
    one-dimensional kernel nonincreasing on `ℕ`, all four first differences
    of its two-dimensional product are at most `4/√(1+s)`, once its center is
    identified with `R(s)`.
  * `summable_and_tsum_abs_double_product_difference_le`: if `P=H*H`, all 16
    ordered second differences are absolutely summable and bounded by
    `32/(1+s)`. The computation is
    `(4/√(1+s/2))²=16/(1+s/2)≤32/(1+s)`.

## Precise remaining decomposition

### A. Instantiating the classical one-dimensional walk

Let `p_s(k)=exp(-2s) I_|k|(2s)`, as in the paper. To use the endpoint theorem in
`DoubleHeat.lean` one must still formalize the following one-variable facts:

1. Definition/convergence of the modified Bessel series and normalization of
   `p_s`.
2. Order monotonicity `I_(n+1)(x)≤I_n(x)` for `x≥0`. This is a genuine
   classical statement: NIST DLMF §10.37, paragraph 2 states that for fixed
   `x>0`, `I_ν(x)` is decreasing in `ν`. The present files do not import it as
   a theorem. A termwise-ratio argument is invalid for large `x`.
3. `p_s(0)=R(s)`. This is the `k=0` Fourier-inversion/Jacobi--Anger
   identification; DLMF 10.35.2 gives
   `exp(z cos θ)=I_0(z)+2Σ_(k≥1) I_k(z)cos(kθ)`.
4. The product semigroup `p_(s/2)(x)p_(s/2)(y)` convolution-square identity.
   DLMF 10.35.1 gives the Laurent generating function
   `exp(z(t+t⁻¹)/2)=Σ_(m∈ℤ)t^m I_m(z)`; the remaining work is absolute
   summation, coefficient extraction, and two-dimensional product
   convolution. The `hP` premise in `DoubleHeat.lean` isolates exactly this
   identity, not its desired `ℓ¹` consequence.

The order-monotonicity and generating-function statements above are sources,
not Lean dependencies or asserted axioms.

### B. The separate `L^p` multiplier and transference input

The heat estimates do not replace the Mikhlin/transference argument for
`eq:mul1` and `eq:mul2`.

* B. Amri and K. Kerfaf, *On the translation invariant operators on
  `ℓ^p(ℤ^d)`*, arXiv:1901.02924v1 (2019), Theorem 2.8, assumes boundedness,
  `C^(d+1)` off lattice points, and, near zero,
  `|∂^α m(ξ)|≤C|ξ|^(-|α|)` for `|α|≤d+1`. In dimension two this requires
  third derivatives. It was checked against the primary preprint, not merely
  its abstract. Published version: J. Pseudo-Differ. Oper. Appl. 11 (2020),
  631--646, DOI 10.1007/s11868-019-00302-5.
* Still to prove for the actual symbols are those derivative estimates and a
  finite-linear-combination decomposition into second differences of the
  massive Green kernel.
* R. R. Coifman and G. Weiss, *Transference methods in analysis*, CBMS 31
  (1977), must then be transferred to the actual augmented measure-preserving
  `ℤ²` action. No arbitrary `StationaryModel` witness is accepted as a
  substitute for constructing that square-ice action.
* The final identification of the `ℓ¹` coefficient sequence with `K_{μ,i}`,
  vector-valued convergence in `L^p`, and assembly with the finite-band
  stream are not claimed here.

## Source/version/license note

No third-party Lean code was ported. The proofs were written against the
installed Mathlib/Lean 4.33.1 API. The external sources above are used only to
name mathematical gaps precisely. arXiv displays a perpetual non-exclusive
license for arXiv:1901.02924; DLMF pages consulted were version 1.2.8 (release
2026-09-15). No source code is redistributed in this directory.

## Rebuild

From `.ultramath/smwpz7vmp/m4`:

```bash
./build.sh
```

`HeatMultiplier.lean` is the self-contained concatenation of all five modules.
The build compiles it and `Main.lean`, then runs `Audit.lean`; `build.log`
records the successful run and the standard-only axiom reports. The modular
sources remain beside it for review.
