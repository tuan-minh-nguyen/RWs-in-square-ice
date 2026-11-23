# Wide-cutoff comparison (`celwide`)

`WideInterval.lean` is a standalone Lean 4.33.1 module for the deterministic and finite-probability algebra in the proof of `celwide` in `attachments/autoformalise-the-lean-code-rnuv/main.tex`. It is not a proof of the full proposition or of `thm:main`.

## What is proved

### Hodge symbols and massive projection

* `gradientAdj_curl`, `gradientAdj_gradient`, `curlAdj_curl`, and the two `hodge_decomposition_*` theorems prove the exact gradient/curl identities from the paper.
* `laplacianSymbol_unitExp` identifies the algebraic resolvent denominator with the reviewed `Transverse.complexGradientSymbol`, namely the sum of the two squared first-difference symbols.
* `one_sub_laplacian_div` proves the massive projection identity `1-Λ/(μ+Λ)=μ/(μ+Λ)`. The factor is proved to lie in `[0,1]`; `massErrorFactor_sq_le_mu_div` gives the complementary inverse-frequency bound.
* `massiveErrorSum_le_mass` and `massiveErrorSum_le_mu_mul_inverse` integrate those pointwise bounds over arbitrary finite nonnegative spectral weights. No translation spectral measure is constructed.

### Exact stationary trial energy

* `stream_decomposition_inner` and `inner_stream_projected` prove, for a skew stream operator `K` and an orthogonal projection `Pi`, the deterministic identity
  `⟪q,K(Pi(Kq))⟫ = -‖Pi(Kq)‖²`.
* `stationaryTrialEnergy_expand` expands all linear, quadratic, cubic and quartic terms with the exact powers of `s`. The cubic term is genuinely cubic because `K (Pi (K q))` is quadratic in the stream.
* `expect_linear_terms_zero` and `expect_cubic_term_zero` prove cancellation under an arbitrary sign-reversing equivalence, without a moment bound.
* `expect_stationaryTrialEnergy_isotropic` obtains exactly
  `(1+V/s²)‖p‖²+(1-V/s²)‖q‖²+s⁻⁴ E‖K(PiKq)‖²`.
  The isotropy identities `E‖b(p)‖²=V‖p‖²` and `E‖b(q)‖²=V‖q‖²` are explicit arguments.
* `inv_one_add_eq` proves `(1+t)⁻¹=1-t+t²/(1+t)`. `reciprocal_block_le_of_quartic_bound` includes the exact quartic and reciprocal errors.

### Fixed-ratio circuits and transverse growth

* `physical_transverse_sandwich` reuses `Transverse.physicalEnergySum_bounds` to obtain `4M-δ ≤ P ≤ 4M` from a mass identification and a bound `gradientMass≤2δ`. The zero mode must be excluded on the supplied finite support.
* `circuit_band_second_moment_lower` is the full indicator/averaging argument: if the frozen coefficient energy is at least `4` on `G` and `c²≤P(G)`, then the signed band second moment is at least `4c²`. It uses the reviewed conditional-sign moment formula.
* `expect_sum_band_sq` proves exact conditional second-moment additivity for every finite pairwise-disjoint family of component bands.
* `circuitInterval_disjoint` proves disjointness for `(A·128^i,A·128^(i+1)]`, `A>0`. `sum_circuitInterval_field` identifies the sum of the first `N` bands with the single field on `(A,A·128^N]`.
* `circuit_log_second_moment_lower` consequently gives the whole-band lower bound `(c/log 128)·log((A·128^N)/A)`, given a lower bound `c` for every fixed-ratio band.
* `projectedVariance_growth_sandwich_natural_log` is the final scalar `Preg=2V` assembly. Its raw-moment, transverse, regularization-closeness and regularized-moment bounds remain separate hypotheses, with no unspecified absorption of constants.

### Neighborhood phases and final duality

* `paired_phase_discrepancy` gives the exact paired quadratic-form identity. `paired_phase_discrepancy_norm` bounds it by
  `(1/2)‖M₀-M₁‖‖z₀-z₁‖(‖z₀‖+‖z₁‖)`.
* `inv_sub_inv_add` proves `A⁻¹-(A+δ)⁻¹=δ/(A(A+δ))`, with the one-sided bound `≤δ/A²` for `A>0`, `δ≥0`.
* `dual_block_sandwich` and `wide_reference_max_error` control both scalar blocks and their maximum. The lower arguments are exactly the scalar form of `B≥S(T+δI)⁻¹S`; deriving that from the matrix-level mean-duality theorem remains an integration step.

## Deliberate remaining inputs

The module does **not** construct the square-ice opposite-circuit event, prove its probability lower bound, or prove the geometric coefficient-energy implication on it. Those appear as `G`, `hprob`, and `hG`, not as declarations of new axioms.

It also does not construct the stationary translation spectral measure, exclude its zero atom for the actual fields, identify its mass with a point second moment, prove the covariance-density bound, or evaluate the full torus integral of `(μ/(μ+Λ))²`. Finite spectral sums are proved instead. The `𝔼` notation used in the energy/circuit assembly is the exact finite uniform average interface; the general square-ice conditional law still has to be instantiated.

The boundary-cutoff potentials `v,w`, their Mikhlin `L^p` estimates, the microscopic patching estimate, the regularization errors, and the actual mean-cell variational/duality inputs remain outside this module. No `celV`, `celwideb`, `celwide`, or main-theorem statement is asserted from these missing inputs.

## Build and audit

From this directory:

```bash
export LEAN_PATH="$PWD:$(cd ../../.. && pwd)/.lake/build/lib/lean:$LEAN_PATH"
lean -o WideInterval.olean WideInterval.lean
lean Audit.lean
```

`Audit.out` records the successful axiom audit. All ten checked principal declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`; the source contains no `sorry`, `admit`, or `axiom` declarations.
