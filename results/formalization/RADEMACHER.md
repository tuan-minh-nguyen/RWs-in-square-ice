# Finite component signs and sharp Khintchine bounds

## Deliverable

Use **`Rademacher.lean`**. It is self-contained apart from Mathlib and has no local imports or project dependencies. The older `ComponentSigns.lean` and `KhintchineCoefficient.lean` are only the intermediate checkpoint announced on the board; do not copy them together with `Rademacher.lean`, since their declarations are duplicated in the final file.

From the repository root, the exact tested command is:

```bash
lean .ultramath/smwpwshfn/m5/Rademacher.lean
```

It exits 0 with linter/deprecation warnings only; see `compile.log`. For integration, the same file may be copied to a project module such as `SquareIce/ComponentSigns.lean` without changing its proofs.

The placeholder scan finds no `sorry`, `admit`, or `axiom`. `axiom-audit.log` audits 11 central declarations: all use only `propext`, `Classical.choice`, and `Quot.sound`; none uses `sorryAx`. Final source metadata:

```text
799 lines
SHA256 b8b301a27a0e7a7e843fade09a84505e7c6d28ec59d2320cc6e981a42b7b09c0
```

## Model and notation

Geometry and coefficients are fixed. For a finite component index set `s`, real coefficients `a`, and independent Boolean signs `ε`,

```lean
band s a ε   = ∑ i ∈ s, a i * spin (ε i)
energy s a   = ∑ i ∈ s, (a i)^2
oddDF p      = (2*p - 1)‼
```

`spin true = 1` and `spin false = -1`. Expectations are Mathlib's finite uniform `Finset.expect`, not a measure-theoretic conditional expectation. `oddDF 0 = 1` implements `(-1)!! = 1`; for positive `p` it is exactly `(2p-1)!!`.

## Proved results and paper correspondence

### Conditional sign law and centering

* `expect_pi_prod` factorizes every coordinatewise product over a finite product sign space.
* `expect_monomial` gives, for every exponent function `m`, the exact average of `∏ i, spin(ε i)^(m i)` as `∏ i, if Even (m i) then 1 else 0`.
* `expect_finset_monomial` is the selected-component form used after the augmented conditioning in `relspin`: the average is the indicator that all selected exponents are even. It does not need the paper's positive-exponent hypothesis.
* `expect_band_zero`, `expect_spin_pair`, and `expect_band_sq` prove centering, sign orthonormality, and the exact second moment `energy s a`.
* `expect_band_mul` identifies every two-band product moment as the sum of `a i * b i` over `s ∩ t`.
* `expect_band_mul_eq_zero` and `expect_disjoint_bands_mul` prove the cancellations used behind the cutoff covariance range. The former directly covers potentials which cannot be nonzero simultaneously, without requiring disjoint index sets.

These correspond to `eq:full.plane.component.sign.law`, the explicit product-sign formula after `relspin`, and the conditional covariance formula in `cor:cutoff.conditional.covariance.range`.

### Arbitrary-observable factorization for disjoint scalar bands

`expect_disjoint_band_observable_mul` proves, for **every** `F G : ℝ → ℝ` and disjoint component sets,

```text
E[F(band s a) * G(band t b)] = E[F(band s a)] * E[G(band t b)].
```

`splitSigns`, based on `Equiv.sumCompl`, separates signs on `s` from all remaining signs; the evaluation lemmas and marginal averages are proved. This is genuine binary independence of the two scalar finite-band random variables in the finite uniform model, not just zero covariance. It is not yet a packaged theorem about the joint law of infinitely many face evaluations or a `ProbabilityTheory.IndepFun` statement.

### Exact Khintchine bound used in `prop:band.moments`

`expect_band_pow_two_mul_le` proves for every finite band and every natural `p`:

$$\mathbb E_\varepsilon\!\left[(\operatorname{band} s a)^{2p}\right]
 \le (2p-1)!!\,(\operatorname{energy} s a)^p.$$

The full-index-type form is `expect_band_univ_pow_two_mul_le`; arbitrary bands follow by zero-extending coefficients. The proof is not an appeal to an unformalized Khintchine theorem:

1. `expect_add_spin_pow_two_mul` expands a fresh-sign even power and retains even binomial indices by an explicit finite-sum bijection.
2. `Fintype.induction_empty_option` adds one independent coordinate at a time.
3. `choose_two_mul_mul_oddDF` proved the sharp coefficient identity

   $$\binom{2(k+q)}{2k}(2q-1)!!(2k-1)!!
     = \binom{k+q}{k}(2(k+q)-1)!!.$$

4. `choose_two_mul_oddDF_le` drops a factor at least one, and the remaining sum is exactly the binomial expansion of the updated energy.

No larger replacement constant is hidden. For `p = 1`, this agrees with `expect_band_sq`.

### Cutoffs and masking

* `band_union` and `band_sdiff` prove the finite-set algebra behind `h_{≤L} - h_{≤R} = ψ_{R,L}`.
* `band_eq_ite_of_unique` isolates the unique component contributing on a local edge.
* `band_eq_masked_gradient` gives the corresponding masked identity `band = if c ∈ s then g else 0`, where `g = a c * spin(ε c)`.
* `abs_band_le_one_of_masked_gradient` derives the unit bound when `|g| ≤ 1`.

These are the algebraic content of `eq:masked.gradient.identity` and its unit bound once the component-gradient proposition has supplied the unique active component.

## Source checks

The checked formulas are mutually consistent. In particular, the sharp coefficient identity verifies the paper's Khintchine constant rather than merely its scaling. The covariance argument is also correct: a component contributing at both `x` and `y` has both points in its filled set, hence `|x-y|∞ ≤ r(C)-1 < L` when `r(C) ≤ L` and `|x-y|∞ > L`. No error in these source formulas was found.

## Remaining dependencies / non-claims

This file does **not** prove or assume any of the following:

1. The DKKLM square-ice spin representation, almost-sure bounded components, or their conditional independent-spin law under the infinite-volume Gibbs measure.
2. Existence, uniqueness, values `{0,1,2}`, filled-set support, nesting, radii, or tails of the actual component potentials `χ_C`.
3. The passage from this finite `Finset.expect` model to conditional expectations on `mathscr T`/`mathscr G`, including all limiting and measurability arguments for infinitely many components.
4. The joint process law of the fields on all faces, or a packaged `k`-fold/`ProbabilityTheory.IndepFun` version. Only the full coordinate sign law and binary scalar-band observable factorization are formalized here.
5. The outer geometry/mixing estimates for `S_I(x)`, dyadic counts, exponential tails, Minkowski/Jensen steps, and hence the final unconditional `C_p J(R,L)^p` and logarithmic cutoff-moment bounds.
6. Any generator, resolvent, finite-cell, multiplier, displacement, or main-theorem estimate.

Thus the reusable completed dependency is the exact **fixed-finite-geometry Rademacher layer**, including sharp even moments and binary independence. It is not a substituted square-ice model and not a proof of `thm:main`.
