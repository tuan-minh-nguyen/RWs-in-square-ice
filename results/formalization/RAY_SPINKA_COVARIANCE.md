# Finite two-region covariance from the Ray–Spinka coupling

## Result

`RaySpinkaCovariance.lean` supplies the bounded-observable covariance step after
an explicit finite coupling. It defines finite-PMF `expect`, real `probability`,
and `covariance`, proves the PMF map/normalization lemmas, and identifies
`probability μ S` with `(μ.toOuterMeasure S).toReal`.

For a finite `Ω`, `μ γ : PMF` on `Ω` and `Ω × Ω`, observables `F H`, and a
successful event `S`, the exact identity proved is
\[
 \operatorname{Cov}_\mu(F,H)
 = \mathbb E_\gamma[(F(z_1)-F(z_2))H(z_1)].
\]
It requires the first marginal `γ.map Prod.fst = μ` and the cross-factorization
\(\mathbb E_\gamma[F(z_2)H(z_1)]=\mathbb E_\mu F\,\mathbb E_\mu H\).
If `|F| ≤ A`, `|H| ≤ B`, and `F(z₁)=F(z₂)` on `S`, then
\[
 |\operatorname{Cov}_\mu(F,H)| \le 2AB\,\mathbb P_\gamma(S^c).
\]
`covariance_abs_le_of_success_ge` gives the equivalent bound
\(2AB(1-\delta)\) from \(\delta\le\mathbb P_\gamma(S)\).

The regional theorem uses finite restriction types `I O` and maps
`inner : Ω → I`, `outer : Ω → O`. Its independence hypothesis is exactly
\[
 \operatorname{IndepFun}(\mathrm{inner}\circ\mathrm{snd},
                          \mathrm{outer}\circ\mathrm{fst};\gamma),
\]
not independence of the original inner and outer observables. The helper
`cross_factorization_of_indepFun_regions` consumes only the exact expectation
identity for the inner observable on the second marginal; a full second
marginal equality is needed only by the convenience wrapper. The failure and
success regional theorems bound covariance of `f ∘ inner` and `h ∘ outer` by
`2ABε` and `2AB(1-δ)` respectively.

These are genuine finite probability inequalities on the supplied PMFs. The
restriction types `I O` can be built from the existing
`FiniteColoringModel.Coloring`, and `μ` can be `squareLatticeUniformLaw`. No
new Gibbs measure or stochastic dynamics is defined.

## Source correspondence checked

* Nguyen `attachments/autoformalise-the-lean-code-rnuv/main.tex`, around
  `celcoupl` and `celmix`: compare the diagonal observable through the coupled
  copy and then apply moment estimates on the disagreement event. The inner
  region can be an entire `Q_r`; the exterior observable remains on the first
  coordinate.
* G. Ray and Y. Spinka, *Proper 3-colorings of Z² are Bernoulli*,
  [arXiv:2004.00028v1](https://arxiv.org/abs/2004.00028v1), Section 4.2. In the
  v1 TeX source, Step 3 samples `h,h'` from their single common distribution
  when the explored boundary conditions agree. The paragraph immediately after
  the all-vertices-in-parallel construction proves independence of `f'` from
  `f` on the exterior `D \ Λ_n`. My coordinated `IndepFun` hypothesis encodes
  that property, rather than postulating independence of arbitrary regions.
* The existing `RaySpinkaFinite.lean` supplies successful-fiber marginal and
  agreement lemmas. `probability_eq_toOuterMeasure_toReal` uses the same PMF
  outer-measure normalization. This module does not re-prove those accepted
  fiber results.

## What is not proved

This is **not** `celmix`, a power-law mixing rate, or an infinite-volume limit
result. The following inputs remain:

1. The explored coupling with the actual first marginal and reconstructible
   inner expectation law, together with its coordinated exterior-independence
   property.
2. Common-region agreement on the actual `Q_r` event and a quantitative
   failure estimate, from Ray–Spinka loop exploration, absolute-height FKG,
   the (4.7)–(4.8) depth/success estimates, and their geometric hypotheses.
3. For `celmix` itself, Hölder and the `L^q` moment bookkeeping giving
   exponent `α(1-2/q)` for `q>2`, then the local-arrow enlargement and fixed
   conditional phase. My `2AB` estimate is the bounded case only.
4. Passage from finite-domain couplings to the plane, and identification of
   the independently color-shifted square-ice height law with Ray–Spinka's
   infinite-volume law.
5. Everything downstream in the cell comparisons and `thm:main`.

No disagreement rate is inferred from an event having probability zero on one
successful fiber, and no independence at zero separation or between arbitrary
region geometries is assumed.

## Files and integration

The source and audit are self-contained in this member directory. For
integration, copy `RaySpinkaCovariance.lean` to
`SquareIce/Probability/RaySpinkaCovariance.lean`, change the audit import to
`SquareIce.Probability.RaySpinkaCovariance`, and add the root import using the
coordinator's normal process. No coordinator-owned file was edited.

From the project root, the exact local verification commands are:

```bash
export LEAN_PATH="$PWD/.ultramath/smwq1kjtr/m5:$PWD/.lake/build/lib/lean:$LEAN_PATH"
lean -o .ultramath/smwq1kjtr/m5/RaySpinkaCovariance.olean \
  .ultramath/smwq1kjtr/m5/RaySpinkaCovariance.lean
lean .ultramath/smwq1kjtr/m5/RaySpinkaCovarianceAudit.lean
```

Verification used Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
Compilation succeeds. The build log has only style/unused-argument linter
warnings, no errors. `RaySpinkaCovariance.audit.log` audits all 17 central
declarations: every one depends only on `propext`, `Classical.choice`, and
`Quot.sound`. A source scan finds no `sorry`, `admit`, custom `axiom`,
`unsafe`, `native_decide`, or `sorryAx`.
