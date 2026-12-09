# Proposition 3.4: continuum estimate and logarithmic Bethe-root limit

Proposition 3.4 remains open. We have proved the quadratic estimate for the
square-ice continuum Bethe integral and existence and uniqueness of the
symmetric strictly ordered finite Bethe roots, including half filling.
We have also proved the uniform distribution-function error bound $3/(4N)$
for the finite roots and the matching constructed continuum measure.
We have proved the uniform logarithmic approximation with an explicit error
tending to zero, including half filling.
The identification with the finite-cylinder spectral free energy and the
planar probability estimates remain open obligations.

We recovered the three surviving Bethe drafts, repaired their proofs, and
continued the analytic argument. The following results are verified in Lean.
Writing $r_s(x)=\texttt{iceBetheDensity}(s,x).\texttt{toReal}$ and
$M(s)=\int_s r_s(x)\,dx$, for every measurable $s$ we proved
$$
\int_{s^c}r_s(x)\,dx=\frac23\left(\frac12-M(s)\right).
$$
We also proved existence and uniqueness of the nonnegative cutoff for every
mass in $[0,1/2)$, and the full-line bounds
$$
\frac7{36}e^{-3|x|/2}\leq r_{\mathbb R}(x)
\leq\frac7{12}e^{-3|x|/2}.
$$
Put
$$
\mathcal L(x)=\frac12\log\left(1+\frac3{4\sinh^2x}\right),
\quad
I=\int_{\mathbb R}e^{3|x|/2}\mathcal L(x)\,dx.
$$
The literal integral representative is used at zero. We proved absolute
integrability, including with the exponential weight, so $I$ is finite.
For $q\geq1$, $s=[-q,q]$, and $\delta=1/2-M(s)$, we proved
$$
0\leq\int_{\mathbb R}\mathcal L(x)r_{\mathbb R}(x)\,dx
-\int_s\mathcal L(x)r_s(x)\,dx
\leq\left(\frac{216}{7}+\frac32 I\right)\delta^2.
$$
The exact export is
`SquareIce.SixVertexBethe.iceBethe_continuum_freeEnergy_quadratic`.
Its only hypothesis is `1 <= q`; the densities, normalization, integrability,
comparison estimates and shared constant are proved in its dependencies.

The driving coefficient is
$$
\xi(x)=\frac{\sqrt3}{\pi(1+2\cosh(2x))}.
$$
We proved directly that its mass is $1/3$ and that
$$
\int_{\mathbb R}\xi(x)e^{3x/2}\,dx=1.
$$
Using this critical moment, we computed the correction to convolution with
$e^{-3|x|/2}$, bounded that correction by multiples of $\xi(x)$, and proved
the exponential density bounds. Using the density comparison and the exact
omitted-mass identity, we then proved the quadratic integral estimate.

The equation and normalization are the square-ice specializations at
`zeta = 2*pi/3` of Duminil-Copin, Kozlowski, Krachun, Manolescu and
Tikhonovskaia, [arXiv:2012.11675v2](https://arxiv.org/abs/2012.11675v2),
equations (15)--(16), (22), (58), (60), and Appendix A. The citation specifies
the intended objects. The modules below contain proofs of the continuum
statements listed here.

## Verified modules

| Module under `SquareIce/` | Verified content |
| --- | --- |
| `SixVertexBetheWeight.lean` | Driving coefficient, integrability and mass `1/3` |
| `SixVertexBetheDensity.lean` | Series solution, integral equation, monotonicity, boundedness and full-line mass `1/2` |
| `SixVertexBetheComparison.lean` | Nested rapidity-set and tail comparisons |
| `SixVertexBetheMass.lean` | Continuity and existence of a finite cutoff |
| `SixVertexBetheNormalization.lean` | Exact omitted-mass identity and unique cutoff |
| `SixVertexBetheLogWeight.lean` | Logarithmic integrability, derivative, capped function and cutoff estimates |
| `SixVertexBetheCriticalMoment.lean` | Critical hyperbolic-cosine and exponential moments |
| `SixVertexBetheDrivingBounds.lean` | Translated driving bounds and correction estimates |
| `SixVertexBetheExponentialConvolution.lean` | Exact convolution correction |
| `SixVertexBetheDensityExponential.lean` | Two-sided exponential density bounds |
| `SixVertexBetheTailExponential.lean` | Mass-deficit and density-difference estimates |
| `SixVertexBetheQuadratic.lean` | Quadratic continuum free-energy integral estimate |
| `SixVertexBetheFiniteRoots.lean` | Existence, uniqueness, symmetry and strict ordering of finite roots |
| `SixVertexBetheCDFComparison.lean` | Phase-integral comparison by distribution functions, with coefficient `1/3` |
| `SixVertexBetheCounting.lean` | Empirical measure and clipped counting-function error `1/(2N)`, root separation and logarithmic-factor bound |
| `SixVertexBetheContinuumCounting.lean` | Continuum measure, symmetry, derivative equation and clipped distribution identity |
| `SixVertexBetheCondensation.lean` | Uniform distribution-function error `3/(4N)` in every sector |
| `SixVertexBetheLogIntegral.lean` | Uniform logarithmic approximation with an explicit error tending to zero |

## Finite Bethe roots

For $N>0$ and $2n\leq N$, write

$$
\Phi(x)=\frac{1}{\pi}\arctan\!\left(\frac{\tanh x}{\sqrt3}\right).
$$

We proved that there is a unique $\lambda\in\mathbb R^n$ such that

$$
N\Phi(\lambda_i)+\sum_{j=0}^{n-1}\Phi(\lambda_i-\lambda_j)
=i-\frac{n-1}{2},\quad 0\leq i<n.
$$

Moreover, $\lambda_i<\lambda_j$ for $i<j$ and
$\lambda_{n-1-i}=-\lambda_i$. The exact exported declaration is
`SquareIce.SixVertexBethe.existsUnique_symmetric_strictMono_iceBetheRoots`.
No root existence, interlacement, eigenvalue, or convergence assumption
occurs in this theorem.

Writing $\Psi(x)=\int_0^x\Phi(t)\,dt$, we minimize the Yang--Yang action

$$
S(\lambda)=\sum_i\Psi(\lambda_i)
+\frac{1}{2N}\sum_{i,j}\Psi(\lambda_i-\lambda_j)
-\frac1N\sum_i\left(i-\frac{n-1}{2}\right)\lambda_i.
$$

For $n>0$, we prove a bound $S(\lambda)\geq c\lVert\lambda\rVert-B$
with $c>0$ and finite $B$. In particular, half filling is included.
At a minimum we differentiate each one-dimensional variation.
For uniqueness, we compare the equations at an index maximizing the
difference of two solutions. Using uniqueness and reflection, we establish
symmetry. Comparing two equations, we establish strict ordering.

Source: [Duminil-Copin, Kozlowski, Krachun, Manolescu and Tikhonovskaia,
arXiv:2012.11675v2](https://arxiv.org/abs/2012.11675v2), equations (10), (19),
Appendix A.1, and Section 3.1, Remark 13. We specialize to square ice, where
the normalized interaction phase is $-\Phi$.

### Quantitative condensation

For every $N>0$ and $2n\leq N$, we construct the finite roots above and a
rapidity set $s$ with $M(s)=n/N$. At half filling we take $s=\mathbb R$;
otherwise we take the unique nonnegative cutoff $q$ with
$s=[-q,q]$ and $M(s)=n/N$. Write

$$
\mu_{N,n}=\frac1N\sum_{i=0}^{n-1}\delta_{\lambda_i},
\quad \nu_s(dy)=\mathbf1_s(y)r_s(y)\,dy.
$$

We proved

$$
\sup_{t\in\mathbb R}\left|
\mu_{N,n}(({-\infty},t])-\nu_s(({-\infty},t])
\right|\leq\frac{3}{4N}.
$$

The exact exported declaration is
`SquareIce.SixVertexBethe.exists_iceBetheRoots_quantitative_condensation`.
It assumes only $N>0$ and $2n\leq N$. Both the roots and the normalized
continuum measure are constructed. The audit also checks this statement
with the continuum distribution written as its literal density integral.

We prove the clipped counting-function error $1/(2N)$ directly from the
ordered roots and the exact finite equations. For two finite measures of
the same mass, we prove the phase-integral bound by one third of their
uniform distribution-function difference. We prove the continuum clipped
counting identity for both finite symmetric intervals and the full line.
For the uniform difference $D$ we then have
$D\leq 1/(2N)+D/3$, and hence $D\leq 3/(4N)$.

This is a direct distribution-function form of quantitative condensation
for the square-ice equations in arXiv:2012.11675v2, (15), (16), and (19).
The logarithmic approximation below addresses the singular expression.
The transfer-matrix eigenvalue identification remains open.

We also proved, for the same actual finite roots,

$$
\lambda_j-\lambda_i\geq\frac{j-i}{N+n},\quad i\leq j.
$$

Every nonzero root satisfies
$|\lambda_i|\geq1/(2(N+n))$. When $n$ is even, all roots are nonzero.
For every root, including the assigned value of the logarithmic function
at zero, we proved

$$
\frac12\log\left(1+\frac{3}{4\sinh^2\lambda_i}\right)
\leq\log(2(N+n)).
$$

The last formula is interpreted using the same real-valued representative
at zero as in the continuum theorem. When $n$ is even, we establish that
the zero value is never evaluated. Using these bounds and the distribution-function estimate, we prove
the logarithmic approximation below. The root bounds remain in the
existing counting module.

### Logarithmic approximation

For every $N>0$ and $2n\leq N$, we construct the roots and matching set $s$
above and prove

$$
\left|\frac1N\sum_{i=0}^{n-1}\mathcal L(\lambda_i)
-\int_s r_s(y)\mathcal L(y)\,dy\right|\leq E_N,
$$

where

$$
E_N=\frac32\int_{-1/(2N)}^{1/(2N)}\mathcal L(y)\,dy
+\frac5{2N}\log(6N),\quad E_N\longrightarrow0.
$$

The exact exports are `exists_iceBetheRoots_log_integral` and
`exists_iceBetheRoots_logarithmic_limit` in `SquareIce.SixVertexBethe`.
The latter constructs roots and matching sets along every sequence of
positive widths tending to infinity with $2n\leq N$. No root-existence or
logarithmic-convergence hypothesis occurs in either theorem.

We cap the logarithmic function at $a=1/(2(N+n))$. Using Fubini and the
positive derivative factor, we bound the capped integral difference by
twice the distribution-function error times $\mathcal L(a)$. Using root
separation, we prove that the empirical cap error is at most
$\mathcal L(a)/N$, accounting for a possible single zero root in odd
sectors. We bound the continuum measure by $3/2$ times Lebesgue measure.
Using absolute integrability and dominated convergence, we prove $E_N\to0$.
For even $n$, every root is nonzero. For odd $n$, the literal representative
has $\mathcal L(0)=0$; this remains an approximation theorem for that
representative, not a transfer-eigenvalue formula.

We centralized the logarithmic function, its measurability and derivative
in the existing logarithmic module and reused these facts in its old
integrability proofs.

We removed an unused action-term lemma and an unused local positivity
proof. We now share the real driving bound across the real and nonnegative
extended-real proofs. We factored the repeated Fubini integrability proof,
measure-integral conversion, and symmetric-interval membership check.

## Validation and recovery

Validation used Lean 4.33.1 and the unchanged Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`:

```
lake build SquareIce.SixVertexBetheLogIntegral SquareIce.SixVertexBetheQuadratic
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexBetheNormalizationAudit.lean
```

The focused audit checks 151 public declarations and twelve explicit final
signatures, including the quadratic, finite-root, quantitative-condensation, root-separation
and logarithmic-limit theorems.
Only `propext`,
`Classical.choice`, and `Quot.sound` occur in their axiom reports. The eighteen
modules were scanned for placeholders, custom axioms, unsafe declarations,
and resource-limit overrides; none occur. The audit is registered in
`scripts/verify_square_ice_additions.py`. No full repository build or complete
audit registry was rerun in the restored checkout.

The counters below refer only to these eighteen Bethe modules:

```
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0 (no frozen manuscript root was closed)
```

The previous checkout was absent from its recorded path. The restored source
combines the saved archive, the relevant committed cylinder files from
`6575759dd919e865bef0bdb8083c1105ca9f69e7`, and the surviving temporary drafts.
This is a partial recovery. We preserved all surviving originals separately
before repairing them; we have not established that all earlier uncommitted
files were recovered.

## Remaining obligations for Proposition 3.4

The continuum quadratic integral estimate and finite-root existence,
uniqueness, symmetry, strict ordering, quantitative condensation and the
uniform logarithmic approximation above are proved. To finish
Proposition 3.4, we still need:

- the Bethe eigenvector construction, nonvanishing and identification of
  the dominant transfer-matrix eigenvalue;
- the identification of the logarithmic Bethe expression with the spectral
  expression and the width-dependent cylinder free-energy bound;
- the construction of many alternating height crossings from the verified
  two-level cylinder comparison, as in DCKMO Section 4.1;
- the uniform planar high-height circuit estimate used in DKKLM (295);
- the buffered, exterior-conditioned rectangle estimate of DKKLM Lemma 19.1
  and its application to the quadratic arm estimate.

The continuum, condensation and logarithmic-approximation theorems do not discharge
these spectral and planar
probability obligations.
