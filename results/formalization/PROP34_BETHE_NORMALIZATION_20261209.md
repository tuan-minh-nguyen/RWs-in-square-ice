# Proposition 3.4: cylinder estimates and cluster exploration

Proposition 3.4 remains open. The square-ice cylinder estimate of Duminil-Copin,
Karrila, Manolescu and Oulamara, Proposition 4.1, has now been proved with
an explicit finite-width error for even level spacing at least two. It
applies to the actual balanced cylinder law with prescribed, cyclically
ordered starts. We construct the finite Bethe roots, identify the largest
row eigenvalue and prove the quadratic comparison in every feasible even
sector. We then prove the two-level estimate, rotation, cluster revelation,
and the alternating crossing estimate. We further prove the exact conditioning and product formula after revealing
the zero-crossing clusters. The high crossings lie in distinct components.
In at least half of those components, every one of six prescribed rows has
at most $12W/n$ faces, where $W$ is the width and $n$ is the number of high
crossings. We also construct the planar lift of the unrevealed and adjacent
fixed faces and identify the exact component height law on its edge boundary.
The planar circuit and buffered rectangle estimates remain open.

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
| `SixVertexBetheQuadratic.lean` | Quadratic continuum estimate for every nonnegative cutoff, with an explicit positive constant |
| `SixVertexBetheFiniteRoots.lean` | Existence, uniqueness, symmetry and strict ordering of finite roots |
| `SixVertexBetheCDFComparison.lean` | Phase-integral comparison by distribution functions, with coefficient `1/3` |
| `SixVertexBetheCounting.lean` | Empirical measure and clipped counting-function error `1/(2N)`, root separation and logarithmic-factor bound |
| `SixVertexBetheContinuumCounting.lean` | Continuum measure, symmetry, derivative equation and clipped distribution identity |
| `SixVertexBetheCondensation.lean` | Uniform distribution-function error `3/(4N)` in every sector |
| `SixVertexBetheLogIntegral.lean` | Uniform logarithmic approximation with an explicit error tending to zero |
| `SixVertexBethePhaseBridge.lean` | Equality of the real momentum and normalized square-ice phase |
| `SixVertexBethePerron.lean` | Positive eigenvector from the constructed roots, including half filling |
| `SixVertexBetheTransferBridge.lean` | Exact equality of the two unit-weight row matrices, arrow-reversal equivalence and complementary-sector spectral symmetry |
| `SixVertexBetheSpectral.lean` | Dominant-eigenvalue identification and lower bound `2` |
| `SixVertexBetheSpectralLog.lean` | Exact logarithmic spectral formula and uniform continuum approximation |
| `SixVertexBetheFreeEnergy.lean` | Finite-width quadratic comparison for every feasible even sector, with explicit error |
| `SixVertexCylinderBetheFreeEnergy.lean` | Actual cylinder partition-ratio bound and positive two-level crossing probability estimate |
| `SixVertexCylinderHeightOrder.lean` | Exact finite height/arrow correspondence, conditioned boundary comparison and reflection inequality |
| `SixVertexCylinderRootedLevels.lean` | Rotation bijection, transport of level crossings and the fixed-root count bound |
| `SixVertexCylinderClusterRevelation.lean` | Actual low-cluster revelation identity, boundary heights and exact conditional reflection |
| `SixVertexCylinderClusterCrossings.lean` | Preservation of revealed walks, reflected crossings, and the root-cluster involution on actual ice configurations |
| `SixVertexCylinderIntermediateLevels.lean` | Intermediate crossing with start strictly inside the prescribed bottom interval |
| `SixVertexCylinderAlternatingCrossings.lean` | Iterated reflection, distinct cyclically ordered starts, and the count on actual ice configurations |
| `SixVertexCylinderAlternatingBethe.lean` | Exponential lower bounds for the alternating event and the product after revealing the zero-crossing clusters |
| `SixVertexCylinderDomainProduct.lean` | Exact bijection and local admissibility of exterior-conditioned component heights |
| `SixVertexCylinderAlternatingExploration.lean` | Choice of a realized exploration and the conditional product over unrevealed components |
| `SixVertexCylinderClusterSeparation.lean` | Distinct high-crossing components, product indexed by their starts, row widths and planar lift |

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
The dominant-eigenvalue identification for even sectors is proved below.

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

### Spectral identification and finite-width comparison

Write $\rho_{N,n}=\texttt{sectorSpectralRadius}(N,n,1)$ for the largest
absolute eigenvalue of the existing interlacing row matrix restricted to
$n$ up arrows. For $N>0$, even $n$, and $2n\leq N$, we prove

$$
\log\rho_{N,n}=\log2+\sum_{i=0}^{n-1}\mathcal L(\lambda_i).
$$

The eigenvalue identification uses the constructed finite roots. We prove
that the real momentum at twice the rapidity is $2\pi\Phi$. We construct
the positive spectral branch by analytic continuation from the free-fermion
point, and prove the exact equality of its unit-weight row matrix with the
existing interlacing matrix. Using a weighted maximum comparison, we bound
all absolute eigenvalues by this positive eigenvalue. We prove that the
positive eigenvalue belongs to the real spectrum. Thus we identify it with
the existing largest absolute eigenvalue. No eigenvector, nonvanishing,
positivity, spectral-identification or convergence hypothesis is assumed
in the final constructed result.

Using reflection of the roots, we show that the two products in the Bethe
expression agree. Using the positive eigenvalue and the norm of each
factor, we prove the exact logarithmic formula. In even sectors every root
is nonzero. The odd-sector logarithmic spectral formula is not claimed.

Put

$$
F(s)=\int_s r_s(x)\mathcal L(x)\,dx,\quad
b=\frac7{27}e^{-3/2},\quad
C=\frac{216}{7}+\frac32 I+\frac{F(\mathbb R)}{b^2}>0.
$$

We extend the continuum quadratic comparison to every $q\geq0$:

$$
0\leq F(\mathbb R)-F([-q,q])
\leq C\left(\frac12-M([-q,q])\right)^2.
$$

For $N>0$ divisible by four and every even $n$ with $n\leq N$, we prove

$$
-2E_N\leq
\frac{\log\rho_{N,N/2}-\log\rho_{N,n}}{N}
\leq C\left(\frac12-\frac nN\right)^2+2E_N.
$$

The exact export is
`SquareIce.SixVertexBethe.iceBethe_spectral_freeEnergy_quadratic_all`.
Its parameters specify positive width, a half-filled even sector, and a
feasible even comparison sector. All analytic and spectral ingredients are
proved. The error $E_N$ is the explicit function above, with $E_N\to0$.
The two $\log2/N$ terms cancel in the comparison. We prove the exact
identity $\rho_{N,N-n}=\rho_{N,n}$ by complementing every row state,
proving the equality of the matrix entries, and transporting the real
spectrum through matrix reindexing. Thus the comparison also covers sectors
above half filling.

The algebraic Bethe-vector, free-fermion and analytic-continuation proofs are
adapted from [evgobmm/asm-limit-shape](https://github.com/evgobmm/asm-limit-shape/tree/f21b45c8cce49f0710ca18be35f2a0efac2f9320)
at immutable commit `f21b45c8cce49f0710ca18be35f2a0efac2f9320`.
All retained Lean sources are re-elaborated with this project's unchanged
pins. We preserve the Apache-2.0 license and source paths under
`SquareIce/BetheAnsatz/`. We retain 27 required modules from the original
31-module dependency closure. We remove four unrelated copied modules and
the unused limit-shape, integral-operator and dressed-density declarations.
We strengthen the real-root barriers and Perron continuation from strict
filling below one half to filling at most one half.

We move the existing finite interlacing and sector matrix declarations to
`SquareIce/SixVertexTransferMatrix.lean`, with unchanged declaration bodies.
The row-sum and torus trace proofs retain their existing public interfaces.
This separates the finite spectral proofs from the full-plane measure
imports. We split the logarithmic proof into reusable scalar and product
lemmas so that it elaborates with the default resource limits.

We removed an unused action-term lemma and an unused local positivity
proof. We now share the real driving bound across the real and nonnegative
extended-real proofs. We factored the repeated Fubini integrability proof,
measure-integral conversion, and symmetric-interval membership check.

### Two-level cylinder probability

Write $Z_{N,m,n}=\texttt{cylinderSectorPartition}(1,N,m,n)$ for the
partition function of the actual arrow configurations on the cylinder of
width $N$, with $m$ vertex rows and $n$ up arrows in every row. For even $n$,
$0\leq n\leq N$, and $N>0$ divisible by four, we prove that for every
$\varepsilon>0$, for all sufficiently large $m$,

$$
\frac{Z_{N,m,n}}{Z_{N,m,N/2}}
\geq\exp\left[-\left(C\left(\frac12-\frac nN\right)^2
+2E_N+\varepsilon\right)N(m+1)\right].
$$

For $W>0$ divisible by four, even $L>0$, and $2L\leq W$, let $P_{W,m,L}$
be the proportion of balanced ice configurations on the cylinder with $m+1$
vertex rows that have two vertical level paths at heights $H$ and $H+L$ for
some integer $H$. The path event is precisely the existing
`CylinderHalfEdge.HasSeparatedVerticalLevels`. We prove that for every
$\varepsilon>0$, for all sufficiently large $m$,

$$
P_{W,m,L}\geq\exp\left[-\left(
C\left(\frac LW\right)^2+2E_W+\frac{2\log2}{L}+\varepsilon
\right)W(m+2)\right].
$$

We construct the comparison sector $n=W/2+L$, establish its evenness and
feasibility, and apply the exact strip-reversal count. We prove that both
partition functions and the event probability are strictly positive before
exponentiating the logarithmic estimate. No partition-limit, spectral or
probability lower-bound hypothesis is assumed in these two exports:

- `cylinderSectorPartition_bethe_lower`;
- `eventually_cylinder_level_bethe_lower`.

They are in `SquareIce.Environment.Torus.SixVertexRowTrace`. The source is
[Duminil-Copin, Karrila, Manolescu and Oulamara, DOI 10.4171/JEMS/1436](https://doi.org/10.4171/JEMS/1436),
Section 4.1 and Lemma 4.2. The event has two separated levels; the alternating
family in Proposition 4.1 still requires the conditional boundary comparison.

### A prescribed bottom face

We construct the exact horizontal shift of a normalized height:

$$
(\tau_r h)(i,j)=h(i+r,j)-h(r,0),
$$

where addition of columns is modulo the cylinder width. We prove that this
map is a bijection of the actual balanced height ensemble. We transport the
vertical paths explicitly. For every two-level configuration, we choose
the initial face of a lower-level path and rotate it to column zero.
Using the finite covering count, we prove

$$
\#\{\text{two-level ice configurations}\}
\leq W\,\#\{\text{ice configurations with a level-zero crossing
starting at column zero and another crossing at level }L\}.
$$

The exact export is `card_cylinder_rooted_levels_lower`. The configurations
on both sides are the existing ice-rule arrow configurations. Using the
proved two-level estimate, for the same $W,L,\varepsilon$ and all
sufficiently large $m$, we further prove

$$
P^{\mathrm{root}}_{W,m,L}
\geq\frac1W\exp\left[-\left(
C\left(\frac LW\right)^2+2E_W+\frac{2\log2}{L}+\varepsilon
\right)W(m+2)\right].
$$

Here $P^{\mathrm{root}}_{W,m,L}$ is the proportion of actual balanced ice
configurations with those two crossings. The export is
`eventually_rooted_cylinder_level_bethe_lower`. The rooted-path predicate
prescribes the first face as $(0,0)$, and retains the same top boundary and
adjacency as the previous level-crossing predicate. This is the rotation
step of DCKMO Proposition 4.1. The alternating-family induction remains open.

### Conditioned cylinder heights

We now prove the boundary comparison on the actual balanced cylinder
ensemble. Let $\mathcal H_a$ be its finite set of height functions with
value $a$ at the bottom face in column zero. We prove its exact
characterization by that value and the unit jumps between neighboring
faces, including the horizontal period. We also construct the bijection
with the existing ice-rule arrow configurations. The exports are
`mem_cylinderHeightFinset_iff` and `cylinderHeightEquiv`.

For a set $D$ of faces and a realized height $\xi\in\mathcal H_a$, let
$\mathcal H_a^\xi(D)$ be the heights in $\mathcal H_a$ that agree with
$\xi$ outside $D$. This set is nonempty. For realized
$\xi\in\mathcal H_a$, $\eta\in\mathcal H_b$, with
$a\leq b$ and $a\equiv b\pmod2$, suppose that $\xi(u)\leq\eta(u)$ at
outside faces $u$ adjacent to $D$. For every nonnegative increasing
function $\varphi$ of the heights in $D$, we prove

$$
\frac{\sum_{h\in\mathcal H_a^\xi(D)}\varphi(h|_D)}
 {|\mathcal H_a^\xi(D)|}
\leq
\frac{\sum_{h\in\mathcal H_b^\eta(D)}\varphi(h|_D)}
 {|\mathcal H_b^\eta(D)|}.
$$

We construct the pointwise minimum and maximum inside $D$, keep the
respective prescribed values outside, and prove the unit-jump and root
conditions. We prove that restriction to $D$ is injective on each
conditioned set, so the normalized sums have the correct uniform weights.
Using Mathlib's four-functions theorem, we prove the comparison.

If $a=0$, $t\geq0$ is an integer, and $\xi(u)\leq t$ at the same outside
boundary faces, we further prove

$$
\frac{\sum_{h\in\mathcal H_0^\xi(D)}\varphi(h|_D)}
 {|\mathcal H_0^\xi(D)|}
\leq
\frac{\sum_{h\in\mathcal H_0^\xi(D)}\varphi((2t-h)|_D)}
 {|\mathcal H_0^\xi(D)|}.
$$

We prove the reflected-set identity and cardinality equality explicitly.
The exports are `cylinderHeight_realizedBoundary_holley` and
`cylinderHeight_conditional_reflection`. Their source is DCKMO Section 4.1,
the proof of Proposition 4.1. The audit checks the comparison and reflection
with their reference heights constructed from actual ice configurations.
The alternating crossing induction is proved below using a count of the possible revealed bottom sets.

### Low-height cluster exploration

Fix an integer $t$ and a finite set $R$ of cylinder faces with $h(r)\leq t$
for every $r\in R$. Write $X(h)$ for the union of the components of
$\{h\leq t\}$ meeting $R$, where adjacency means sharing an edge. Define
$\overline X(h)$ as $X(h)$ together with all adjacent faces. We prove
stability of both sets under changes outside $\overline X(h)$. For every
face $v\in\overline X(h)\setminus X(h)$, we prove $h(v)=t+1$.

Let $\mathcal H_0$ be the actual balanced cylinder height ensemble, with
height zero at the root $\rho=(0,0)$. We prove the exact identity

$$
\{g\in\mathcal H_0:X(g)=X(h),\ g|_{X(h)}=h|_{X(h)}\}
=\{g\in\mathcal H_0:g|_{\overline X(h)}=h|_{\overline X(h)}\}.
$$

Both sets contain $h$, so the conditional counting denominator is positive.
When $\rho\in\overline X(h)$, define

$$
T_hg(v)=
\begin{cases}
g(v),&v\in\overline X(h),\\
2(t+1)-g(v),&v\notin\overline X(h).
\end{cases}
$$

We prove that $T_h$ is an involution of this exact conditional ensemble.
Consequently its uniform distribution is invariant under $T_h$. No
conditional-law, exploration-stability or reflection-invariance premise
occurs in these results. The exports include
`cylinderClusterRevelation_eq_conditioned`,
`cylinderClusterReflectionEquiv`, and
`cylinderClusterRevelation_sum_reflection`.

We next prove that every constant-height walk from $R$, with consecutive
faces sharing a vertex, lies in $X(h)$ whenever its height is at most $t-1$.
Every crossing at height $t+1$ is fixed face by face. A crossing at height
$H>t+1$ lies outside $\overline X(h)$; using the same faces after reflection,
we construct a crossing at height $2(t+1)-H$. We also prove the resulting
inequality between the actual conditional crossing counts.

For $R=\{\rho\}$ and $t\geq0$, we prove that $h\mapsto T_hh$ is an
involution of the entire actual height ensemble. Through the proved
height/arrow bijection, we construct the permutation
`cylinderRootClusterReflectionConfigEquiv` of valid ice configurations.
For $t\geq1$ we preserve a rooted zero crossing. The unconditional count
comparison is `card_cylinder_rooted_reflected_levels`: the number of ice
configurations with a rooted zero crossing and an $H$ crossing is at most
the number with a rooted zero crossing and a $2(t+1)-H$ crossing, for
$H>t+1$. The source is DCKMO Section 4.1.

### Alternating cylinder crossings

We use the paired arrows of Duminil-Copin, Karrila, Manolescu and
Oulamara, [Proposition 4.1](https://doi.org/10.4171/JEMS/1436).
Suppose two vertical crossings start at $a<b$ on the covering strip,
one at height below $t$ and one at height above $t+1$. We reverse the
paths that start and end at the bottom and have side heights $t+1,t$.
The difference between the new and old heights is constant at the top.
It is also constant along each of the two crossings. If every interface
edge in the bottom interval belonged to a reversed path, summing the
height differences along that interval would contradict the different
endpoint levels. Hence there is a through path on the interface.
Using its left companion, we construct a crossing at height $t+1$
starting strictly between $a$ and $b$. The proof works with both orders
of the endpoint heights.

We apply this step in both bottom intervals next to the additional
crossing in the alternating family. We reflect outside the closed
clusters of bottom faces below the next reflection level. We preserve
the earlier crossings and the two new crossings at the reflection level.
The opposite parity step uses the same argument with the signs of the
heights reversed. We recover the original configuration from the
reflected configuration and the chosen subset of bottom faces.

Let $W$ be the cylinder width, $n$ the number of pairs of crossings,
and $K\geq2$ the level spacing. At each of the $n-1$ steps the possible
subsets of bottom faces contribute a factor at most $2^W$. Fixing the
$2n$ starting faces contributes a factor at most $W^{2n}$. We cyclically
order these faces with a zero crossing first and prove that they are
distinct. With $L=nK$, the count of the rooted two-level event is at most
$2^{W(n-1)}W^{2n}$ times the largest count of the prescribed-start
alternating events. The comparison holds on actual ice configurations
by `exists_card_cylinderAlternatingCrossingsAt_lower_config`.

For $4\mid W$, even $K$, and $2L\leq W$, write $p_M$ for the largest
probability of such an alternating event on the balanced cylinder with
$M=m+2$ face rows. For every $\varepsilon>0$ and all sufficiently large
$M$, we prove

$$
p_M\geq\exp\left\{-WM\left[
C\left(\frac{L}{W}\right)^2+2E_W+\frac{2\log2}{L}
+\varepsilon
\right]\right\}.
$$

Here $C$ is the proved positive quadratic constant and $E_W$ is the
explicit logarithmic approximation error above. Using the fixed-root
two-level bound with error $\varepsilon/2$, we absorb the counting
factor in the remaining $\varepsilon/2$ at fixed width. The export
`eventually_cylinder_alternating_bethe_lower` has only the displayed
arithmetic hypotheses. The audit also proves positivity for an actual
four-crossing event with $W=8$ and $K=2$.

### Conditional product after revealing the zero-crossing clusters

Fix prescribed alternating starts with $n$ crossings at height zero and
$n$ crossings at height $K\geq4$. We reveal the components of height at
most one containing the zero starts and the heights on these components.
Using finite averaging, we choose a realized observation for which the
conditional alternating-event probability is at least its original
probability. This proves the selection in DCKMO (4.3).

On the unrevealed face set, we restrict the exterior-conditioned height
ensemble to its connected components under edge adjacency. We prove that
any collection of realized component restrictions determines an admissible
height with the fixed exterior. Hence these restrictions have the product
of their uniform laws. Every high crossing lies in the component of its
starting face, and the zero crossings persist under the revelation.

We preserve the signs of the through paths in the intermediate crossing
argument. To separate two high starts, we choose one upward path in each
of the two intervening bottom arcs. The periodic difference of the heights
after the two single-path reversals takes different values at the high
starts and remains constant along any path in the unrevealed set. We use
this to prove that the $n$ high crossings start in distinct components.
Consequently the conditional alternating-event probability is precisely
the product of the $n$ individual high-crossing probabilities in those
components. The export
`eventually_cylinder_alternating_exploration_bethe_lower` gives the same
exponential lower bound as above for that product, for one realized
revelation at each sufficiently large height.

The components are disjoint, so the sum of their numbers of faces in a
row is at most $W$. Across any six prescribed rows, we use this bound to
choose at least $n/2$ of the components with at most $12W/n$ faces in each
of the rows. This is the row-count estimate used in the selection of narrow
domains in DCKMO Lemma 4.3. The assembly of the planar domains and the planar
crossing probability comparisons are still required.

### Planar lift and the exact component boundary law

We reverse one upward through path on the interface. Write $d$ for the
difference of the reversed and original heights on the covering strip.
The function $d$ increases by two on adding $W$ to the column. Across any
edge with both faces outside the low clusters, the increment of $d$ on
the covering strip is zero. We lift the face in column $i$ and row $j$ to
the planar face with row $j$ and column

$$
i-W\left\lfloor\frac{d(i,j)}{2}\right\rfloor.
$$

At the cylinder seam the change of $d$ is exactly two between the chosen
representatives. The formula therefore gives the unit planar step also
across that seam. We recover the original column modulo $W$, preserve the
row, and prove both directions of nearest-neighbour adjacency. The lift
includes the unrevealed faces and the fixed faces adjacent to them across
edges.

A restriction to a connected component is admissible precisely when it
has unit increments across its internal edges and its edges to the fixed
exterior, with the original anchor if the component contains it. We prove
the converse by joining the restriction to the fixed heights, leaving all
other components at the reference height function. For the revealed
zero-crossing clusters, every exterior face adjacent by an edge has
height two. The export
`mem_cylinderRevealedComponentHeights_iff` states the resulting exact
component ensemble.

### Planar height law and crossings between rows

We adjoin the fixed faces sharing an edge with the component and take
the image under the planar lift. The fixed exterior faces have height
two. If the component contains the original anchor, we fix its height
at zero. Using the even cylinder width, we verify that the parity of
the height agrees with the planar checkerboard parity. We extend each
component restriction to this planar domain and recover it by
restriction. The two maps are inverse, so the normalized component
count of every event is its probability under the finite uniform
planar height law.

For a crossing at a constant height at least four, a pair of faces
sharing a corner can be joined through an intermediate face in the same
component. We lift these edge steps and use equality of the crossing
heights to obtain a diagonal step or a repeated face. Using the first
visit to the upper row and the last earlier visit to the lower row, we
obtain a planar crossing inside each prescribed interval of rows.
The theorem `exists_planar_component_laws` contains the probability
identity and these actual planar crossings. We use the cylinder
exploration in Duminil-Copin, Karrila, Manolescu and Oulamara,
Section 4.2, DOI 10.4171/JEMS/1436.

### Import and proof maintenance

We move the existing discrete primitives, row flux, cylinder configuration,
finite weights and finite row proofs into focused modules. Their public
names and declaration bodies are unchanged. We verify this against the
committed source bytes. The original height, weighted-root and row-trace
modules retain their interfaces. The finite cylinder proofs now avoid the
full-plane probability imports.

In the same environment, fresh builds of `SixVertexCylinderHeight` fell
from 105 seconds to 4.4 seconds, and `SixVertexCylinderBetheFreeEnergy`
from 120 seconds to 5.3 seconds. The repeated 190-report audit fell from
76.1 seconds to 4.7 seconds. These are measured focused checks, not a full
repository benchmark. We also repair the inherited `letI` style warning
in the torus law proof. We remove only integrated proof prototypes and
redundant staging copies; all recovered originals remain intact.

## Validation and recovery

Validation used Lean 4.33.1 and the unchanged Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`:

```
lake build SquareIce.SixVertexCylinderBetheFreeEnergy SquareIce.SixVertexCylinderHeightOrder
lake build SquareIce.SixVertexCylinderClusterRevelation SquareIce.SixVertexCylinderClusterCrossings
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexBetheNormalizationAudit.lean
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexCylinderHeightOrderAudit.lean
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexCylinderRootedLevelsAudit.lean
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexCylinderClusterAudit.lean
lake build SquareIce.SixVertexCylinderAlternatingBethe
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexCylinderAlternatingAudit.lean
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexCylinderExplorationAudit.lean
lake build SquareIce.Probability.DCKMOCylinderComponentLaw
lake env lean -j 1 -DwarningAsError=true tests/square_ice/DCKMODomainChangeAudit.lean
```

The seven focused audits check 410 declaration reports, including all
75 declarations generated by the planar component module. Only
`propext`, `Classical.choice`, and `Quot.sound` occur. The earlier closure
scan covers the cylinder imports. We check the amended Lean files for
proof placeholders, custom axioms, unsafe declarations, draft imports
and resource-limit overrides. The audits are registered in
`scripts/verify_square_ice_additions.py`. The builds and focused checks are recorded in
`verification/prop34-cylinder-alternating-20261210.log`,
`verification/prop34-cylinder-exploration-20261210.log`,
`verification/prop34-cylinder-planar-lift-20261210.log`, and
`verification/prop34-planar-component-law-20261210.log`.
The earlier weighted and row-trace compatibility checks are recorded in
`verification/prop34-cylinder-height-order-20261209.log`.
The builds cover the cylinder and planar component modules and their
147-module combined import closure. We used the repository warning
settings for inherited planar dependencies and checked the amended
proofs and the named audits with warnings treated as errors.

```
DRAFT_ANCHORS: 0
UNREGISTERED_SORRIES: 0
DRAFT_IMPORT_VIOLATIONS: 0
SEALED_THIS_TURN: 0
```

The previous checkout was absent from its recorded path. The restored source
combines the saved archive, the relevant committed cylinder files from
`6575759dd919e865bef0bdb8083c1105ca9f69e7`, and the surviving temporary drafts.
This is a partial recovery. We preserved all surviving originals separately
before repairing them; we have not established that all earlier uncommitted
files were recovered.

## Remaining obligations for Proposition 3.4

We track the proof from the strip laws through the planar circuits to
both manuscript estimates in [the completion strategy](PROP34_COMPLETION_PLAN.md).
The capped strip boundary, the reference-column probability, the
product after fixing a column and the finite contraction are verified.
The strip law now exists uniquely, with a geometric estimate for the
probability of each event on a fixed finite rectangle. Conditioning on
the exact exterior extends the comparison to larger induced domains.
The [strip boundary log](verification/prop34-strip-foundations-20261210.log)
and [strip limit log](verification/prop34-strip-limit-20261210.log)
record the build, the declaration audit and the replay.

The generated-quad proof now gives a complementary low diagonal crossing
whenever the ordinary high crossing is absent. We also obtain the
half-probability estimate of DCKMO Lemma 3.3 with the actual exact-boundary
uniform counts. For decreasing events exhausted by finite windows, we
transfer the FKG inequality to the strip law. The
[quad verification log](verification/prop34-quad-20261210.log) records
the build and declaration checks.

The strip spatial Markov identity now applies to arbitrary measurable
exterior observations at a fixed trace. Its restriction to a generated
domain is the same exact uniform law used in the symmetric-quad bound.
We have also verified the vertical face reflection and the integer
cutoffs for the low-crossing comparisons in DCKMO Lemma 3.5. The
[strip conditioning verification log](verification/prop34-strip-markov-20261210.log)
records the checks.

Using the parity of ray intersections, we construct the finite set of
primal vertices bounded by any simple lattice cycle. We identify the
exact boundary edges of its generated face graph and lift the original
cycle to that graph in the original order. The construction respects
the vertical reflection when the ambient edges are invariant. See the
[cycle domain verification log](verification/prop34-cycle-domains-20261210.log).

The leftmost strip crossing between prescribed intervals is now unique.
We prove its exterior stability by constructing the path on the
boundary of the union of two enclosed regions. The resulting measurable
exterior event admits the exact generated-domain spatial Markov law at
a realised trace. We have also verified intersection of perpendicular
ordinary crossings and the first visit to the excursion line forced
by the intervening crossing. See the
[extremal strip verification log](verification/prop34-extremal-strip-20261210.log).

We construct the region between two disjoint clipped crossings and
prove that it lies on the resampling side of the leftmost path. Walks
starting on the same side of both paths and avoiding both remain
observable from the exterior and boundary. For the excursion case we
construct the reflected domain and prove its low-crossing estimate
under the prescribed trace bounds. The low crossing excludes the high
crossing starting between the original path and the reflection line.
See the [slit domain verification log](verification/prop34-slit-domains-20261210.log).

The rightmost path is selected by reflection, and the reflected
between-crossings region lies on its resampling side. We also verify
the exact spatial Markov identity at a realised trace under the joint
selection. See the [joint strip verification log](verification/prop34-joint-strip-20261210.log).

- Combine the observations of the selected paths with the four
  remaining crossing witnesses in the conditioning argument. Construct the
  traces for the square enlargement and for the union with the
  reflected domain. Apply boundary pushing and pulling, then prove
  the remaining strip gluing estimates.
- Select the traversing planar quadrilaterals in each group of three
  slices. Prove the crossing comparisons used in DCKMO Lemmas 4.4 and 4.5
  and the uniform circuit lower bound in Theorem 1.4, as used in DKKLM (295).
- Prove the buffered, exterior-conditioned rectangle estimate of
  DKKLM Lemma 19.1 and apply it in the quadratic arm estimate.
