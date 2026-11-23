# Singular sawtooth Mikhlin model and a genuine Calderón–Zygmund tail

## Status and scope

`SingularMikhlin.lean` is an original Lean 4 / Mathlib module. It proves a
one-dimensional singular-cutoff model satisfying the exact second-order input
scope of Amri–Kerfaf Theorem 2.8, identifies its Fourier coefficients with the
reciprocal kernel, and proves the uniform integral Hörmander condition for that
kernel with an explicit constant.

It does **not** prove the general discrete Mikhlin theorem, a Calderón–Zygmund
$L^p$ extension theorem, or `thm:main`.

Mathematical reference: Béchir Amri and Khawla Kerfaf, *On the translation
invariant operators in $\ell^p(\mathbb Z^d)$*, arXiv:1901.02924v1, Theorem 2.8
and its display (2.7): <https://arxiv.org/html/1901.02924v1>. The source was
consulted for the statement and proof strategy only. No third-party code is
included or imported beyond the existing project and Mathlib.

## The model and its Theorem 2.8 hypotheses

The multiplier is
\[
  m(x)=\pi i\,(1-2\operatorname{fract}x),\qquad
  K(0)=0,\qquad K(r)=r^{-1}\quad(r\ne0).
\]
Its point value at an integer is $\pi i$; changing that single point does not
affect its period integral and is handled honestly by the zero-mode proof.

The module proves:

* one-periodicity and the global bound $\|m(x)\|\le\pi$;
* `ContDiffOn ℝ 2 singularSawtooth OffLattice`, where `OffLattice x` is
  literally $\forall z:\mathbb Z,\ x\ne z$;
* $m'(x)=-2\pi i$ at every off-lattice point and derivative zero for the
  constant slope witness;
* $|-2\pi i|\le\pi|x|^{-1}$ for $0<|x|\le1/2$ and
  $0\le\pi|x|^{-2}$;
* all these inputs simultaneously in
  `singularSawtooth_mikhlin_hypotheses`.

The local derivative proof uses a genuine neighborhood on which
$\operatorname{fract}y=y-\lfloor x\rfloor$; there is no asserted
piecewise-differentiability theorem.

For coefficients, `periodicKernel_singularSawtooth` gives the exact formula
\[
  \operatorname{periodicKernel}(m,n)=(K(n):\mathbb C).
\]
The $n=0$ case is proved separately by integrating the quadratic
antiderivative. For $n\ne0$, integration by parts uses the two boundary values
$\pi i$ and $-\pi i$, producing exactly $1/n$. The endpoint mismatch between
$\operatorname{fract}x$ and $x$ on the fundamental interval is removed only
almost everywhere.

## Genuine singular CZ/Hörmander input

`hoermanderTail s r` is the absolute reciprocal-kernel difference on
$2\,|s|\le |r|$ (formalized with `Int.natAbs`) and zero outside. The module
proves both summability and
\[
  \sum_{r\in\mathbb Z}\operatorname{hoermanderTail}(s,r)\le4.
\]
`tsum_reciprocalKernel_hoermander` states the same estimate as the actual
restricted sum over `hoermanderSites s`.

The proof is elementary but not an $\ell^1$ convolution argument. At a tail
site, both denominators are nonzero and
\[
 \left|\frac1{r-s}-\frac1r\right|
 =\frac{|s|}{|r-s|\,|r|}
 \le\frac{2|s|}{r^2},
\]
since $|r-s|\ge|r|/2$. If $s=0$, the tail is zero. Otherwise set
$N=2|s|\ge2$. The finite quadratic-tail estimate gives
\[
 \sum_{N\le n}\frac1{n^2}\le\frac1{N-1},
\]
and summing both integer signs gives mass at most $2/(N-1)$. Thus the kernel
shift tail is bounded by
\[
 2|s|\,\frac2{N-1}\le4,
\]
using $N-1\ge|s|$.

## Exact verification commands

Run from `.ultramath/smwq7ag31/m7/` in this swarm workspace:

```bash
REPO=$(cd ../../.. && pwd)
export LEAN_PATH="$REPO/.lake/build/lib/lean:$LEAN_PATH"
lean SingularMikhlin.lean 2>&1 | tee BUILD.log
if rg -n '\b(sorry|admit)\b|^[[:space:]]*axiom\b' SingularMikhlin.lean; then
  exit 1
else
  echo 'no sorry/admit/custom axiom declarations'
fi
```

The clean final build exited successfully. `BUILD.log` is the unedited output.
It contains warnings only and these standard-axiom reports:

```text
'DiscreteMikhlin.singularSawtooth_mikhlin_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteMikhlin.periodicKernel_singularSawtooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteMikhlin.summable_hoermanderTail' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteMikhlin.tsum_hoermanderTail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'DiscreteMikhlin.tsum_reciprocalKernel_hoermander' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Verified source SHA-256:

```text
2e5a75a7fd0ade30900deeadc3bab0b706e61d9fdda12026b14ca6990a1e1da1  SingularMikhlin.lean
```

## Precisely remaining inputs

1. This module does not construct the convolution operator on $\ell^2$ and
   prove its $L^2$ norm bound. To apply an off-diagonal CZ theorem, supply that
   $L^2$ input (for example via the bounded Fourier multiplier above).
2. Supply the actual integral-Hörmander-plus-$L^2$ to weak-$(1,1)$ and
   interpolation/extension theorem, then instantiate it to the present kernel
   to obtain boundedness on $\ell^p$ for $1<p<\infty$.
3. The smooth cutoff away from the origin, general bounded multipliers, and
   all dimensions $d>1$ remain outside this concrete model. No third-
   dimensional symbol partials are inferred from this result.
