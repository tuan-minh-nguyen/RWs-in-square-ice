# Proposition 3.4: the continuum quadratic free-energy estimate

Proposition 3.4 remains open. We have proved the quadratic estimate for the
square-ice continuum Bethe integral. The comparison with the finite-cylinder
spectral free energy and the planar probability estimates remain separate
obligations.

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
| `SixVertexBetheLogWeight.lean` | Logarithmic and exponentially weighted integrability |
| `SixVertexBetheCriticalMoment.lean` | Critical hyperbolic-cosine and exponential moments |
| `SixVertexBetheDrivingBounds.lean` | Translated driving bounds and correction estimates |
| `SixVertexBetheExponentialConvolution.lean` | Exact convolution correction |
| `SixVertexBetheDensityExponential.lean` | Two-sided exponential density bounds |
| `SixVertexBetheTailExponential.lean` | Mass-deficit and density-difference estimates |
| `SixVertexBetheQuadratic.lean` | Quadratic continuum free-energy integral estimate |

## Validation and recovery

Validation used Lean 4.33.1 and the unchanged Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`:

```
lake build SquareIce.SixVertexBetheQuadratic
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexBetheNormalizationAudit.lean
```

The focused audit checks 69 public declarations and six explicit final
signatures, including the complete quadratic theorem. Only `propext`,
`Classical.choice`, and `Quot.sound` occur in their axiom reports. The twelve
modules were scanned for placeholders, custom axioms, unsafe declarations,
and resource-limit overrides; none occur. The audit is registered in
`scripts/verify_square_ice_additions.py`. No full repository build or complete
audit registry was rerun in the restored checkout.

The counters below refer only to these twelve continuum modules:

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

The continuum quadratic integral estimate above is proved. To finish
Proposition 3.4, we still need:

- the finite Bethe-root and transfer-matrix identification, with sufficient
  control to transfer the continuum estimate to the width-dependent
  cylinder spectral free energy;
- the construction of many alternating height crossings from the verified
  two-level cylinder comparison, as in DCKMO Section 4.1;
- the uniform planar high-height circuit estimate used in DKKLM (295);
- the buffered, exterior-conditioned rectangle estimate of DKKLM Lemma 19.1
  and its application to the quadratic arm estimate.

The continuum theorem does not discharge these finite-cylinder and planar
probability obligations.
