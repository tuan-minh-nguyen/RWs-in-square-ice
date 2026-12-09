# Proposition 3.4: continuum Bethe normalization

Proposition 3.4 remains open. The results below are statements about the
continuum Bethe equation at square ice. They do not identify the finite
cylinder free energy or prove the planar circuit and crossing estimates.

We recovered the three surviving Bethe drafts, repaired their proofs, and
verified seven modules:

- `SquareIce/SixVertexBetheWeight.lean`: positivity, continuity,
  integrability, and the exact driving mass `1/3`.
- `SquareIce/SixVertexBetheDensity.lean`: the nonnegative series solution,
  its integral equation, monotonicity, boundedness, and full-line mass `1/2`.
- `SquareIce/SixVertexBetheComparison.lean`: comparison on nested rapidity
  sets and comparison of the density outside an interval with its tail mass.
- `SquareIce/SixVertexBetheMass.lean`: continuity of the interval mass and
  existence of a finite nonnegative cutoff for every mass in `[0, 1/2)`.
- `SquareIce/SixVertexBetheNormalization.lean`: the exact omitted-mass
  identity and uniqueness of the cutoff.
- `SquareIce/SixVertexBetheLogWeight.lean`: absolute integrability of the
  logarithmic free-energy factor, after multiplication by the Bethe density,
  and with the exponential weight `exp(3*abs(x)/2)`.
- `SquareIce/SixVertexBetheCriticalMoment.lean`: the exact moment
  `integral (iceBetheWeight(x) * exp(3*x/2)) = 1`.

Writing `r_s` for the series solution on a measurable set `s`, and `M(s)`
for its mass on `s`, we proved

$$
\int_{s^c} r_s(x)\,dx=\frac23\left(\frac12-M(s)\right).
$$

We also proved that the mass on `[-q,q]` is strictly increasing for
`q >= 0`. For every `0 <= m < 1/2`, there is exactly one nonnegative `q`
with that mass.

The equation and normalization are the specializations at `zeta = 2*pi/3`
of Duminil-Copin, Kozlowski, Krachun, Manolescu and Tikhonovskaia,
[arXiv:2012.11675v2](https://arxiv.org/abs/2012.11675v2),
equations (15)--(16) and Appendix A. These citations specify the intended
equation. The seven modules contain proofs of the statements listed above.

Validation used Lean 4.33.1 and the unchanged Mathlib pin
`0df444a360eaa60ab8c11dca51a86af692955474`:

```
lake build SquareIce.SixVertexBetheLogWeight SquareIce.SixVertexBetheCriticalMoment
lake env lean -j 1 -DwarningAsError=true tests/square_ice/SixVertexBetheNormalizationAudit.lean
```

Both checks passed. The focused audit checks 53 public declarations and
five explicit final signatures. Only `propext`, `Classical.choice`, and
`Quot.sound` occur in their axiom reports. The seven modules were scanned
for placeholders, custom axioms, unsafe declarations, and resource-limit
overrides; none occur. The audit is registered in
`scripts/verify_square_ice_additions.py`. No full repository build or full
audit registry was rerun in the restored checkout.

The next analytic obligation is the quadratic continuum free-energy
estimate. The logarithmic integrability and critical driving moment are now
proved. The identification with the width-dependent finite-cylinder free
energy, the construction of many alternating height crossings, and the
uniform planar circuit and buffered crossing estimates remain open.

The previous checkout was absent from its recorded path. The restored
checkout combines the saved source archive, the relevant committed
cylinder files from `6575759dd919e865bef0bdb8083c1105ca9f69e7`, and the
surviving temporary drafts. This is a partial recovery, not evidence that
all earlier uncommitted files were recovered. The surviving originals
were preserved separately before these repairs.

## Next continuum estimates

The statements in this section are proof targets, not completed Lean
results. Write $\xi(x)=\texttt{iceBetheWeight}(x)$,
$g(x)=e^{-3|x|/2}$, and
$$
D(x)=\int_0^\infty\xi(|x|+t)(e^{3t/2}-e^{-3t/2})\,dt.
$$
Using the verified critical moment, we plan to establish
$$
g(x)-\int_{\mathbb R}\xi(y)g(x-y)\,dy=D(x).
$$
For $x,t\geq0$, we first need
$$
e^{-2t}\xi(x)\leq\xi(x+t)\leq3e^{-2t}\xi(x).
$$
We can then compare $D(x)$ with $\xi(x)$, using
$$
\int_0^\infty e^{-2t}(e^{3t/2}-e^{-3t/2})\,dt=\frac{12}{7}.
$$
The resulting target for the full-line density is
$$
\frac7{36}e^{-3|x|/2}\leq r_{\mathbb R}(x)
\leq\frac7{12}e^{-3|x|/2}.
$$
For $s=[-q,q]$, put $\delta=1/2-M(s)$, and write
$$
\mathcal L(x)=\frac12\log\left(1+\frac3{4\sinh^2x}\right),
\quad
I=\int_{\mathbb R}e^{3|x|/2}\mathcal L(x)\,dx.
$$
The finiteness of $I$ is verified in `SixVertexBetheLogWeight.lean`.
Combining the proposed exponential density bounds with the verified
comparison and omitted-mass identity, the next quantitative target is
$$
0\leq\int_{\mathbb R}\mathcal L(x)r_{\mathbb R}(x)\,dx
-\int_s\mathcal L(x)r_s(x)\,dx
\leq\left(\frac{216}{7}+\frac32 I\right)\delta^2,
\quad q\geq1.
$$
The finite-cylinder spectral identification remains separate from these
continuum targets.
