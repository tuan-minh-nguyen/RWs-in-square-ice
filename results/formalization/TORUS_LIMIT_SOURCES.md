# Primary-source gap notes

## Attached target statement

`paper/main.tex`, Section 2.1

- `pi` is the weak limit of square-ice Gibbs measures on rectangular tori `T_{M,L}` as `M,L -> infinity`.
- Translation, square-lattice-isometry, and global-arrow-reversal invariance are asserted from DKKLM and finite-torus symmetries.
- `prop:height.variance` is derived from DCHLRR Theorem 1.1 and passage to the DKKLM limit.

## DKKLM

Hugo Duminil-Copin, Karol Kajetan Kozlowski, Piet Lammers, and Ioan Manolescu, *Gaussian free field convergence of the six-vertex model with -1 <= Delta <= -1/2*, arXiv:2603.06268v1, submitted 6 March 2026.

Primary source: https://arxiv.org/abs/2603.06268 (PDF: https://arxiv.org/pdf/2603.06268)

Theorem 2.2 (pp. 7--8), for `a=b=1` and `c in [1,2]`:

- The balanced-conditioned rectangular torus measures converge weakly, first with `M -> infinity` and then `L -> infinity`; this defines the zero-slope full-plane law.
- Equation (6) states this convergence on every finite-edge event.
- The following paragraph states that the unconditioned torus measures have the same weak limit as `M,L -> infinity` in arbitrary fashion, and that this law is invariant under the automorphism group of `Z^2`.
- The cited proof uses general height-function analysis and delocalization; Section 18 carries out the torus/cylinder spin representation.

The source calls a configuration balanced when every vertical column of horizontal arrows has equally many left and right arrows. Our DCHLRR-compatible `ZeroWinding` imposes both coordinate zero-winding conditions, so the code does not silently identify the two finite-volume approximations.

The rectangular convergence from the source remains a cited input. Section 2.1 restricts the vertical side length to be even. The common even-square theorem below identifies both conditioned square limits with the cited law using only the raw even-square specialization.

## DCHLRR

Hugo Duminil-Copin, Matan Harel, Benoit Laslier, Aran Raoufi, and Gourab Ray, *Logarithmic variance for the height function of square-ice*, arXiv:1911.00092v2, last revised 31 January 2022; Comm. Math. Phys. 396 (2022), 867--902, MR4504937.

Primary source: https://arxiv.org/abs/1911.00092 (PDF: https://arxiv.org/pdf/1911.00092)

Theorem 1.1 (p. 3) gives constants `c,C > 0` such that, on the square torus for every `n >= 1` and `u,v`, the second moment of `h_u-h_v` under the uniform torus height-function measure is bounded below and above by the corresponding constants times `log ||u-v||_1`. The proof on p. 34 uses FKG for the lower bound and a circuit argument for the upper bound. The introduction defines torus heights via the universal cover and says the nonzero-winding configurations must be excluded to get a torus-defined height.

The native proof of the analytic theorem remains open here. The citation
input in Lean uses distances at least two. In the printed formula the upper
bound at distance one would vanish, while the squared height difference is
one.

## Common even-square limit and the height bound

`CommonLimitConstruction.lean` identifies the weak limits of the uniform
unconditioned, balanced and both-zero-winding even-square laws. For each
ensemble we use the limit of the normalized count and the finite-box entropy
lower bound. Every weak limit of the shifted
colouring laws is translation invariant and has this entropy density.
Using uniqueness of the maximal-entropy proper three-colouring law, we
identify the three limits and recover the common arrow law. This uses the
uniqueness stated by Ray and Spinka in the introduction of
[Proper 3-colorings of the square lattice are Bernoulli](https://doi.org/10.1017/etds.2021.160).

`paperHeightVariance` applies the result to the raw rectangular limit on
positive even side lengths. Its other inputs are the maximal-entropy
uniqueness above and the DCHLRR estimate at torus distance at least two.
The proof uses the exact uniform both-zero-winding height law and the
bounded local squared height difference. For distance zero or one the
squared difference is respectively zero or one. The comparison of
Manhattan and Euclidean distance gives the manuscript's
`log(1+|x-y|)` with a single constant `C ≥ 1`. The positive-even
rectangular restriction stays within the range specified in DKKLM
Section 2.1.

## License/version handling

The arXiv abstract pages (accessed live during this run) identify the exact versions above and link arXiv's nonexclusive-distribution license: http://arxiv.org/licenses/nonexclusive-distrib/1.0/. No code was copied from either paper or from any public Lean repository. The PDFs/text used to check the statements are temporary `.scratch` research aids, not dependencies of the proof modules or `verify.sh`.
