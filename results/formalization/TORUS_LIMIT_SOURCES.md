# Primary-source gap notes

## Attached target statement

`attachments/autoformalise-the-lean-code-rnuv/main.tex`, lines 420--444:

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

**Exact missing input for this track:** full finite-cylinder marginal convergence/uniqueness and identification of the resulting laws, including the relationship between the even-square both-zero-winding sequence used here and DKKLM's balanced and unconditioned rectangular routes.

## DCHLRR

Hugo Duminil-Copin, Matan Harel, Benoit Laslier, Aran Raoufi, and Gourab Ray, *Logarithmic variance for the height function of square-ice*, arXiv:1911.00092v2, last revised 31 January 2022; Comm. Math. Phys. 396 (2022), 867--902, MR4504937.

Primary source: https://arxiv.org/abs/1911.00092 (PDF: https://arxiv.org/pdf/1911.00092)

Theorem 1.1 (p. 3) gives constants `c,C > 0` such that, on the square torus for every `n >= 1` and `u,v`, the second moment of `h_u-h_v` under the uniform torus height-function measure is bounded below and above by the corresponding constants times `log ||u-v||_1`. The proof on p. 34 uses FKG for the lower bound and a circuit argument for the upper bound. The introduction defines torus heights via the universal cover and says the nonzero-winding configurations must be excluded to get a torus-defined height.

**Exact missing input for this track:** that analytic second-moment theorem for the actual finite averages `zeroWindingHeightSecondMoment_eq_average`, after the elementary identification of fixed full-plane representatives/distance with their eventual torus counterparts and conversion from `log ||u-v||_1` to the target `log(1+|x-y|)` up to constants. The weak-limit transfer of the resulting bounds is proved here, not the 36-page analytic theorem itself.

## License/version handling

The arXiv abstract pages (accessed live during this run) identify the exact versions above and link arXiv's nonexclusive-distribution license: http://arxiv.org/licenses/nonexclusive-distrib/1.0/. No code was copied from either paper or from any public Lean repository. The PDFs/text used to check the statements are temporary `.scratch` research aids, not dependencies of the proof modules or `verify.sh`.
