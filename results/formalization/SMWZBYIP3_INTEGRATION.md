# `smwzbyip3`: countable hold-times, dihedral blocks and band coercivity

## Scope

Four independently reviewed packages have been integrated. They contain eight
new library/client modules and four complete-root audit modules. All extend
finite-cutoff/cell or canonical-record probability arguments. None is a proof
of changing-celiso, E1, the physical massive response, QIP,
`MainMomentStatement` or `thm:main`.

## Countable disjoint-union clock independence and void law

`CanonicalCountableUnionJointLaw` extends the earlier finite-union result in
three precise ways.

For any index type and endpoints `a,b : ι → ℝ≥0`, pairwise disjointness of the
sets `Ioc (a i) (b i)` implies mutual independence of all canonical
`pointMeasure` counts along those intervals. The proof restricts to finite
subfamilies and then transports them with finite index equivalences. No new
independence law or cardinality restriction is assumed.

For countable inside-index types, a pairwise-disjoint flattened family also
has mutually independent counts on each countable union. Using
`Measure.infinitePi_map_piCurry`, the independent flattened coordinates are
grouped first, then pathwise countable measure additivity identifies the group
sums with actual unions. This is not conditional on having already assumed
independence of the sums or on having the marginal Poisson convolution at the
infinite union. Finite outer families nevertheless have the exact finite
`Measure.pi` law of the literal countable-union marginals.

If the truncated interval lengths are summable, decreasing finite-union void
events and the existing finite-ring identity give the exact formula
$$\mathbf P\{\text{count on }\bigcup_i\operatorname{Ioc}(a_i,b_i)=0\}
 =\exp\left(-2\sum_i(b_i-a_i)\right),$$
with the appropriate `ENNReal` coercion. Summability is used for the rate
limit only; counts are not altered on exceptional paths, and no arbitrary-Borel
Poisson process or full `HasIndepIncrements` theorem is asserted.

The dyadic intervals use left endpoint `1/2^(n+1)` and right endpoint `1/2^n`.
Their truncated lengths have sum exactly one. Every interval has positive
length, so `P(void) = exp(-2)`. The shifted union by time three is proved
space-disjoint and independent, exercising the new mechanism rather than
restating a finite list or a previous dyadic example. There are 20 checked
declarations in this package, and no new local instances.

## Reversal and fourfold `celiso` blocks

`RawCumulativeMeanCellDihedral` proves that component multiplicity is preserved
by physical reversal, while actual normalized summands are negated. The
inverse-multiplicity construction therefore has odd raw and one-copy cumulative
fields at every finite cutoff and checkerboard phase.

The literal mixed potential/flux blocks on the true weighted cell vanish under
that oddness and reversal-preservation. It also shows reflection and
transposition commute with physical reversal. Combining existing
scalarity/dihedral covariance lemmas with this cancellation gives
$$M=\begin{pmatrix}M_{pp,00}I_2&0\\0&M_{qq,00}I_2\end{pmatrix}$$
for the actual fourfold average, for either raw or normalized cumulative matrix.
The matrices have the displayed block form **separately**. There is no claim
that their diagonal scalars are equal, ordered, small, asymptotic or spectral.

The raw pure-flux coefficient is strictly positive and the normalized one is
strictly positive. Each fourfold inverse-flux scale is at least its mass, by
the literal zero-trial/ Young-duality argument. The exact pressure and inverse-
flux corrections keep both denominators. The scalar block has local defect
`2(a*b-1)`, not an imposed value for the physical `d` or `s`.

The positive-cutoff client uses the explicitly constructed dihedral/reversal
averaged stationary law, rather than claiming the original anisotropic finite
orbit was symmetric. It has positive source moment, both block forms,
positive flux, inverse-flux bounds one, mixed zero terms, and the exact pressure
correction at cutoff one, on a literal `2×2` cell with unit mass. There are 47
fully audited declarations/local instances.

## Exact skew-band coercivity

`NativeSuccessorBandCoercivity` identifies `bandMinimizerSource` against any
test pair using the actual skew adjoints of the stream operators. Writing
`Y=X₁-X₀`, `R_Y = (snd Y) - (K₀+Kb)(fst Y)`, `F₀ = fst X₀` and
`R₀ = (snd X₀) - K₀(F₀)`, self-testing the already verified subtracted Euler
system gives
$$\nu\,\texttt{streamEnergy}(\nu,K_0+Kb,Y)
 =\langle R_Y,KbF_0\rangle-\langle F_Y,KbR_0\rangle.$$
Weighted Young estimates with the exact ν factors then show
$$\nu^2\|F_Y\|^2+\|R_Y\|^2
 \le \underbrace{\|KbF_0\|^2+\nu^{-2}\|KbR_0\|^2}_{S_{\mathrm{band}}}.$$
The explicit normalization is used, not a loose old/new field amplitude bound.
Vanishing band forcing forces both components of the minimizer difference to
vanish, proving `X₁=X₀`. For the rectangular stream operator the skew
hypotheses are supplied by the actual grid, and `ε` can be introduced only by
assuming `S_band ≤ ν²ε` to infer its zero-boundary gradient-square bound.

The normalized residual increment is also exact:
$$R_1-R_0=\nu^{-1}(R_Y-KbF_0),$$
so it retains an extra `Kb F₀` and a factor of two in its square bound. It is
not confused with the whole corrected flux. Native normalized-cumulative and
bounded augmented versions preserve the original finite components, cell data,
zero-boundary potential and mass conventions.

A deterministic nonzero corner client makes complete band forcing strictly
positive on the same field and proves both the coercive gradient and residual
bounds. It is a real corner-datum minimizer check, not an assertion about a
higher native dyadic band or a decaying sequence. All 16 public declarations
are audited with only permitted axioms.

## Direct mass and omitted-stream dual budget

The final package takes the direct tiled representative itself, not an older
finite-range substitute. Probability–Hölder on the literal product law gives
`u2 ≤ ‖u4‖²` for its stationary second moment. Square `hU4` normalization then
yields `u2/(r²s²) ≤ 4*Cν` with `Cν=correctorGradientConstant ν G.bound`.
At the common mass scale `λr²s²=1`, `4λu2 ≤ 16*Cν`.

For actual omitted-stream amplitudes `N4,N2`, the package uses the exact
identities
$$8\frac{(4\sqrt2 N4\|u4\|)^2}{\nu}
 =(256/\nu)(rsN4)^2\frac{\|u4\|^2}{r^2s^2},$$
and `8*((2λ)⁻¹N2²)=4*(r*s*N2)²`. Together with explicit native-style budget
hypotheses, this proves the dual terms are at most
`(4*Cν*B4+C2)*(s*d+s⁻¹)`, adding the constant mass contribution `16*Cν`.
`ν` and `2λ` are not cancelled.

The balanced-plane client inserts the actual joint-carrier N2 and phase N4
budgets at one common `leastNativeCommonDyadicCutoff` and one canonical
dictionary, using `phaseNativeFourthBudgetConstant` and `160*dyadicIncrementSecondFactor`.
It is not an inference of those budgets from `hU4`, from finite energy or from
plain measures. A separate alternating covariant field gives a nonzero
compatible client on each positive square, with second moment exactly one.
It is not a native-field surrogate or a claim about infinite cutoffs.

The explicit scalar obstruction shows that *U4 alone* is insufficient for a
desired small mass bound `K*T`: with `d=0` the parameters make `K*T`
arbitrarily small while the corresponding mass term remains `16*C`. This is
not an actual-field counterexample and does not invalidate the directly proved
constant-mass bound. A separate cell/Poincare second-moment estimate is still
needed. There is no full primal `hEnergy`, residual-current or celiso assembly
here.

The copy in the root adds four explicit checks for the two local probability
instances in the library and two more in the client. Hence its root audit
contains **13** full declarations/local instances (nine root spot-checks are
also performed); its original direct replay records 22 permitted source-level
reports.

## Verification and proof boundary

The original four reproduction scripts built under Lean 4.33.1 with the pinned
Mathlib revision. The direct clock client's bare imports were canonicalized to
`SquareIce.*`; this changed no statement. All eight source/client modules were
then built with the full aggregate. The four root audits passed
**20+47+16+13 = 96** complete-root checks and permitted axiom reports. Only
`propext`, `Classical.choice` and `Quot.sound` appear among allowed dependencies;
no unqualified `choice`, custom axioms, placeholders or forbidden declaration
constructs were admitted. Five pre-existing vendored Carleson unsafe
declarations are reported separately and were not introduced or modified by
the new package.

The full dependency-aware root build verified **1388 Lean sources** and **890
registered audits**, with **22,828 permitted axiom groups** and **348 axiom-free
declaration reports**. All eight new source/client modules and the root
aggregate were compiled from source, with 1379 verified cached modules. Build
plus audit took 1158 seconds. Frozen before/after input fingerprints were
identical: `29a6427ed585af81e953adeb583544409a99d3af71724651e1094a90484e36cd`.
No warning classification turned an elaboration failure into an accepted proof.

Evidence is in `BUILD_1388_dependency_aware.log`, `verification/run-1388.log`,
`verification/final-1388-gate.json`, `verification/source-1388-scan.txt` and
`SMWZBYIP3_INTEGRATION.sha256`. The unrelated `IntegratedAudit.log` modification
is deliberately outside the manifest. Cache-assisted registry checks are not
from-empty rebuilds or a measure of how much of the original paper is proved.

Remaining substantial work includes full massive primal/current `hEnergy`
comparisons, a bound on the actual complete band forcing rather than a mere
change of symbols, changing-cutoff curvature/defect estimates, and paths from
clock-product laws to the actual walk prefix and quenched process/GFF limits.
