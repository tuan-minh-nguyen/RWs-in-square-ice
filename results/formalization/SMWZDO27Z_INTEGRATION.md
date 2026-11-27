# `smwzdo27z`: primal second moments, changing normalization, ordered blocks and a forcing obstruction

## Scope

Four independently reviewed and bounded-accepted packages have been integrated:
eight library/client modules and four complete-root audits. They add verified
finite-cell or canonical-clock statements. None proves changing-celiso, E1,
physical massive response, QIP, `MainMomentStatement` or `thm:main`.

## Direct primal/Poincare and dual-stream estimate on the bounded augmented carrier

`NativeAugmentedBoundedDirectPrimal` uses the literal bounded covariant field,
zero-boundary tiled potential, checkerboard phase and independent grid offset on
`(law D).prod (offsetLaw U)`. It does not introduce a finite-range representative.

The exact stationary second-moment conversion is proved from
`augmentedJointTranslate` covariance, the original vertex weights, duplicated
boundary vertices and cell-vertex restriction:
$$u_2=\int \operatorname{vertexInner}(u_Q,u_Q).$$
Consequently, the finite-cell horizontal Poincare inequality gives
$$u_2\le U.m^2\,g,$$
where `g` is the second moment of the literal zero-boundary Dirichlet gradient.
The factor is the cell width squared, with no dropped area normalization.
Therefore the displayed geometric energy satisfies
$$2\lambda u_2+\nu g\le(2\lambda U.m^2+\nu)g.$$
At `lambda*r²*s²=1`, `U.m=r`, `1≤s` and `g≤CG*s`, it is at most
`(2+ν)*(CG*s)`. The physical mass factor `2*lambda` is retained.

Combining this with the already established explicit dual-stream budget gives
$$(4\,CG+4\,C_\nu B_4+C_2)(s\,d+s^{-1}),$$
under its actual `hN4`, `hN2`, square-cell, unit-vector and `hG` premises. The
balanced-plane client discharges N4/N2 using the actual common-cutoff native
 dictionaries and retains `hG`; it does not construct that input from positivity
or from U4. A nonzero alternating covariant-field client supplies a second-moment
compatibility check, not a native balanced-plane model. Two unused compatibility
binders were underscore-renamed at canonical integration; this changes no type
or proof. Five private proof helpers retain their own source-level axiom probes.
The root audit has 30 reports. This is not a new infinite-volume `hEnergy`, a
residual-current comparison, or a physical-response theorem.

## Exact changing-normalization defect/current correction

`ChangingScaleDefect` introduces the old-normalization coefficients
$$a'=ab_0,\qquad b'=b/b_0,$$
with equator `e=a'+b'-2` and current residual `u=b'-1`. For nonzero old flux,
it proves exactly
$$a'b'=ab,\qquad d(M)=2b'e-2u^2=2(ab-1).$$
The inverse flux is the old inverse flux divided by `b'`. Nonnegative defect
implies `u²≤b'e`; in particular zero equator and nonnegative defect force exact
current normalization.

Given positive old/new flux, `|u|≤c`, and an upper estimate
$$e\le\frac{\theta d(M_0)}{2(1+c)}+\varepsilon,$$
the new defect satisfies
$$d(M)\le\theta d(M_0)+2(1+c)\varepsilon-2u^2.$$
There is no `theta<1` trick and no bound on `d(M)` hidden among the hypotheses.
The literal one-copy cumulative instantiation allows independent cutoffs and
square sizes and retains `hfinite`, phase, independent grid-offset laws, common
positive `nu` and proper cell boundary weights. The nonconstant dihedral/reversal
client compares cutoffs 0 and 1 on cells 2 and 4 and proves positive pure flux,
nonnegative defects, inverse-flux bounds and the exact residual/current identity;
it does not compute or compare numerical response coefficients.

A separate equal-pressure arithmetic family shows that positive scalar blocks,
pressure/inverse-flux ordering and nonzero balanced residual do not force defect
contraction. It is explicitly **not** a square-ice field realization and
**not** a weak-equator counterexample. The exact equator/current statistical
input is still missing. The audit has 23 new signature checks and 30 axiom
reports, including seven reused root beneficiaries.

## Ordered three-block whole-path law

`CanonicalOrderedFutureBlockLaw` proves, on the literal canonical rate-two clock
for deterministic `r≤s`, the exact product law of
1. the complete past through `r`;
2. the entire middle increment path indexed by every lag in `Set.Iic (s-r)`;
3. the complete shifted future after `s`.

The middle is not an endpoint count. It is the genuine fresh-clock path law
pushed forward by truncation. `splitPastPath` identifies past/intermediate
exactly, while advancing the `r`-future by `s-r` recovers the `s`-future almost
everywhere, using canonical-count monotonicity and `r+(s-r)=s`. The product law
retains the coupled `canonicalPastPathLaw` instead of replacing it by a new
independent coordinate. Past versus `(middle,future)`, `(past,middle)` versus
future, and middle versus future independence are proved separately. The
corresponding AE cadlag realization is transported using the established
canonical/realized path dictionaries.

Positive clients at `(r,s)=(1,3)` give terminal block law `Po(4)`, a separate
strictly interior lag law `Po(2)`, and the realized ordered product law. All 27
new declarations have complete-root signature and strict axiom reports. This is
not optional stopping, a general `n`-block theorem, arbitrary-Borel PPP,
independence from the actual square-ice clock/choice prefix or QIP.

## A complete-source obstruction to increment-only band control

`BandForcingIncrementObstruction` proves that every increment of a constant
covariant cutoff is zero in `Lp`, hence both literal `bandFaceL4` and
`bandAxisL2` vanish. Nevertheless, on a rectangle at `nu=1`, with old constant
stream zero, new constant stream `c`, and `Q=potentialDatum p`, the complete
coercive source is
$$\|K_bF_0\|^2+\nu^{-2}\|K_bR_0\|^2=4c^2(p_0^2+p_1^2).$$
Both `KbF0` and `KbR0` are included, and the square is the actual normalized
weighted rectangular edge norm, not an unweighted Euclidean surrogate. Thus, for
nonzero `c` and nonzero datum, **no** common coefficient or scales can control
this source by the vanishing three-increment/two-axis budget.

The actual finite-orbit client also shows zero old-plus-band Dirichlet difference
while the source is positive. Positive coercive upper-bound source must not be
equated with a nonzero corrector. This constant covariant field is a genuine
bounded finite-range example but not claimed to be an actual normalized dyadic
square-ice band. The omitted full-height-minus-cutoff datum remains potentially
nonzero and must be included in any future estimate. Twelve library
declarations/local instances and two client declarations have source axiom
reports; the root audit has 20 reports, six of which are reused-root spot checks.

## Verification and proof boundary

The member replay scripts succeeded on Lean 4.33.1 with the pinned Mathlib
revision. All four audits were additionally elaborated against the complete
current root aggregate; only `propext`, `Classical.choice` and `Quot.sound`
occur. Canonical imports did not change proof bodies; m4's canonical audit was
expanded to list all fourteen new library/client declarations explicitly.

The final dependency-aware gate verified **1396 sources and 894
registered audits**, with **22,935 permitted axiom groups** and **348
axiom-free declaration reports**. All eight new source/client modules and the
root aggregate were compiled, with 1387 cached modules. Build plus audit
took 1262 seconds. There were 0 build warnings. Frozen before/after
input fingerprints were identical: `c2e15e36b69f2c59b89f52ddde6fdee56b9f2411000ce5a32952834ad43956f4`. This was a cache-assisted
incremental build, not a from-empty rebuild.

Evidence: `BUILD_1396_dependency_aware.log`,
`verification/run-1396.log`, `verification/final-1396-gate.json`,
`verification/source-1396-scan.txt`, and
`SMWZDO27Z_INTEGRATION.sha256`. The unrelated pre-existing modification to
`verification/IntegratedAudit.log` is deliberately outside the integration
manifest. Other untracked files and earlier proof histories are untouched.

The remaining work includes actual primal `hEnergy`/residual-current assembly,
the equator/current input for changing-scale contraction, full omitted-datum
control of band forcing, missing analytic Mikhlin channels, actual plane/Gibbs
and physical-walk transport, and the full QIP/main theorem. A closed board or a
passing axiom registry does not prove those statements.
