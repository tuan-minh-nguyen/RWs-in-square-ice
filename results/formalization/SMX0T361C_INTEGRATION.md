# Integration of `smx0t361c`: exact sign cancellation, residual defects and bracket reductions

## Review boundary and outcome

Eight coordinator-reviewed packages, containing **129 declarations**, were
accepted from `smx0t361c`.  Every member's own reproduction was rerun by the
coordinator; the replay logs are `.scratch/review-smx0t361c/m{1,2,3,4,5,6,7,8}-replay.log`.
All new declarations have individual full-`@` signatures and individual `#print
axioms` reports.  Private checks reported only `propext`, `Classical.choice`
and `Quot.sound`, with no warnings or errors and unchanged canonical hashes.

These are bounded mathematical advances.  They do **not** construct the
intended coherent realization, establish actual `qcur`, perform the
forward/reversed martingale and Doob steps, obtain changing-cell contraction or
physical small-mass response, prove the projected normalized bracket limits,
or prove `qip`, `MainMomentStatement` and `thm:main`.  An ended or solved board
certifies only these scoped packages, not the paper.

| Package | Declarations | Established content |
|---|---:|---|
| `CumulativeFairResidualProductDefect` | 18 | Exact covariance decomposition of cutoff products, a bounded two-phase counterexample to product averaging, and the precise operator residual defect. |
| `CumulativeChangingCellAddedSignResampling` | 27 | Full protected original-law **linear mixed-shear cancellation** from actual added physical-component sign resampling under E3 and finiteness. |
| `TiledCorrectorForwardBackwardCurrent` | 55 | Exact terminal `qfb` divergence-current decomposition, random-count/unfinished-holding expansion and linear-horizon bracket-density estimates. |
| `CumulativeFairTrialSkewControl` | 5 | Fixed-mass mass/Dirichlet and skew-adjoint dual control for arbitrary physical trials, retaining the exact residual. |
| `CorrectedNaturalDiagonalArrowCompletedRegularClient` | 6 | Native diagonal separation: strict-prefix reconstruction fails, but a common fixed-time deterministic occupation supplies completed regular covariation. |
| `CorrectedNaturalCompletedRegularProjectedBridge` | 5 | AE equality implies the exact `TendstoDistInMeasure` defect, closing the regular-to-projected bridge while retaining projected limits. |
| `CumulativeFairChangingTrialConvergence` | 4 | Normalized square-cell marginal `L⁴` control and changing-trial omitted residual convergence with explicit uniform moment constants. |
| `NativeComponentFourthCovariance` | 9 | Exact finite-DLR physical-component fourth covariance, transported on one restricted native law. |

## 1. The residual identification has an exact covariance defect

For a finite probability fibre, define
$$\Delta_\mu(f,g)=\int fg-\Big(\int f\Big)\Big(\int g\Big).$$
The source proves this equals the integral of the product of centred factors,
and on the two-phase fair law it is $(f(0)-f(1))(g(0)-g(1))/4$.  Four explicit
signed terms of this kind separate the average of the literal diagonal stream
from the stream evaluated at the marginal height and potential.  They involve
the translated current bonds exactly; datum height forcing has no product
defect because it is linear.

At operator level, with `u = fairTiledTrial`, `ψ = fairCutoffFace` and `M` the
fair marginal of the actual augmented stream-current backward divergence, the
new definition is
$$\mathfrak D=\operatorname{streamOperator}(\psi)u+
 \operatorname{streamForcing}(\psi,\xi)-M.$$
The exact identity on `D.H` is
$$\texttt{fairActualMinusCutoffResidual}=
 \texttt{fairOmittedResidual}+\mathfrak D.$$
This supersedes a purely visual assertion that the two residuals agree.
Establishing `hw` by matching them requires a proof of `\mathfrak D=0`, or at
least an appropriate dual-energy control of it.

The bounded counterexample shows why no general averaging lemma can discharge
that condition.  A centred two-phase sign multiplies the spatially supported
functions $h=1_0$ and $v=1_{step_1}$.  All on-fibre products have square one, and
the average diagonal stream is one, whereas both marginal fields and the
corresponding product-of-marginals stream vanish.  The phase-only sign also
has self-product defect one on the actual independent phase/offset fibre.
The current-divergence identity means this is not removed by taking the
divergence.  The witness is **not** an augmented covariant square-ice field or
a finite-cell minimizing trial, so it does not preclude cancellation for the
special intended data.

## 2. Exact mixed-shear cancellation under E3

A marked finite cylinder determines a partition into physical components.
The involution flips exactly those components active in an interval `(R,L]`
at the addition anchor.  It negates that interval's complete signed value.
Crucially, it leaves the lower-radius band `(0,R]` fixed at every old cell
face: a component common to both activity sets would have both `R < radius`
and `radius ≤ R`.  Radius activity depends only on the physical component,
not on the particular marked representative.

One common `changingCellSignCylinder` contains all native candidates at every
old face and the added anchor, including level zero.  Consequently actual
signs recover the entire literal old cell and the literal new interval, rather
than a fixed small subset.  The lower mixed coarse entry may therefore be an
arbitrary nonlinear old-cell statistic while remaining fixed under flipping.
The alternating-sign expectation of the complete term `-2*c*old_response` is
zero; no global reversal is used or needed.

The bounded `celmin`/PSD estimate is
$$|\langle P,\operatorname{cellCoarse}(h,Q)\rangle|
 \le (\nu+\nu^{-1})(2+8\delta^2)
 (\|P\|^2+\|Q\|^2)/2$$
for face data bounded by `delta`.  A literal finite-rangeness proof supplies
integrability separately.  `E3PhysicalComponentSignInput D` transports the
exact conditional identity to the original law on the selected geometry,
with no newly invented independent marginals.  Phase translation and
stationarity then give the general statement:
$$\int_G -2\,c\,\langle\operatorname{potentialShearDatum}(P),A_MP\rangle
 \,dD.\pi=0,$$
where `G` is the actual `CumulativeCellConstantBetween` protective event and
`M ≤ N`.  All faces, offsets, phases, the old mixed coefficient and the exact
polarization factor are preserved.

This addresses the linear term which global reversal cannot cancel: the old
mixed coefficient changes sign together with the added interval under global
reversal, making their product even.  The new proof instead uses added signs
on the old-information-fixed physical fibre.  E3, its intended realization,
`hfinite`, quadratic/protective-tail statistics and changing-cell contraction
remain outside its scope.

## 3. Terminal `qfb` and genuine brackets, but not yet `qcur`

For an augmented current `V`, forward and reverse drifts use the outgoing
arrow rates and their adjoints at the appropriate physical translates.  The
two adjoint-rate pairings imply `qf + qb = -div V`.  The forward compensated
residual and backward endpoint residual therefore add exactly to the original
divergence-current occupation.  With the literal arrow-weighted squared-field
current, this is the existing `tiledQuenchedDivergenceCurrentIntegral`, not a
proxy.  Random count, initial offset, strict prefix and unfinished holding are
all retained; the holding expansion rewrites the occupation as completed
intervals plus the actual unfinished interval.

Each bracket density is nonnegative and bounded by the two-bond unweighted
current energy.  Joint translation invariance makes that energy expectation
exactly twice the origin current second moment.  Each direction has stationary
bracket expectation at most that twice-current moment and the original tiled
annealed bracket occupation is bounded by `2*T` times it.  The actual tiled
bond's boundedness and square integrability are proved from the existing
minimizing-field bounds.

The package deliberately stops at this point.  The backward formula is an
endpoint object, not a constructed reversed trajectory or filtration.  There
is no intermediate-time left-limit identity, no claim that either residual is
a square-integrable martingale, no identification of residual squares with
these brackets, and no Doob or linear-horizon `hcur` conclusion.  Those remain
mathematical obligations before `qbrsum` or QIP.

## 4. Fixed-mass trial-skew control

For an arbitrary physical trial `u` and `S = scaleSymmetric ν`, the literal
ice-arrow inequality yields
$$\lambda\,T(u)+\|D.\mathrm{symmetricPart}\,u\|^2
 \le4\,D.\mathrm{dirichletEnergy}\,u,$$
and consequently
$$T(u)\le \frac{4\,S.\mathrm{hEnergy}_\lambda u}{\lambda\nu}.$$
Skew-adjointness then gives, for every test field `g`,
$$|\operatorname{re}\langle S.Au,g\rangle|
 \le\sqrt2\,\|u\|\,\|D.\mathrm{faceMap}\,g\|.$$
The established face-divergence dual norm turns this into the inverse-mass-free
estimate
$$T(u)\le4\|u\|^2/\nu.$$
No weighted-`R_λ` norm shortcut is used.  Applying the prior exact response
comparison retains the literal residual:
$$|\operatorname{scaledMassiveResponse}(V)-2\,hMinusEnergy(V)|
 \le16\|u\|^2/\nu+4\,hMinusEnergy(\mathrm{residual}).$$
This applies literally to the cumulative fair trial.  It does not show that
the trial norm is small at common scale, identify a minimizer, discharge `hw`,
or provide a logarithmic asymptotic.

## 5. Changing-trial omitted convergence

The actual fair marginal `fairMarginalTrialL4` inherits the normalized
square-cell estimate
$$\|u\|_4^2/(r^2s^2)\le 4\,C_G,$$
where `C_G = correctorGradientConstant ν G.bound`.  Using the real
`2*lambda` mass and the exact common-scale equation `lambda*r²*s²=1` gives
$$4E\le r^2s^2
 ((1024/\nu)C_G\,N4^2+4N2^2).$$
Thus `N4,N2 → 0` gives changing-cutoff omitted residual energy tending to
zero, but only with uniform `C_G ≤ C` and `s_N ≤ S`.  The native cumulative
client obtains the amplitude convergence under `18 < beta` and the original
radius/dictionary interface, with the literal axis map `p.ofLp`.

The constants `C,S` and the fixed square offset carrier are explicit.  This is
not changing-cell statistics and does not identify the actual residual with
the omitted residual.  Together with the exact covariance defect above it
keeps the remaining `hw` obligation visible rather than disguising it as
fixed-trial convergence.

## 6. Reconstruction obstruction and the completed bracket bridge

The native nonconstant diagonal environment has positive-mass lost-gap
cylinders where distinct strict prefixes have the same corrected one-axis
path.  Its fixed workspace makes it impossible to reconstruct those prefixes,
even AE; no null-completion can restore information absent on a positive-mass
fibre.  Generic all-time strict-prefix `R` therefore is not constructed and,
in this setting, is false.

On that same native model, both projected and literal Hermitian occupations
have the same deterministic linear fixed-time version.  Their equality on the
completed joint past follows directly, without `R`.  The realized corrected
coordinates are real, because the local arrow observable is real.  The
literal symmetric real covariation is therefore explicitly diagonal with rate
`(a²)⁻¹*t`, zero off-diagonal, and the completed regular predictable
compensated package applies.  This is a native diagnostic client, not an
intended physical realization or normalized limit.

Independently, for any finite measure and varying real/metric random variables,
AE equality at every index proves `TendstoDistInMeasure`: every positive
threshold's bad-distance set is AE-empty, so its measure is identically zero.
Instantiated with the regular covariation package this discharges the former
literal/projected defect hypothesis.  Two bridge theorems then derive the
original-law `CorrectedBracketConvergence` while retaining the projected
`t,t,2t` scalar limits, and under original reconstruction also retaining `R`.
They do not claim all-time occupation equality, `qbrsum`, construction of
`R`, projected limits or QIP.

## 7. Exact finite-DLR fourth covariance

For independent fair signs on the physical components in a finite set `s`,
one-coordinate Boolean toggling eliminates products with an index occurring
exactly once.  Repeated signs square to one, so all four-spin products reduce
exactly to pair contractions:
$$\mathbb E_\varepsilon\Big[\Big(
 \sum_{c\in s}a_c\,\varepsilon_c\Big)^4\Big]
 =3\Big(\sum_{c\in s}a_c^2\Big)^2-2\sum_{c\in s}a_c^4.$$
Grouping by physical component, not by distinct marks, handles duplicate
representatives coherently.  `conditionalBandFourthObservable` records the
actual deterministic bound and selected-field coherence.  Restricted native
component flips transport the corresponding equality on one common
`GoodSeeds s` restriction, with set-integral hypotheses explicit.

For all-odd `hfinite`, the dyadic cumulative `normalizedValue` then has
original-law fourth integral equal to this grouped `nativeFourthCovariance`.
The result relies on restricted flip invariance at the same marked cylinder;
it does not construct those invariances, E3 or DKKLM realization.  Nor does it
cancel the old mixed shear, prove protective tails, changing-cell statistics,
bracket limits or physical response.

## Completed canonical verification

Installation is from `b7d01e8a6c40af5f31961d96b2b88380ac298de7`, after
fetch/readback. The eight reviewed source files and audits were byte-hashed
and added without overwriting any canonical file. The umbrella and registry
each gained eight unique imports/names.

The dependency-aware root build and serial registry verified **1,606 local
Lean sources** and **1,016 registered audits**, reporting **26,136 permitted
nonempty axiom groups** and **373 axiom-free reports**. All 129 new
declarations have full-`@` signatures and individual axiom reports. Only
`propext`, `Classical.choice` and `Quot.sound` were emitted. No Lean warning or
error occurred. The total was **2,506 seconds**, cache-assisted and **not**
from empty. Frozen inputs were byte-identical before and after, with digest
`9a3197de1180766bb18cc6bcdcf622bae7e892eaeb9d89ef5a06b66e8aae5600`.

Machine records are `BUILD_1606_dependency_aware.log`,
`verification/run-1606.log`, `verification/final-1606-gate.json` and
`verification/source-1606-scan.txt`, with
```text
4ed42f33842eb26dc94691ae517cbf4fb7de45c1ca80e00c723ce989e2182437  BUILD_1606_dependency_aware.log
9f94197e991152e4899adcc767baecb357bf5539d44d0a97eceadd5ec93dc28d  verification/run-1606.log
```

These checked conditional mechanisms do not construct the intended E3
realization, prove qcur or changing-cell contraction, instantiate `hw`, or
prove physical small-mass response, normalized bracket limits, QIP or thm:main.
