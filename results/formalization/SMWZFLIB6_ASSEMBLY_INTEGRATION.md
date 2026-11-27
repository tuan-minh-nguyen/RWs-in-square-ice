# `smwzflib6` response/moment assembly: strict flux, massive polarization and compensated moments

## Scope

Three independently reviewed and bounded-accepted packages are integrated:
six library/client modules and three complete-root audits. These are genuine
finite-model and structural advances. They prove no changing-scale asymptotic,
physical small-mass logarithmic response, E1, QIP, `MainMomentStatement` or
`thm:main`.

## Actual normalized cumulative strict flux response

`ChangingScaleActualStrictFlux` uses the original sixteen-environment
four-torus orbit, cutoff zero versus one, square sizes two versus one, phase
zero and `ν=1`. All-odd-seed finite components, normalized multiplicities, the
phase/grid-offset laws and cell boundary weights remain those of the actual
cumulative field.

At centre offset `(1,0)`, active sample `(3,3)` and inactive sample `(0,0)`
make the literal normalized data a signed corner. Either sign gives exact
local flux response `59/62`. The other local pure-flux responses are at most
one by the zero-trial estimate. Summing over all sixteen environments and
four offsets gives
$$q_0\le 3965/3968.$$
This is a universal mean estimate, not an evaluation of every atom or an
assertion that other flux response constants are degenerate.

On the one-by-one square every zero-boundary potential is boundary-constrained
to zero. The proof identifies the actual minimizer and datum flux and obtains
`q_new=1`, without pretending the stream itself is zero. The resulting
old-normalization coefficients satisfy
$$b'=q_0^{-1}\ge3968/3965,\qquad
 c=(1-q_0)/q_0\ge3/3965.$$
Positive `b'` and nonnegative new defect therefore imply
`oldScaleEquatorResidual > 0`. Thus the strict current mismatch rules out
nonpositive weak equator on this actual cumulative model. No numerical value
or smallness of the new potential coefficient/defect is invented. The native
client also proves that cutoff 0 and 1 give identical normalized fields and
that the source second moment is `3/4`.

This is a finite four-torus obstruction, not E1, a global changing-cell
contraction, positive-sector argument, physical response or QIP. All sixteen
new declarations have permitted axiom reports.

## Full massive-primal and residual polarization

`AESaturatedFairEnergyAssembly` introduces precisely the local signed
polarization
$$\Pi=\int\nu\langle F-R,F+R\rangle$$
and residual-sum moment `S`. On a finite measured cell-data carrier it proves
$$\Pi=\nu\left(\mathbb E\|F\|^2-\mathbb E\|R\|^2\right),\qquad
 \nu D+S=2C.$$
The full minimizing-field moment splits by datum orthogonality into the
zero-boundary corrector and datum moments:
$$\nu\mathbb E\|F\|^2=\nu G+\nu\|p\|^2.$$
Consequently the literal massive-primal moment is
$$M_\lambda=2\lambda V+C/2-\nu\|p\|^2+\Pi/2.$$
The mixed datum/corrector term is not dropped. Sharp Cauchy--Schwarz control
uses the exact difference and sum energies:
$$|\Pi|\le\sqrt{\nu D}\sqrt{S},\qquad S=2C-\nu D.$$

On a seed-saturated real band over the original phase-joint law, summing the
two directional residual decompositions yields
$$Z+H+T=2D,$$
where `Z` is the residual current, `H` the seam terms and `T` the transverse
terms. Directional terms are complementary energy pieces, not a duplicate
copy that can be discarded without changing normalization.

At the matched fair datum, `C=2s+sd/2`, `νD=sd/2`, and `ν(Z+H+T)=sd`.
The full massive-residual identity and current-only form are
$$M_\lambda+\nu Z=2\lambda V+(s-\nu)+5sd/4+\Pi/2-\nu H-\nu T,$$
with both negative seam/transverse contributions present after moving them
to the right. The remaining gap satisfies
$$\left|M_\lambda+\nu(Z+H+T)-\left(2\lambda V+(s-\nu)+5sd/4\right)\right|
 \le\frac12\sqrt{sd/2}\sqrt{4s+sd/2}.$$
Neither radicand is replaced by a `d≤1` estimate. Current smallness is not
assumed or inferred.

The nonzero saturated `symmetricBand0` client uses the dihedral/reversal
finite-orbit model, a two-by-two cell, `ν=1` and `λ=(4s²)⁻¹`, discharging
hfinite, saturation, symmetries, positive source/matched local energy and the
common mass scale. It does not claim positive defect or changing-cutoff data.
The thirteen full-root axiom reports retain the exact matched/local-moment
normalization, including `2λ`, `ν`, boundary-half weights and datum `P=(p,s•p)`.

## Residual-gap-weighted observed-history moments

`ObservedFiniteSegmentMoments` takes the established literal finite
residual-gap/observed-state projection. For arbitrary real spatial
observables `F_i` on that segment with bounds `‖F_i w‖≤B_i`, define
$$R=\sum_i(g_i-\tfrac12)F_i(w).$$
Against the actual prefix-conditioned clock/choice kernel, the module proves
$$\mathbb E[R\mid p]=0,\qquad
 \mathbb E[R^2\mid p]=\frac14\int\sum_iF_i(w)^2\,d\nu_p,$$
where `ν_p` is the original history-conditioned `Kernel.partialTraj` pushed
through the exact observed-walk representation. Its raw gap-weighted mean is
$\frac12\int\sum_iF_i(w)\,d\nu_p$. The only independence used is the finite
product of residual exponential clocks; no independence of successive choices
or a fresh IID skeleton is asserted. The full measured spatial law and its
correlations remain.

On every positive-count stratum, actual `condExp` versions are proved by
transporting `condDistrib`, with genuine integrability control. The second
moment has the universal cap `(1/4)∑B_i²`; the absolute first moment has cap
`1+observedSecondMomentCap B`. These bounds discharge the product-kernel
integrability obligations rather than hiding them in a new premise.

A native diagonal two-stage client with unit weight and actual east-increment
indicator gives raw mean `3/4`, compensated mean `0`, compensated second
moment `3/8`, and that second moment almost surely for every positive real
straddle time. All 56 public declarations and five private-helper/local-instance
reports use only `propext`, `Classical.choice` and `Quot.sound`. The canonical
client retains `set_option pp.fullNames true` solely to render the permitted
axiom name canonically instead of the pretty-print alias `choice`; it changes
no definition, theorem or proof. No optional stopping, stationarity,
normalized continuous-time bracket, tightness or QIP follows from this
finite moment calculation.

## Verification and proof boundary

Fresh coordinator replays and canonical full-root audits were run on the
pinned Lean 4.33.1 / Mathlib environment. The full root gate checked **1,418
sources and 905 audits**, with **23,182 permitted-axiom groups** and **348
axiom-free declarations**. Six new library/client modules and the aggregate
compiled, with 1,411 cached modules reused. The build was incremental and
cache-assisted, not from empty, and took 1,227 seconds including the registry.

All 85 new complete-root signature and permitted-axiom reports use only
`propext`, `Classical.choice` and `Quot.sound`; with private/local source
reports there are 90. There are exactly ten `linter.style.haveILetI` style
warnings from the strict-flux source (four) and massive-assembly source (six),
concerning proposition-valued `letI` binders. They are recorded rather than
suppressed, and are not elaboration failures, `sorry`, or custom axioms.
There are no nonstandard axiom dependencies, forbidden declarations or source
placeholders. The frozen input fingerprint is unchanged:
`a1ba8799d73a21f5c9969e8987f52cf1bc73ff6c334bf22846aa7e8881268032`.

Evidence is in `BUILD_1418_dependency_aware.log`,
`verification/run-1418.log`, `verification/final-1418-gate.json`,
`verification/source-1418-scan.txt` and
`SMWZFLIB6_ASSEMBLY_INTEGRATION.sha256`. The unrelated pre-existing
`IntegratedAudit.log` modification remains outside the manifest, as are other
untracked histories and scratch review trees.

The decisive remaining inputs are scale-uniform changing-cell statistics,
absolute-datum/omitted-tail smallness, the remaining singular/vector channels,
a true continuous-time compensated-process/bracket assembly, full singular
transference and physical small-mass response, and the E1/QIP/main-moment
conclusions.
