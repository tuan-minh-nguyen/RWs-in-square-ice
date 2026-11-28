# `smwzlu87a`: finite-cutoff joint moments, row-band response, arbitrary-finite compensation and two-row enumeration

## Scope and proof boundary

Four independently replayed and bounded-accepted packages are integrated:
ten library/client modules and four complete-root audit files. They prove
useful finite-cutoff and finite-family facts. They do not prove an intended
coherent plane realization, cutoff-uniform statistical smallness, changing-cell
or nonperiodic small-mass response, a common continuous-time normalized
process, FCLT, `qip`, `MainMomentStatement` or `thm:main`.

## Native joint moments for absolute-band statistics

`SquareIce.InfiniteVolume.NativeAbsoluteBandJointMoments` discharges both
integrability hypotheses in the preceding datum conversion. For arbitrary
bounded augmented fields $G,H$, its pointwise face-energy envelope is
$\sum_f|G_U(a,f)|^2\le mn\,G.bound^2$. Its explicit joint cap is
$$\left((1+8\nu^{-2}mn\,G.bound^2)\|p\|^2+2\nu^{-2}\|q\|^2\right)
  mn\,H.bound^2.$$
The literal integrand contains **both** $\|F_0\|^2$ and the unscaled
$\nu^{-2}\|J_0-K_0F_0\|^2$, and its measurability follows from the genuine
local primal minimizer, not a successor substitution or a generic scalar
lower bound. The converted datum-face cap is integrable too, so this is a
proof of the original `hA` and `hC`, not a new bundled assumption.

For each stationary model and every retained `hfinite`, the native theorem
specializes to the actual cumulative old field and normalized next dyadic band
on `(law D).prod(offsetLaw U)`. It proves the same finite cap. The normalized
multiplicity, phase/offset coordinates and original gauges remain unchanged;
no independence, finite support or finite-range replacement is used. The
charged cutoff-zero client computes the nonzero statistic exactly one, and a
separate finite-orbit native successor client instantiates both integrability
conclusions on its original product law. All 21 global declarations, six local
instances and five reused root interfaces are checked.

This proves finite-cutoff integrability. The cap still contains the cumulative
and same-scale amplitudes, so it gives no cutoff-uniform rate, dyadic sum,
omitted-tail bound or small-mass response.

## Exact period-four row-band spectrum and bounded response

`SquareIce.Analysis.RowBandSmallMassSpectrum` constructs the actual period-four
translation representation on the existing row-band orbit. It proves that
`phi 0` and its skew source have symmetric eigenvalue `-1`, using neighbouring
row cancellation rather than assuming a spectral formula. Consequently
$$a=\|phi_0\|^2/(\lambda+1),\qquad
S=\|Aphi_0\|^2/(\lambda+1)^3.$$
The literal reversible source is $(\lambda+1)^{-1}Aphi_0$, so every source
window has exact $(\lambda+1)^{-2}$ mass law. At every $\lambda>0$, a nonzero
source mode is retained either in the low window or in a constructed physical
dyadic shell; no zero mode is removed.

The actual full nonreversible response obeys the rational Schur bound. Writing
$p=\|phi_0\|^2$ and $b=\|Aphi_0\|^2$, it proves for all $0<\lambda\le1$
$$2p^2/(4p+b)\le\mathcal R\le2p,$$
where $\mathcal R$ is the actual row-model massive response to `phi 0`.
The proof establishes $p,b>0$. At mass half, the exact energies are
$2\|phi_0\|^2/3$ and $8\|Aphi_0\|^2/27$. All 25 global declarations have
full-root signature/axiom reports; the two private resolvent helpers are
checked in the defining source with explicit display-only signatures.

This is a genuine physical periodic obstruction: **positive source content
alone does not imply a logarithmic response**. It is not a nonzero small-mass
rate on the intended nonperiodic law and supplies no upper trace logarithm,
changing-cell statistics, QIP or main moment.

## Arbitrary finite observed-arrival martingales

`SquareIce.Probability.ObservedFiniteSegmentPredictableFinite` extends the
finite observed clock/choice kernel to every length. Before residual gap $i$,
its completed prefix contains every residual gap strictly before $i$ and every
realized lattice state through $i$. This makes genuine new spatial choices
available at the correct arrival without declaring them IID. Fresh residual
clocks are independent of that full completed prefix.

For bounded measurable coefficients $F_i$, the construction is
$$M_t=\sum_{i<t}(g_i-\tfrac12)F_i(\operatorname{past}_i),\qquad
A_t=\sum_{i<t}\tfrac14F_i(\operatorname{past}_i)^2,$$
with zero innovations outside the actual finite segment. It proves adaptation,
integrability, exact conditional zero mean and conditional second moment, the
martingale property for `M` and `M²−A`, and normalized versions with bracket
scale $a^2$. The explicit bracket equals the root grid predictable quadratic
variation. Four direct corollaries use arbitrary actual `observedFiniteKernel` measures
on original `Kernel.partialTraj` histories.
Each finite $n$ has its proper history-conditioned measure; no cross-$n$
projectivity is quietly asserted.

The three-arrival client uses one initial current state, the actual east
transition from $w_0$ to $w_1$, and the completed $g_1$ together with the
actual east transition from $w_1$ to $w_2$. At two east choices and $g_1=1/2$,
scaling $(\sqrt3)^{-1}$ gives
$$(1/3)(1/4)(1+1+1/4)=3/16>0.$$
This is actual next-choice data, not a repetition of the earlier frozen
coefficient example. All 99 public declarations and two local instances have
only permitted axioms. The member retained two style warnings. The coordinator
repaired them by predicate-aware case splitting and explicit measurable-function
forms; the theorem statements are unchanged and the repaired full-root audit
output is byte-identical to the original successful member audit.

No optional stopping, common continuous-time realization, cross-$n$
projective theorem, unfinished/capped mixed-lag decomposition, deterministic
mesh bracket, finite-dimensional convergence, tightness or QIP follows.

## Exact two-row balanced enumeration

The four `SquareIce.TorusLimit.NativeBalancedTwoRow*` modules construct the
exact rectangular arrow/ice dictionary. For every positive $N=n+1$ they prove
$$|\mathrm{RectIceEnvironment}(N,2)|=3^N+2^{N+1}+1,\qquad
|\mathrm{RectBalancedEnvironment}(N,2)|=3^N+1.$$
Balanced states are cyclic horizontal bit strings with local allowed vertical
pairs, two across an equal edge and one across a change, so the transfer matrix
trace is `3^N+1`. Unbalanced states are exact `Bool × (Fin N → Bool)` data:
horizontal opposition failing anywhere forces equal rows and equal vertical
pairs. These are constructive parametrizations on the actual native carrier,
not recursion on a substitute finite Orbit.

The literal probability is
$$\frac{3^N+1}{3^N+2^{N+1}+1}\ge1-2(2/3)^N,$$
and tends to one. Independent kernel computations confirm 18/10 and 44/28 at
sizes 2 and 3. The module proves actual probabilities $5/9$ at $2\times2$,
$7/11$ at $3\times2$, and $41/57$ at $4\times2$.

All 75 global declarations and named instances are checked, with five
axiom-free declarations and only allowed logical axioms elsewhere. However,
this is fixed-transverse **$N\times2$** mathematics. It is not a bound uniform
in both side lengths, a two-dimensional ordered slice family, conditional
mixing, a positive-even diagonal gate, full-plane realization, component-tail statistics, or QIP.

## Verification and next obstacles

The coordinator reran every submitted reproduction script and checked exact
statements rather than accepting report summaries. Complete root source
snapshots before and after these replays were identical. Canonical source
imports were rewritten without changing theorem premises or quantifiers;
private-helper signatures survived the source copies. The subsequent complete
root source scan strips comments/strings and forbids all placeholder and
nonstandard declaration mechanisms.

The completed dependency-aware gate checked **1,448 sources and 919 audits**,
with **23,829 permitted-axiom groups**, **354 axiom-free declarations**,
**231 new full-root signature/axiom reports**, plus **29 additional source
reports from defining modules** (260 full-root and source-layer reports in all). It used only `propext`, `Classical.choice` and
`Quot.sound`, and had zero Lean warnings. The build was incremental and
cache-assisted, with 1,437 cached modules and ten new library/client modules
plus the root aggregate elaborated. Full registry time was 1,140 seconds, not
an empty-cache benchmark. Frozen root inputs before and after the gate have
digest `36dbacf75ff50e13fc9ddf50766aff3f0687f0b6edefb87973f5a92710107cda`.

Evidence: `BUILD_1448_dependency_aware.log`, `verification/run-1448.log`,
`verification/final-1448-gate.json`, `verification/source-1448-scan.txt`,
and `SMWZLU87A_INTEGRATION.sha256`. The unrelated modified
`IntegratedAudit.log` and other historical diagnostics are outside the
commit manifest.

The remaining pivotal work is explicit: coherent two-dimensional and
winding statistics; cutoff-uniform and summable old/new band bounds; genuine
nonperiodic/dual-skew response control; and cross-$n$ process coherence followed
by normalized continuous-time covariation, tightness and $J_1$ convergence.
None of the accepted finite packages is a shortcut around those problems.
