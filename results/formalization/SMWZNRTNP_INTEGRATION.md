# `smwznrtnp`: projective process coherence, nonperiodic Cesàro control, band statistics and ordered slices

## Scope and proof boundary

Four independently replayed and bounded-accepted packages are integrated:
eight library/client modules and four full-root audits. They prove exact
finite-family projectivity, a nonperiodic zero-mode estimate, a genuine
cutoff-statistical rate with weighted summability, and a nonempty ordered
two-row slice family. They do not prove the intended full-plane realization,
changing-cell logarithmic response, normalized continuous-time FCLT or QIP,
`MainMomentStatement`, or `thm:main`.

## Exact process and kernel coherence

`SquareIce.Probability.ObservedFiniteSegmentCoherence` constructs a common
residual-gap/observed-walk carrier through the original
`realTimeFullFutureKernel`, with the same completed clock/choice history as
the root finite kernels. Explicit finite restrictions satisfy
$$K_n\mapsto K_m\qquad(m\le n),$$
where each `observedFiniteKernel` is exactly the corresponding marginal, not
a fresh product model. Both projections and inverse prefix reindexings are
proved, and all spatially correlated choices remain in their original history.

For an arbitrary predictable coefficient family, restriction embeds all gaps
before $i$ and all realized states through $i$. It entails exact pathwise
coherence of innovations and quarter-squared bracket increments and therefore,
through $t\le m+1$, of the process, bracket and compensated square. The real
scale on the process and the square of that scale on its bracket are retained.
The final theorem transports the **joint normalized process/bracket law**;
only measurability needed for the maps is assumed. No boundedness, spatial
independence, optional stopping, causal all-time normalization or asymptotic
convergence conclusion is inserted. The explicit unit-coefficient client
computes the nonzero normalized profile `(1,1)` at one arrival, `(1,1)` after
cutoff restriction, and `(6,2)` at the next arrival.

All 56 global declarations, including the Markov-kernel instance, are checked
with full-root signatures and permitted axioms. This fixes finite-cutoff
incompatibility. It does not supply the observable-specific infinite coefficient
family, Poisson-time/càdlàg assembly, unfinished-lag laws, deterministic bracket
convergence, tightness or FCLT.

## Direct nonperiodic box-Cesàro zero-mode control

`SquareIce.Analysis.CumulativeNonperiodicCesaro` uses the real normalized
cutoff's covariance range, not a universal finite-range representative or a
periodic Fourier quotient. Sufficiently separated translated physical band
observables have vanishing real pairing because their component fill is bounded
by $2^N$. A finite summation and near-pair count therefore gives
$$\Big\|\sum_{0\le a<n}U(a,b)V_N\Big\|^2
  \le n(2^{N+1}+1)\|V_N\|^2.$$
After nested normalization this proves, on the original augmented full-plane
action, the exact inverse-$n^2$ box average bound
$$\|A_{n,N}\|\le \sqrt{\frac{2^{N+1}+1}{n}}\,\|V_N\|,$$
so each fixed-cutoff box average tends to zero. No cancellation in the second
coordinate or statistical independence is needed.

Consequently any cumulative one-copy observable fixed by every lattice
translation is zero: its positive-size box averages equal the observable and
also tend to zero. This is zero-atom elimination by the actual covariance
mechanism, not an ergodicity or nonperiodic Bochner spectral-measure claim.
The `N=0,n=16` bound is $\sqrt{3/16}\,\|V_0\|$. The balanced-plane client keeps
its actual E3, radius and finite-component inputs and introduces no period.
Both defining sources have 11 new reports between them and the client, with
every axiom fully qualified as `Classical.choice`. The full-root audit has
11 new axiom groups and two additional root interface signature checks.

The remaining spectral work is nonperiodic low-window/resolvent mass and tail
control plus separate reversible-minimizer skew-energy control. Neither
`SmallMassMassiveResponseLogBounds` nor the Schur lower bound is obtained from
Cesàro zero alone.

## Native absolute-band statistical rate and weighted summability

`SquareIce.InfiniteVolume.NativeAbsoluteBandStatisticalRate` starts from a real
level-uniform fourth-moment bound of the original one-copy bands, supplied by
the existing E3, radius and same-scale crossing interfaces. Finite Hölder
yields
$$\left(\sum_{n<r}X_n\right)^4\le r^3\sum_{n<r}X_n^4.$$
Coordinate and translation arguments retain the original phase anchors and
independent grid offsets. Discrete face Cauchy--Schwarz gives
$$\mathbb E[S(old_N)^2]\le(mn)^2C_p(N+1)^4,\qquad
  \mathbb E[S(new_{N+1})^2]\le(mn)^2C_p.$$
Here $S(g)=\sum_f|g_f|^2$ and $mn=U.mU.n$. There is no substitution between
raw cumulative height and the normalized one-copy normalized band.

The preceding old-minimizer conversion, retaining its unscaled residual and
both datum components, gives
$$A_N\le c_0\mathbb E S(new_{N+1})+
  c_1\sqrt{\mathbb E S(old_N)^2}\sqrt{\mathbb E S(new_{N+1})^2},$$
with $c_0=\|p\|^2+2\nu^{-2}\|q\|^2$ and $c_1=8\nu^{-2}\|p\|^2$. Integral
Cauchy--Schwarz uses proved finite moments and no old/new independence. Square-
root normalization yields a positive finite constant $C$ depending on all the
models/interfaces, cell, $\nu$ and datum but **not** on $N$, for which
$$A_N\le C(N+1)^2.$$
Since $\log_2(2^N)=N$, the theorem further establishes convergence of
$$\sum_N(1+\log_2(2^N))^{-4}A_N,$$
and vanishing of its summands. These are genuine native rates for weighted
summability, not uniform smallness or a logarithmic physical response. The
constant-one `cell22` client gives squared absolute energy and its fourth-moment
upper expression both exactly 16; a literal charged actual native face energy is
strictly positive. Neither client is represented as an E3/E5 realization.

All 29 global declarations, including the two local probability instances and
three clients, are checked. Unweighted bounds and mixed-scale correlations needed
to remove the quadratic growth remain open.

## Nonempty ordered two-row slices

`SquareIce.TorusLimit.NativeBalancedOrderedTwoRow` constructs actual balanced
first-change events on every `RectIceEnvironment (n+1) 2` with its native
uniform measure. Constant horizontal cycles are assigned to the terminal
slice; tail repetitions do not create an artificial empty active class. Exact
balanced-data identities give failed-prefix and early weights
$$2^j(3^{n+1-j}+1)\quad\text{and}\quad2^j(3^{n-j}-1)\qquad(j<n).$$
The conditioning mass explicitly includes the unbalanced sector. The total
first $(n+1)$ slices exhaust balancedness and every active slice has positive
cardinality, rather than vacuous conditional estimates.

With $r=n-j-1\ge1$, the denominator comparison reduces to
$2^{r+1}+5\le3^{r+1}$, with equality at $r=1$. Consequently each conditional
probability is at least $1/9$, achieved exactly at the penultimate edge.
Terminal constant balanced cycles have weight $2^{n+2}$, equal to the
unbalanced sector, giving terminal conditional probability $1/2$. In the
$2\times2$ client, early probability is $1/9$, terminal probability is $1/2$,
terminal cardinality is eight and the union is exactly the ten balanced states.
Hence the ordered mechanism gives $1-(8/9)^{n+1}$ as a lower bound on balanced
probability; for the two-torus this is $17/81$, not the actual value $5/9$.

The module instantiates the root fixed-transverse raw-to-balanced transport:
given convergence of the raw lifted finite-cylinder laws to $\pi$, its balanced
conditional laws converge to the same $\pi$ on every such cylinder. That raw
convergence remains an explicit hypothesis. The result is not a bound uniform
in both side lengths, a raw arbitrary-rectangle limit, DKKLM conditioning,
cylinder mixing, a winding estimate, or a full-plane realization.

The full root audit includes all 59 new declarations and five principal reused
interfaces: 64 signature and permitted-axiom reports.

## Verification and remaining work

Every submission was replayed independently with fixed Lean 4.33.1 and pinned
Mathlib, checking exact declarations, client data, permitted axioms and complete
root fingerprints. Canonical installs preserve every statement and hypothesis.
The final complete source scan also rejects placeholder declarations and barred
mechanisms; no external model or new axiom is hidden in a record.

The completed global gate checked **1,456 sources and 923 audits**, using only
`propext`, `Classical.choice` and `Quot.sound`. It had **23,989 permitted-axiom
groups**, **354 axiom-free declarations**, **160 new full-root reports**, and
**171 including the additional defining-source reports**. There were zero Lean
warnings in the final root build. Build and audit took 1119 seconds,
incrementally and cache-assisted rather than from empty, with 1,447 cached
modules and eight new source modules plus the root aggregate compiled. The
frozen input digest was
`202697365cca5a1e5c2dd895f1db7ed5daa9b0c77396db4cb4e5dcf4492fafe9`.

Evidence is in `BUILD_1456_dependency_aware.log`,
`verification/run-1456.log`, `verification/final-1456-gate.json`,
`verification/source-1456-scan.txt` and `SMWZNRTNP_INTEGRATION.sha256`.
The unrelated modified `IntegratedAudit.log` and historical diagnostics remain
outside the manifest.

The next required work is genuinely two-dimensional slice/winding input,
old/new band and omitted-tail control sufficient for the small-mass response,
and the observable-specific continuous process assembly followed by
normalized bracket convergence and tightness. These finite but exact results
are inputs to that work, not substitutes for it.
