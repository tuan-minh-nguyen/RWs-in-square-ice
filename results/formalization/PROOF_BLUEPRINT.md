# Mathematical blueprint for the square-ice QIP and its moment consequence

## Purpose and faithfulness boundary

This document gives the paper's mathematical argument in a form intended to be
formalised incrementally. It is **not a proof** and does not replace any missing
mathematical input. It records the dependencies, formulas, normalization
conventions and null-set/measure-theoretic distinctions that are easiest to lose
when writing Lean.

The latest source is `paper/main.tex` (byte-identical to the supplied
`main-6.tex`; see the handoff note below about the older files). The main
references inside it are `qip`, its Steps 1--8, and `celiso`, `celdec`,
`celshort`, `celwide`, `celall`, `celmass2`, `qlocal`, `qoccup`, `qnorm`,
`qheight`, `qrate`, `qhcomp`, `qscale`, and `qcov`, together
with the new local-mixing and augmented conditional-sign identities.
Use the exact source text whenever refining a
statement. The named statements `qip`, full O1, `MainMomentStatement` and
`thm:main` are all still open; this document is a work order, not a completion
claim.

The current main-6/ChatGPT-main synchronization checked **1,715 local modules
and 1,087 registered audits**, with only `propext`, `Classical.choice` and
`Quot.sound` in audited declarations. All 1,086 earlier logs were byte-identical
and the independent E8 audit covered 204 declarations; see
[REMAINING_OBLIGATIONS.md](REMAINING_OBLIGATIONS.md) for its exact scope.
These checks certify local proof fragments, not the paper. Finite orbit clients, weak-
cluster limits, conditional operators and direct moment comparisons do not
construct the intended full-plane Gibbs law or discharge the QIP. The four
bounded `smwzp5srs` packages add a physical observed càdlàg candidate,
unequal-scale band budgets with weighted residuals, finite-range upper response
windows and exact larger-transverse width-two enumeration; they do not remove
the central realization, lower-response or normalized-convergence inputs. See
[SMWZP5SRS_INTEGRATION.md](SMWZP5SRS_INTEGRATION.md). The next six independently
replayed packages add the lower diagonal Green estimate, exact physical
bracket-variation/mixed-lag identities and exact finite two-sided probabilities,
growth and stopping obstructions. The further grouped-band linear absolute-face
rate and reversible kernel/projection package improve bounds but preserve the
actual current's projected window, changing-cell and response inputs. They
leave the common intended realization, lower response and normalized process
convergence open; see [SMWZRQHOG_FIRST_INTEGRATION.md](SMWZRQHOG_FIRST_INTEGRATION.md)
and [SMWZRQHOG_INTEGRATION.md](SMWZRQHOG_INTEGRATION.md).

**Updated manuscript.** The latest supplied source is
`attachments/autoformalise-the-lean-code-rnuv/main-6.tex`, not the older
`main-5.tex`, `main-4.tex` or `main.tex`. Sections 4 and 6 changed materially:
the massive-response operator, transverse-energy comparison, long-cutoff cells,
symmetric-coefficient analyticity and occupation estimates are much more
explicit. The exact source delta and its consequences for the native gap ledger
are recorded in [PAPER_SOURCE_MAIN6.md](PAPER_SOURCE_MAIN6.md). No Lean
declaration is promoted by this source update. GitHub checks have a dedicated
workflow at `.github/workflows/checks.yml`. The physical bridge still reduces
to next-step physical small-mass and changing-scale inputs, already exposed
here.
The one-hour, narrow next-agent work order is [HANDOFF_ONE_HOUR.md](HANDOFF_ONE_HOUR.md).
It is not an assertion that a pivotal gate can be completed in that hour.

### 1. The complete dependency chain

It is helpful to keep four stages separate.

**Stage I: one actual full-plane model.**

Start with the zero-slope Gibbs law $\pi$ supplied by DKKLM. Its weak-limit
identification, translation/symmetry properties, component signs, finiteness and
radius laws must all be attached to this one law, not to separate convenient
stationary models. Then construct the checkerboard-augmented
$\widehat\pi=\pi\otimes\mathrm{Unif}\{0,1\}$ and its translation action.

**Stage II: statistical scale and physical response.**

Use the component representation and conditional sign moments to construct
cutoff fields and estimate them. Feed the actual cold-local fields into cell
problems. Prove changing-field duality, comparison, defect contraction and the
effective-coefficient growth. Identify the massive response through the glued
corrector and the residual current.

**Stage III: convergence of the actual process.**

From the cell fields construct the local correctors, their energy and bracket
error densities, and the omitted-radius residuals. Prove occupation and jump
estimates on the augmented process. Obtain continuous predictable brackets,
normalized bracket and jump errors, tightness and FCLT. Remove the corrector in
space using localization and escape bounds. Remove dyadic indexing and the
auxiliary phases separately.

**Stage IV: normalization and covariance.**

Identify the physical cutoff energy with the original height variance, prove the
martingale terminal second-moment convergence directly in $L^2$, use arrow
reversal for centring and polarization for the off-diagonal term, and transport
whole-path quenched convergence to annealed convergence. Separately use the
Green--Kubo/response/Tauberian or moment assembly for `thm:main`.

The following dependence must not be blurred:

- cell statistics do **not** supply tightness merely by existing;
- predictable bracket convergence does **not** by itself prove normalization,
  domain or filtration compatibility;
- FCLT does **not** automatically produce terminal covariance or UI;
- covariance convergence and the moment statement are not substitute paths for
  one another: the exact physical scale and generator/response dictionaries are
  essential to both.

### 2. Notation that should be fixed before writing Lean

| Object | Meaning to preserve |
|---|---|
| $\omega\in\Omega$ | Arrow configuration satisfying the ice rule: divergence zero at every vertex. |
| $h:\mathbb Z^2\to\mathbb Z$ | Face height, with $h(0)=0$ and $\omega_1(x)=h(x)-h(x-e_2)$, $\omega_2(x)=-(h(x)-h(x-e_1))$. |
| $\tau_z$ | Arrow translation, not an automatic stationary inner product on cell fields. |
| $\sigma\in\{0,1\}$ | Uniform checkerboard phase, independent of the walk. |
| $\widehat\tau_z(\omega,\sigma)$ | $(\tau_z\omega,\sigma+z_1+z_2\pmod 2)$; the invariant phase-augmented action. |
| $\mathsf C$ | Finite complementary component of the agreement-edge geometry. |
| $\chi_{\mathsf C},\varepsilon_{\mathsf C}$ | Component potential and independent symmetric sign **conditional on the geometry**. |
| $\psi_{R,L}$ | Sum of $\varepsilon_{\mathsf C}\chi_{\mathsf C}$ over the radius interval $(R,L]$. |
| $h_{\le L},\psi_{R,L}$ | Cutoff at $L$ and its successive radius increments. |
| $r$ | Cell side length. The main construction uses triadic $r=3^k$ and dyadic cutoff $R=2^n$. |
| `AEActualBandData.dyadicBand` | Native saturated all-odd-seed band, with the finite-component restriction visible almost everywhere. |
| $\bar{\mathbf s}(r,R)$ | Reciprocal pure-flux block $b^{-1}$, with $b$ the expected cell block. |
| $d(r,R)$ | Cell defect, $2(ab-1)$, satisfying $d\ge0$ and cutoffs needed by the recurrence. |
| $F,R_Q$ | Local minimizing potential gradient and physical weighted residual. |
| $\nu$ | Fixed positive weight; ultimately use a sufficiently large fixed $\nu\ge1$, then return to rate one. |
| $\mathcal V$ | Transverse spectral energy, not merely pointwise height variance. |
| $\bar{\mathbf s}_r$ | $\mathcal V(h_{\le r})^{1/2}$, so $\bar{\mathbf s}_r^2\asymp\log r$. |
| $a_T$ | $\sqrt{T\bar{\mathbf s}_{\sqrt T}}$, equivalently $\sqrt T\,\mathcal V(h_{\le\sqrt T})^{1/4}$ since $\bar{\mathbf s}_{\sqrt T}=\mathcal V(h_{\le\sqrt T})^{1/2}$. |

The radius conventions must be copied exactly. In the native band
`AEActualBandData.dyadicBand`, activity has the literal form
`scale < dualRadius ... ≤ 2 * scale`, and `dyadicScale 0 = 1/2`. One must not
silently change a diameter into a radius or an integer cut index into a real one.

An essential convention: **fixed phase is not stationarity.** Odd translations
change `phaseIncrement`. Use the augmented action everywhere cell-anchor or
offset stationarity is required. No proof should rely on treating a fixed odd
seed as invariant under all odd translations.

## I. Full-plane law, components and statistics

### 3. Gibbs law, rectangular limits and conditioning

#### 3.1 What the external Gibbs theorem supplies, and what it does not

The intended starting point is the zero-slope plane law $\pi$ of DKKLM,
[arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1). Fix the invariance
properties used below on that same law: translation, reflection,
transposition and height/arrow reversal. Every component, sign and radius
statement must be relative to it, including one common countable AE exceptional
set. The primary TeX source distinguishes the following assertions; the root
must not collapse them.

| Assertion | Exact scope |
|---|---|
| Raw rectangles | DKKLM states convergence of the unconditioned $P_{T_{M,L}}$ as $M,L\to\infty$ arbitrarily. `RectangularTorusLimitInput` represents this as convergence of `rectProbability m l` along `atTop ×ˢ atTop`, with native side lengths `m+1,l+1`. The root structure is a source/input interface, not a proof of this analytic theorem. |
| Ordered balanced cylinders | Its displayed balanced statement is $\lim_{L\to\infty}\lim_{M\to\infty}$ of $P_{T_{M,L}}[\,\cdot\mid\mathrm{balanced}]$. This is ordered convergence, not the full positive-even square sequence `balancedProbability`. |
| Balanced positive-even squares | `E1.BalancedPlaneLimit` requires the **full** sequence `Tendsto balancedProbability atTop (𝓝 E.law)`, with transposition and reflection symmetry. Neither the ordered limit nor sequential compactness constructs this record. `exists_balanced_cluster` supplies only subsequential clusters. |
| Uniqueness | Raw arbitrary-rectangle convergence identifies every raw route. `balanced_cluster_eq_of_balanced_tendsto` identifies clusters only after the full balanced limit has already been supplied. Neither is the separate DKKLM uniqueness theorem for flip-invariant ergodic Gibbs measures. |

DKKLM Lemma 18.7 does not fill the square-diagonal gap. Its separated-slice
argument gives, for fixed $L$, a floor $\eta^L$ on the conditional success of a
slice and hence
$$P_{T_{M,L}}(\mathrm{balanced})\ge1-(1-\eta^L)^{M/2}.$$
One can choose $M(L)$ growing rapidly enough to obtain high probability on an
accelerated diagonal. That does not give a bound uniform in both sizes, much
less `evenTorusVerticalPeriodProbability k → 1` or `balancedHorizontalPeriodProbability k → 1`.
The root's `BalancedDiagonalUniformity` deliberately exposes this distinction;
those two diagonal asymptotics remain separate input, not consequences of weak
convergence alone.

There is an alternative that does not assume these high-probability routes:
show every balanced cluster satisfies the genuine infinite-volume Gibbs/DLR
specification, prove the needed ergodic-decomposition statement, and apply
DKKLM's uniqueness of flip-invariant ergodic Gibbs measures. This requires much
more than balanced torus conditioning or finite exterior-height resampling.
The root currently constructs neither the full infinite-volume DLR property
nor the ergodic-decomposition identification; finite `zeroWindingMeasure_exteriorDLR`
lemmas do not discharge them.

#### 3.2 The two conditionings and their sharp defect

On the positive-even square torus, keep three laws separate:
`evenTorusProbability` is raw, `balancedProbability` conditions on vertical
period zero, and `zeroWindingProbability` conditions the balanced law further
on horizontal period zero. With
$$q_k:=\texttt{evenTorusVerticalPeriodProbability}\ k,\qquad
p_k:=\texttt{balancedHorizontalPeriodProbability}\ k,$$
the root proves $q_kp_k=\texttt{evenTorusZeroWindingProbability}\ k$ and
strict positivity at each finite $k$. These pointwise facts are not lower
floors uniform in $k$. The raw horizontal-winding probability obtained by
transposition is $q_k$, not $p_k$.

For a general probability measure $\mu$, measurable conditioning event $H$ of
probability $p=\mu(H)$ and measurable set $C$, write
$a=\mu(H\cap C)$ and $b=\mu(C\setminus H)$. Then
$$\mu(H\cap C)-\mu(C)p=a(1-p)-bp,$$
with $0\le a\le p$ and $0\le b\le1-p$. This gives the sharp bound
$$\boxed{|\mu(H\cap C)-\mu(C)p|\le p(1-p),}$$
with equality at $C=H$. No independence is used. Including Lean's zero-
conditioning convention,
$$\boxed{|(\mu[|H])(C)-\mu(C)|\le1-p,}$$
and choosing $C=H$ for nonnull $H$ shows sharpness. For $p>0$, these are the
general declarations `abs_measureReal_inter_sub_mul_le` and
`abs_measureReal_cond_sub_le`.

The asymptotic alternatives must remain explicit. If $p\to1$, the conditional
and raw fixed-cylinder limits agree. If $p\to p_*\ne0$, a separate vanishing
charged-defect/mixing premise suffices. If $p\to0$, one needs the stronger
fixed-cylinder defect $\mu(H\cap C)-\mu(C)p=o(p)$, which the generic sharp
bound cannot provide.

For flat-family statistics, a clopen event with a uniform eventual mass floor
$\delta>0$ passes that floor to a full weak limit. If such a floor holds on
balanced tori and $p_k\to1$, `eventually_zeroWindingProbability_real_floor_of_balanced_floor`
gives the eventual lower bound $\delta/2$ on zero-winding tori. Neither the
finite two-/four-torus values nor positivity at each finite size is that
persistent floor; the exact finite computations are clients, not asymptotic
statistics.

#### 3.3 How this fits with convergence

There are two separate statements to avoid confusing.

1. If balanced laws converge to $\pi$ and $p_k\to1$, the conditional defect
   identifies the both-zero-winding sequence with the same law. The cylinder
   convergence uses standard weak-limit/continuous-cylinder transport, not a
   new compactness-cluster law.
2. The stronger current-root route uses arbitrary rectangular convergence $H$,
   $q_k\to1$ and $p_k\to1$. Then the entire positive-even balanced and zero-
   winding sequences have the same limit, with no separate arbitrary-cylinder
   independence hypothesis. The theorem is
   `balanced_and_zeroWinding_tendsto_same_law_of_probability_tendsto_one`.

Neither implication constructs $H$, $q_k\to1$, $p_k\to1$ or a flat-sector
floor. Nor does balancedness imply the full exterior DLR specification,
arbitrary-component signs, or an intended DKKLM conditional sign law.
The exact definitions of the probability and denominator at every index must be
shown against the actual model before using them.

#### 3.4 Logarithmic height variance (DCHLRR/E2)

The required height estimate is
$$C^{-1}\log(1+|x-y|)
 \le\mathbb E_\pi[(h(x)-h(y))^2]
 \le C\log(1+|x-y|).
$$
DCHLRR [arXiv:1911.00092v2](https://arxiv.org/abs/1911.00092v2), Theorem 1.1,
supplies uniform two-sided logarithmic moments for the **both-zero-winding**
square-ice torus height law. The source introduces a global torus height only
when both alternating arrow counts balance in both directions. Thus
`zeroWindingProbability`, rather than merely `balancedProbability` or the raw
law, is its matching finite-volume sequence. The root's
`PositiveLogTorusDCHLRRInput` records the positive-distance analytic input;
`torusHeightSecondAverage_regularized_of_dchlrr` treats the zero/unit-distance
repair and $\log(1+d)$ explicitly.

For fixed $x,y$, height increments form bounded cylinder observables through a
finite face path. Boundedness lets the **same** zero-winding limiting law
inherit fixed-pair second-moment bounds, but it does not identify that law
with a different balanced/raw plane limit. A separately proved full
`Tendsto zeroWindingProbability atTop (𝓝 π)` supplies the required bridge;
then `zeroWinding_log_height_variance_of_dchlrr_of_cluster`, with
`φ=StrictMono id`, transfers the finite-volume bounds to $\pi$. An
`E : BalancedPlaneLimit` alone is not enough. In the high-probability route,
`balanced_and_zeroWinding_tendsto_same_law_of_probability_tendsto_one` supplies
this same-law bridge only after raw rectangular convergence, $q_k\to1$ and
$p_k\to1$ have been supplied. Otherwise this identification must be named as
an independent open obligation, e.g.
`zeroWinding_log_height_variance_of_dchlrr_of_cluster` with the actual limit
proof, not hidden as a bounded-observable formality. The manuscript's local
observable sentence therefore leaves a real marginal-identification step.

The root still consumes the uniform finite-volume DCHLRR estimates as a
hypothesis. Hash/source checks do not establish them. Arrow reversal makes
increment expectation zero under the intended plane law, hence raw and centred
second moments agree there, not under arbitrary finite conditional fibres.
These are fixed-pair limits, not a uniform maximum over $x,y$, and do not give
changing-cell statistics or a small-mass response.

### 4. Components, signs and simultaneous AE finiteness

The component strategy uses finitely supported potentials $\chi_{\mathsf C}$
with fair signs $\varepsilon_{\mathsf C}$ conditional on the **actual selected
geometry**, for one coherent family of physical components. This is a required
statistical input on the intended plane law, not a consequence of component
syntax. Its native consumer interface must be
`CoherentConsumer.CoherentE3Input`: bounded observables are transported
selected-field observables satisfying coherence. The older unrestricted
`E3PhysicalComponentSignInput` is refuted on a positive-mass charged two-torus
client and cannot be silently substituted. Restricted flat-family flips prove
only restricted-sector facts; they do not give the intended coherent sign law
on all selected finite components. Once the coherent law is supplied,
finite-stratum and countable AE constructions avoid the impossible strong
all-environment band.

On frozen finite geometry, independent fair signs for distinct physical
components give
$$E_\varepsilon[\psi_I(x)]=0,\qquad
E_\varepsilon[\psi_I(x)^2]=
 \sum_{\mathsf C\in I}|\chi_{\mathsf C}(x)|^2,$$
and `(2p-1)!! S_I^p` Khintchine moments. For arbitrary marks, signs must first
be grouped by physical component; duplicate marked faces are not independent.
The native coefficient normalization includes component multiplicity, so a
saturated one-copy sum must be identified with the intended physical field
rather than conflated with a bare marked sum.

Use the native `AEActualBandData` on odd seeds and prove, for each odd seed
$i$,
$$\text{for almost every }\omega,\quad \mathrm{FiniteComponentAt}(i.1,\omega).$$
On a stationary law, one seed tail and even translations transport this to all
odd seeds. Countable intersection handles the entire odd family, not arbitrary
uncountable coordinate exceptions. The existing helper
`actualOddFiniteField D E hradius` is a useful target interface but still
requires the genuine crossing-arm/radius input. It must not be replaced by the
empty strong `ActualBandData`, whose index is known to be uninhabitable under genuinely infinite
components.

Write, for a bounded interval $I$,
$$\psi_I(x)=\sum_{r(\mathsf C)\in I}\varepsilon_{\mathsf C}\chi_{\mathsf C}(x).
$$
For finite $I$, local support proves that the pointwise sum is finite. The
filled set of a component is confined to a bounded box, distinct components carry
different odd seeds, and zero value off a filled set fixes the additive gauge.
The height itself is not necessarily one common finite-range scalar field; do
not force it into `FiniteRangeFaceField`.

On an incident edge oriented from even to odd, exactly one component can give a
nonzero potential difference. The masked-gradient identity is therefore
$$d\psi_I(e)=dh(e)\,\mathbf1_{\{r(\mathsf C(e))\in I\}},
$$
so $|d\psi_I(e)|\le1$. This identity is used both in cell bounds and to recover
height increments along finite paths after the cutoff exceeds all incident
finite component radii. Countable AE local recovery must not be mistaken for
uniform global finite range.

### 4.1 One same-model native statistical package

Before assembling O1 or spectral/cell consumers, fix once
$D:=E.\mathrm{model}$ and retain separately:

1. a full zero-winding limit to $E.\mathrm{law}$, or a separately proved
   full-plane DCHLRR height-moment statement on that law;
2. `CoherentE3Input D`, not legacy unrestricted E3;
3. `CrossingArmTails D.π` for the **literal** DKKLM alternating-arm and
   rectangle-crossing counters, with source buffer/remote-conditioning and
   aspect-ratio restrictions translated correctly;
4. the geometric `ActualRadiusCircuitInterface` and
   `ActualSameScaleCrossingInterface`, showing that those counters actually
   trap native components and bound native same-scale counts;
5. full-plane parent/external-boundary data and the positive-circuit input,
   with all nested/alternating signs, and compatible marked conditional laws;
6. one shared finiteness witness, for example
   `hfinite := actualOddFiniteField D A hradius`, rather than separately chosen
   witnesses for each band or phase.

The first four items are distinct: an abstract tail record is neither the
geometric radius trap nor the counting relation. Once these are supplied, take
a countable AE intersection over odd seeds, finite-path height reconstruction,
marked signs, E4 nesting, dyadic scales and both phases. Keep raw source
potential versus origin-normalized potential, sign and seed translations
explicit. `CoherentConsumer.integral_originalCrossMoment_eq_unsignedCrossKernel`
is the corrected covariance core; any packaged covariance/cumulative theorem
still taking legacy E3 must first be ported to that corrected interface. There is
currently no root `CitedExternalInputs` declaration: if such a conditional
milestone is introduced, its fields must preserve these separate native gaps,
rather than placing `qip`, the desired small-mass response, normalized
`tightness/qbrsum/qjump`, or the intended changing-cell laws behind one name.

### 5. Moment bounds and conditional signs

For $j$ choose a dyadic band and set
$$S_j(x)=\sum_{r(\mathsf C)\in I_j}\chi_{\mathsf C}(x)^2.$$
Cite, with the appropriate chain of moment names, the component-count estimate
$\sup_{j,x}\mathbb E S_j(x)^p\le C_p$. This is a statistical input about
components, not an observation about a deterministic finite diagram.

After conditional sign decomposition,
$$\mathbb E[|\psi_I(x)|^{2p}\mid\mathscr G]
  \le(2p-1)!!\,S_I(x)^p.
$$
Summing disjoint dyadic bands with $|I(R,L)|\le J(R,L)$ and using
Minkowski/Jensen,
$$\mathbb E|\psi_{R,L}(x)|^{2p}\le C_pJ(R,L)^p.
$$
Summing the bands from $[1,L]$ then gives
$$\mathbb E|h_{\le L}(x)|^{2p}\le C_p(1+\log(2+L))^p.
$$
Conditional orthogonality leads to zero covariance of disjoint radius bands.
Additional local vanishing comes from finite radius, not from spatial
independence of component geometries. This is why conditional independence may
be invoked only after the geometry $\mathscr G$ is specified, and Khintchine
must not be relabelled as a Gaussian/Wick identity or as a free-fermion slice.

The same circuit-input relation produces the lower variance estimate. Positive-
probability selected-spin circuit events in disjoint annuli force a nonzero
component potential and a positive contribution, with conditional sign
orthogonality giving the required second-moment factorization after conditioning
on agreement-edge signs. Fixed-ratio intervals therefore have a uniformly positive
second moment; summing them over logarithmically many radii gives a lower estimate
of order $\log r$. It is not valid to replace
this by a generic homogenization or Gaussian height argument: square ice is not
on the free-fermion slice supplying those identities, and the selected
components' signs are only conditionally independent given geometry.

### 6. Colouring and separated-region mixing

The deterministic proper-3-colouring/height correspondence is already
formalised, so it is no longer an external gap. It identifies proper colourings
with integer heights modulo three and fixes a lift by an origin value. That
structural theorem does **not** identify the random full-plane colouring law as
Ray--Spinka's measure, nor allow an arbitrary finite torus law to be called the
full-plane Gibbs measure. The anchored-arrow versus shifted-colour marginal
identification remains required:
`balanced_coloring_identification` still has exactly this premise.
Ray--Spinka's local-mixing theorem on finite simply connected domains is not a
theorem about balanced/zero-winding tori. Bernoullicity and finite adaptive
resampling identities likewise do not by themselves construct the
separated-region coupling needed here.

The two-region argument has three pieces which should be formalised separately:

1. nested finite reveal/exploration spaces with measurable predecessor geometry;
2. a resampling law for the exterior conditional on the explored interior, via
   the Gibbs/DLR property appropriate to the selected event (not independent
   height reconstruction out of a local sample);
3. success and tail estimates of the coupled output, including positive
   potential at the specified anchor, and a further limit selecting compatible
   infinite-compatible configurations.

For a finite local observable $b$ this supplies the intended separated-region
covariance decay rather than raw independence. One form used by the paper is
$$|\operatorname{Cov}(F,H\mid\sigma)|
 \le C_q\|F\|_{q,\sigma}\|H\|_{q,\sigma}(r/t)^{\alpha(1-2/q)}.
$$
Every conditioning event must have a proved positive denominator. A weaker
finite adaptive law with exact product marginal factorisation is useful
mechanism, but does not supply the separated-region coupling or the infinite
common-height theorem.

### 7. Transverse spectral energy and the physical scale

For a centered stationary field $\psi$ under $\widehat\pi$, specify its
translation spectral measure $\nu_\psi$ by
$$\mathbb E[\psi\psi\circ\widehat\tau_x]
 =\int_{\mathbb T^2}e^{i\theta\cdot x}d\nu_\psi(\theta).
$$
The relevant transverse multiplier is
$$m_{\rm tr}(\theta)=\frac{|\mathsf A_1(\theta)|^2+|\mathsf A_2(\theta)|^2}{\Lambda(\theta)}
 =4\left(1-\frac{2\sin^2(\theta_1/2)\sin^2(\theta_2/2)}
   {\sin^2(\theta_1/2)+\sin^2(\theta_2/2)}\right).$$
with zero convention at $\theta=0$, and
$$\mathcal V(\psi)=\int_{\mathbb T^2}m_{\rm tr}(\theta)d\nu_\psi(\theta).
$$
The text uses $\boldsymbol{\mathsf A}_1=(e^{i\theta_2}-1)(e^{i\theta_1}+1)$ and
$\boldsymbol{\mathsf A}_2=-(e^{i\theta_1}-1)(e^{i\theta_2}+1)$, with
$\Lambda=|e^{i\theta_1}-1|^2+|e^{i\theta_2}-1|^2$. Check these signs against
the root rather than memorizing the multiplier as a generic four-symbol.

With $\Lambda(\theta)\!:=|\!e^{i\theta_1}-1|^2+|e^{i\theta_2}-1|^2$, the pointwise
computation gives $4-\Lambda(\theta)/2\le m_{\rm tr}\le4$ off zero. Integration gives
$$4\mathbb E\psi^2-\frac12\sum_{i=1}^2\mathbb E[(\psi\circ
   \widehat\tau_{e_i}-\psi)^2]
 \le\mathcal V(\psi)\le4\mathbb E\psi^2,
$$
provided the spectral measure has no atom at zero. The zero-atom premise is a
meaning-carrying assumption, not a condition to discard: a translation-invariant
constant component is precisely where this argument can fail.

Conditional sign orthogonality, in the corrected coherent interface, gives
zero covariance between disjoint radius bands. Their spectral measures
therefore add:
$$\boxed{\mathcal V(h_{\le L})-\mathcal V(h_{\le R})
  =\mathcal V(\psi_{R,L}).}$$
With $L\ge R\ge1$, the band moment and multiplier bounds show
$0\le\mathcal V(\psi_{R,L})\le C(1+\log(L/R))$. This additivity is essential to
slow variation and is not generally available for arbitrary stopping or a
renormalized trial field. The existing cumulative additivity packages that
still take legacy E3 or a supplied finite period must first be ported to the
coherent one-model interface.

There is also a construction behind these formulas: for each intended cutoff,
an actual real $L^2$ section on the augmented action, integrable stationary
covariances at every displacement, and a finite positive Bochner measure on
$\mathbb T^2$ representing them. A finite-template spectral sum is not that
nonperiodic Bochner measure. For the lower energy sandwich, the finite
covariance-range mechanism is one route to exclude a zero atom: a positive
zero-mode mass would persist in covariance at arbitrarily large displacement.
The $A_i$-action, its norm and the cut-off field identification must likewise
be checked. `CumulativeUniformQhcomp` does not supply the full nonperiodic
measure or `qheight`; `physicalSbar` and pointwise cutoff variance are not
synonyms for $\mathcal V$ until their separate bridge is proved.

Now set $\bar{\mathbf s}_r=\mathcal V(h_{\le r})^{1/2}$. Bounded-ratio circuit
inputs and conditional orthogonality yield
$c\log r\le\bar{\mathbf s}_r^2\le C\log r$ eventually. The sharper comparison is
$$\boxed{|\mathcal V(h_{\le r})-2\mathbb E_\pi
 ([h(\lfloor r\rfloor e_1)-h(0)]^2)|\le C.}
$$
Its argument needs the sum of protective-event discrepancies for large radius
components, conditional orthogonality between their differences, finite-path
height recovery, and the zero-mode/gradient comparison above. The remaining
interval error is bounded by $C(1+\log4)$. This is a **constant-defect**
comparison, not an unexplained numerical coefficient identity.

Consequently, $\bar{\mathbf s}_r\asymp\sqrt{\log r}$.
With $a_T=\sqrt{T\bar{\mathbf s}_{\sqrt T}}$, matching the README's
$a_T=\sqrt T\mathcal V(h_{\le\sqrt T})^{1/4}$, one obtains
$a_T\asymp\sqrt T(\log T)^{1/4}$. The paper also writes
$a_T\sim\sqrt T(2\mathbb E[(h(\lfloor\sqrt T\rfloor e_1)-h(0))^2])^{1/4}$. Do not
omit the factor two from that exact variance expression.

## II. Cell problems, comparison and physical response

### 8. Cell minimisation, duality and coarse energy

A cell datum $P=(p,q)$ pairs a potential direction $p$ and flux target $q$.
The discrete cell problem minimizes the weighted potential-gradient and solenoidal
residual for a local stream. Use the original operator $\mathcal K_g$ and the
actual boundary/gauge conventions, including boundary-half weights; do not
introduce a different solenoidal subspace by saying "div zero at all vertices"
when the formal cell convention prescribes its precise zero-normal-flux form.

Call its potential gradient $F=p+\nabla u$ and residual $R$ (also $R_Q$ for a
cell $Q$). With $\nu>0$, coarse energy is
$$\nu\bigl(\|F\|^2+\|R\|^2\bigr)=\langle P,
 \operatorname{cellCoarse}(P)\rangle.
$$
The dual residual difference satisfies the exact subtraction:
$$\boxed{\nu\|F-R\|^2
 =\langle P,\operatorname{cellCoarse}_\nu(P)\rangle-2\langle p,q\rangle.}
$$
The second formula can be proved from the standard primal-dual critical-point
identities and algebra, but the subtraction must not be forgotten during the
integrated version. A useful immediate consequence is the true finite-cell PSD
inequality
$$|\langle P,CP'\rangle|\le\tfrac12(\langle P,CP\rangle+
 \langle P',CP'\rangle),$$
by nonnegativity at $P-P'$ and $P+P'$. It compares response entries, not residual
moments. Integrating needs finite range/integrability or the direct joint map
provided for actual phase cell data.

Cell duality says the primal matrix $A$ and dual matrix $A_*$ describe a proper
self-adjoint problem. The variational inverse matrix inequality lets one infer
$ab\ge1$ for scalar expected diagonal blocks $a,b$, and the zero trial for pure
flux gives $b\le\nu^{-1}$. When $\mathbb E A$ is diagonal scalar,
$$\bar{\mathbf s}=b^{-1},\qquad d=2(ab-1).
$$
This is the exact origin of $\bar{\mathbf s}\ge\nu$ and $d\ge0$. The isotropy and
height-reversal arguments are paper-specific inputs, not algebraic identities
available on anisotropic finite orbits.

### 9. Glue potentials and preserve boundary/gauge terms

The primal gradient uses zero-boundary potentials. Added local flux adjustments
must lie in the appropriate zero-mean/solenoidal subspace, and shared edges get
the original weights. Replacing a physical residual with a simpler unknown
local stream violates the corrector equation silently.

There are two important exact identities. First,
$$\mathbf A(U;\nu,g+c)=T_c^t\mathbf A(U;\nu,g)T_c,$$
where $C_c=-2c\mathsf J$ and $T_c(p,q)=(p,q-C_cp)$. This is the **constant height
shear**, not permission to independently re-centre every child cell. Its proof
uses the change of variables $(F,J)\mapsto(F,J+\mathcal K_{c,U}F)$. The
solenoidal zero-boundary condition and cancellation of constant-coefficient
plaquette terms must be checked. If $|\psi-c|\le\delta$, the trial adjustment
$$\widetilde J=J+\mathcal K_{c,U}F+(I-\Pi_U)\mathcal K_{\psi-c,U}F$$
yields the comparison $(1+C\delta/\nu)^{-2}T_c^tAT_c\le A(g+\psi)\le
(1+C\delta/\nu)^2T_c^tAT_c$. The $\Pi_U$ projection is necessary for zero
normal flux, not a free gauge fix.

Second, gluing/energy contraction gives
$$\sum_Q\frac{|Q|}{|U|}P\cdot A(Q)P-P\cdot A(U)P
 =\nu\sum_Q\frac{|Q|}{|U|}\bigl(\|F_Q-F_U\|_Q^2+\|R_Q-R_U\|_Q^2\bigr).
$$
The local incident formula for the current $z$ uses exactly $F-R$ and is proved
by the weighted gluing and residual normal form. In the new phase version,
`tiledResidualZData_eq_gluedCellData` ensures that the left object is still the
literal $z$, including unspecified currents -- not a substituted local
approximation.

### 9.1 Harmonic/coarse Poincaré versus ordinary Poincaré

Two different inequalities must not be collapsed. The ordinary zero-boundary
Poincaré inequality bounds $\mathbb E|u|^2$ through its gradient, using the
zero-boundary potential. By contrast, `celmean` first uses harmonic-cell free
energy and reflected Neumann cell equations, and then `celpoin` gives the
coarse bound for centred cell functions
$$\|w-(w)_U\|_U\le C(C_0)(\ell\sqrt{\nu/\bar{\mathbf s}}+3^a)\|\nabla w\|_U.
$$
This controls the localized cutoff potential and oscillation for
harmonic/adjoint-harmonic residuals. It supplies exactly the weighted
localization needed in `celdec`, with the height parameter and restricted
cell-family assumptions. A package proving ordinary Dirichlet Poincaré on
one square does not instantly prove the harmonic-reflected estimate; give
that as its own native work item, with reflected vertex weights and both
adjoint equations included explicitly.

The same distinction marks the finite-graph Moser iteration used for
`qlocal`: it is a later correction-density regularity argument, not a
substitute for the earlier variational response algebra.

### 10. Fixed-cutoff contraction (`celdec`)

At fixed stream, begin with the self-adjoint minimizer residual field $z$ for a
datum uniformly rescaled by $\bar{\mathbf s}^{1/2}/\bar{\mathbf s}^{-1/2}$.
The restriction to each small cell gives an adjoint-harmonic residual field
against the old stream. The local mean flux has an exact formula in terms of
the normalized coarse matrix and its normalized $p$-projection. The exterior
vanishing of zero-extension test fields is required to use that adjoint
identity on small cells.

The analysis then has four controlled pieces:


a. **Interior localization.** Use a smooth cutoff $\chi$ in the middle half.
   The exact edge average/product formula shows that the localized energy is
   bounded by a pairing of the residual current with a localized current plus a
   height times gradient error. The error uses $3^{-n}H_n\|\nabla z\|^2$, with the
   old height maximum $H_n$ explicitly finite in the required $L^2$ sense.

b. **Oscillation and disjoint supports.** Estimate variation of $\chi$ and $V$
   on output cells and prove the local flux differs only on their boundary edges.
   This supplies the geometric sum $3^{j-n}$ of contributions and the bounded-
   overlap boundary error of order $3^{j/2-n}(1+H_n/\nu)$.

c. **Glued residual comparison.** Insert the exact cell-str energy to turn a local
   flux discrepancy into $g_j-g_n$ (the residual energy lost between scales) and
   the normalized cell matrix error $\varepsilon$. This is the only cancellation
   allowed: it comes from the exact gluing identity, not an assumption that the
   local cutoff is stationary.

d. **The closing algebraic absorption.** Localized residual drift/bracket matches
   absorb $C\sqrt{g_n}\sqrt{g_{n_0}-g_n+\varepsilon^2|p|^2}$ through Young,
   followed by rearrangement. A bad-event matrix domination and its probability
   have to remain in the final bound. Appropriate parameter choices and matrix
   expected rough bounds make them of the last nonleading order.

The final recursion has the form
$$g_n\le\theta g_{n_0}+C\varepsilon^2|p|^2+C(1+M_n)|p|^2
 \bigl[(3^{m-n}+3^{-n/2})(1+\nu^{-1}\|H_n\|_2)+\mathbb P(\mathcal E^c)^{1/2}\bigr],
$$
where $\theta=C'/(C'+1/2)<1$ after absorbing the first form. A formal proof must
record each instance of Cauchy--Schwarz, variational energy, product rule and
boundary weight. On a good event one may not assume every local cell matrix is
small simply by hoping that the cutoff is close.

### 11. Short radius change (`celshort`)

The parameters are a triadic $r=3^k$, dyadic $R=2^n$, $\nu\ge1$, small defect
$d(r,R)$, and the hypotheses given in `celshyp`. Keep the exact ratio hypotheses
$r'/r\asymp\bar{\mathbf s}^M$ and $\bar{\mathbf s}^s\le R'/r'<2\bar{\mathbf s}^s$.
Constants $a_0$, $s$, $B_1,B_2,B_3$ are picked in an order which preserves the
final moment orders and decay exponents, not as hidden unproved assumptions.


The proof sequence to separate in Lean is:


1. $\psi=h_{\le R'}-h_{\le R}$ is nearly constant on each old side-$r$ cell, after
   selecting its representative height at a plaquette. Prove `celsmall` using
   the height regularization and cell path bounds. The function $\delta_Q$ is
   genuinely cell-local and measurable; no arbitrary full-lattice constant is
   allowed.
2. The constant-height shear gives an upper bound on each aligned normalized
   large-cell matrix. The first-order residue term in $\delta_Q$ is accompanied
   by $\operatorname{tr}(S_V)$, and the gluing cross error $e_V$ is estimated
   with Hölder/Minkowski rather than a summation over child cells.
3. Dualize that matrix upper bound to obtain expected distance from identity as
   in `celnewl2`. The good event chosen in `celnewgd` simultaneously controls
   matrix domination at many aligned small cells; its probability must be
   explicitly bounded, never deleted.
4. On the protective circuit event $G$, every component of radius greater than $R$
   has constant potential on the old cell. Write $c=\psi(x_Q)$; conditional
   geometry supplies centre-independence from $h_{\le R}$, so linear gauge terms
   in $c$ cancel. The flux-side residue is estimated from $A_{qq}\le\nu^{-1}I_2$
   and the logarithmic width of $(R,R']$. The failure probability is bounded by
   $C(r/R)^\beta$, and the bad-event rough-moment contribution must be bounded
   separately using the cell rough energy and Hölder.
5. Apply the fixed-cutoff contraction `celdec` at the new cutoff and finish the
   normalization. If the old normalization gives blocks $a',b'$, then the two
   relevant formulas are
   $$d'=2b'(a'+b'-2)-2(b'-1)^2,\qquad
   \bar{\mathbf s}'=\bar{\mathbf s}/b'.$$
   This prevents losing a sign when inducting on the defect. The estimate on
   $a'+b'-2$ gives $\theta_1\in(0,1)$ by choosing $d_0$ and the lower threshold
   after fixing $\theta$ from `celdec`.
6. Derive
   $$d'\le\theta_1d+C\log\bar{\mathbf s}/\bar{\mathbf s},
   \qquad |\bar{\mathbf s}'-\bar{\mathbf s}|
    \le\bar{\mathbf s}d+C(\log\bar{\mathbf s})^2.$$

The recent phase-mean and direct-unphased budgets are useful **generalized
coefficient estimates**, not the actual short-comparison theorem. The old scalar
promoter is not required for every bounded observable, but full cell-covariance,
phase rotation and phase offset compatibility are still needed. In particular
one may not replace the expected cell matrix by a fourfold average and presume
that the direct `celiso` hypotheses are thereby satisfied on the intended law.

### 12. Long radius change (`celwide`)

The regularization convention here is
$$\rho_j=2^j(1+j)^{-a},\qquad \bar\psi_j=\eta_{\rho_j}*\psi_j.
$$
For $n'\ge n$, the maximum residual difference and geometric derivative are
estimated respectively by
$$\left\|\max_{U^+}\left|\sum_{j=n}^{n'}(\psi_j-\bar\psi_j)\right|\right\|_p
 \le C_{p,a}(1+n)^{2-a\beta/(2p)},
$$
and
$$\left\|\max_{U^+}\left|d\sum_{j=n}^{n'}\bar\psi_j\right|\right\|_p
 \le C_{p,a}(1+n)^a/R.
$$
These are different moment laws from the region-coupling decay. Do not
confuse $a$ with the exponent $\alpha$ of the latter.

For $\psi_{R,R'}$ choose a dyadic $\rho$ comparable to $L\bar{\mathbf s}^{-D}$,
and regularize the inner band from $R$ to $\rho$. The interval variance inputs
are $\|\psi^0\|_p\lesssim\sqrt h$ and
$\|d\psi^0\|_p\lesssim(1+\log R)^{a_0}/R$. Conditional sign orthogonality yields a
finite covariance range, a spectral density bound of order $\rho^2h$, and the
comparison $ch\le V\le Ch$ for $V=\mathbb E|\Pi\mathcal K_{\psi^0}e_1|^2$.
Both bounds use the transverse multiplier and the ratio interval circuits.


Define stationary mass-adjusted comparison potentials
$$v(q)=-\mathcal L_\mu^{-1}\nabla^*\mathcal K_{\psi^0}q,\qquad
 w(p)=\mathcal L_\mu^{-1}(\nabla^\perp)^*\mathcal K_{\psi^0}p,
$$
where $\mu=L^{-2}\bar{\mathbf s}^{4B}$. The first-difference and massive
multiplier estimates control $\nabla v(q)$, $\nabla^\perp w(p)$, their pointwise
potential norms and second-difference errors. A symmetric current/spectral
estimate bounds the remaining projection defect in terms of $\mu\rho^2h$;
parameters are selected so this is small compared with the desired matrix
precision. This is precisely where the general discrete Mikhlin and augmented
transference obligations recur and why a raw summable Wiener-closure route
cannot be substituted.

Now localise these fields with a smooth $\chi$ that vanishes near the boundary
and is one on the main body. If $f(q)=\nabla(\chi v(q))$ and
$j(p)=\nabla^\perp(\chi w(p))$, then $f$ is a zero-boundary gradient, while $j$
is a zero-normal-flux solenoidal field. Prove these boundary properties before
using the fields as cell competitors. Their mean vectors are zero.

Choose local microscopic potential/flux pairs from each old cell and use the added
zero-boundary variation and projection of the stream increment. This construction
retains the full datum. The deficiency has two parts:

- the discrete product rule and height/oscillation errors used to approach the
  ideal trial fields;
- dependence on the old cell matrix, represented by relative-phase means.

Combine neighbouring cells in pairs of opposite relative phase; do not discard
the left-over unmatched cell. The difference of the phase means multiplies
$Z_Q-Z_{Q'}$ and the norm of the two trial values. The cell-boundary projection
correction must be bounded without using independence of old fields and new
stream pieces.

After adding the mean actual cell micro-competitor, the upper matrix estimate is
controlled by
$$C\left[d+\frac{h^2}{\bar{\mathbf s}^4}
  +\frac{\log\bar{\mathbf s}}{\nu\bar{\mathbf s}}\right].$$
Use dual conversion of normalized matrices, with
$T=\operatorname{diag}((1+t)I_2,(1+t)^{-1}I_2)$ and $t=V/\bar{\mathbf s}^2$, to
obtain both matrix sides and hence
$\|\bar{\mathbf A}^{-1/2}\mathbb E A\bar{\mathbf A}^{-1/2}-T\|_{\rm op}$ of the
same order. The proof only gives leading coefficient correction; the error must
still be reduced when the iteration requires it.

### 13. Iteration and scale ladders (`celall`)

Initialize at sufficiently large $\nu$ using constant trial and duality. These
prove $b\le\nu^{-1}$, $a\le\nu+C\nu^{-1}\log R$, and consequently
$\bar{\mathbf s}=\nu+O(\sqrt\nu)$ with $\log R=\nu^{3/2}+O(\log\nu)$ when $R/r$ is
chosen at the fixed power $\nu^s$. Prove the initial bound $d=O(\nu^{-1/2})$.


Use a controlled cycle as follows.


1. Short contracts bring the discrepancy well below a fixed threshold, with
   $\theta_1^T$ selected so the coefficient of $d$ becomes smaller than $1/4$.
2. A long comparison of width $h\asymp\bar{\mathbf s}^{7/4}$ gives
   $\bar{\mathbf s}'-\bar{\mathbf s}=V/\bar{\mathbf s}+O(\bar{\mathbf s}^{1/2})$.
3. Apply the same fixed number $T$ of short comparisons to restore
   $d=O(\bar{\mathbf s}^{-1/2})$, while the coefficient changes only by
   $O(\bar{\mathbf s}^{1/2})$ and logarithmic radius by
   $O(\log\bar{\mathbf s})$.
4. Recompute the cutoff ratio based on the **new** $\bar{\mathbf s}$ at every
   step. Do not retain its old value. This closes the range hypotheses as well as
   the defect induction.

A completed cycle then satisfies
$$\bar{\mathbf s}_{\rm next}-\bar{\mathbf s}
  \asymp\bar{\mathbf s}^{3/4},\qquad
  \log R_{\rm next}-\log R\asymp\bar{\mathbf s}^{7/4}.
$$
Summing squared coefficients gives
$$\log(R_j/R_0)\asymp \bar{\mathbf s}_j^2-\bar{\mathbf s}_0^2.
$$
From stable powers and comparison/rounding one reaches the intended all-large-scale
statement for every sufficiently large $k$:
$$
 C^{-1}\sqrt{\log r_k}\le\bar{\mathbf s}(r_k,R_k)\le C\sqrt{\log r_k},
$$
$$
 C^{-1}\bar{\mathbf s}_k^s\le R_k/r_k\le C\bar{\mathbf s}_k^s,
 \qquad 0\le d(r_k,R_k)\le C\bar{\mathbf s}_k^{-1/2}.
$$
Gap-filling uses short-width direct gauge perturbation and long-width `celwide`,
with each new normalization computed afresh. The construction itself must remain
simultaneously a probability model, an offset/phase action and a changing cell
field on the intended Gibbs law. This is missing from the root: the finite-base
comparison lemmas are not an already fulfilled ladder.

### 14. From response matrix to small-mass response (`celmass2`)

Set $\mathcal G_\nu=\nu\mathcal S+\mathcal A$ and $F_i=-2\Phi_i$, with
$$m=r^{-2}\bar{\mathbf s}^{-2},\qquad
 \mathcal R_{\nu,i}(m)=\langle F_i,(m-2\mathcal G_\nu)^{-1}F_i\rangle.
$$
Minimize the corrected fluctuation $u$ for datum $(e_i,\bar{\mathbf s}e_i)$, tile
finite cells by a uniform offset at the same augmented phase and preserve the
zero-boundary normals. The global glue provides a stationary gradient-field
$F=e_i+\nabla u$ and flux $J$ with mean $\bar{\mathbf s}e_i$.


Under the actual cell-normalization, define its energy and dual residual summary
$$\mathbb E[\nu(\|F\|_Q^2+\|R_Q\|_Q^2)]
  =2\bar{\mathbf s}+\tfrac12\bar{\mathbf s}d,
\qquad \nu\mathbb E\|F-R_Q\|_Q^2=\tfrac12\bar{\mathbf s}d.
$$
Then subtract the pure constant directions via
$\|\nabla u\|_2=\|F-e_i\|_2$ and $p\cdot q=\bar{\mathbf s}$:
$$|\nu\mathbb E|\nabla u|^2-(\bar{\mathbf s}-\nu)|
  \le C\bar{\mathbf s}\sqrt d.
$$
Poincaré gives the separate potential estimate
$\mathbb E|u|^2\le C_\nu r^2\bar{\mathbf s}$; it is not inferred from the
oscillation estimate alone.

The weighted physical residual
$$z=\nu^{-1}((\nu I+\mathcal K_g)(e_i+\nabla u)-J)
$$
obeys $\nu\mathbb E|z|^2\le C\bar{\mathbf s}d$, because it tiles as
area-weighted incident sums of $F-R_Q$. This is the step where the recent
fair-phase two-cell gluing can be reused: the phase is averaged with
`augTranslate`, and cell incidences, boundary weights and predecessor cells are
kept. Crucially, it does not assume one fixed phase is anchor-stationary.
Remaining target inputs are changing-field `celiso` and a genuine small
defect, not just a nonzero finite-one-field bound.

**Checked direct residual-defect layer.** The 64-fold cap from
`augmentedResidualZ_sq_le_phaseOrbitMean` is a coarse cap, not the desired
small residual. After the area-uniform bound, apply
`integral_augmentedLocalDifference_eq_phase_integral`,
`localDifference_moment_eq` and
`phaseCentreResponse_eq_jointCellQuadratic` without introducing an $\eta$:
$$\nu\int_{(\Omega,\Theta)}z_i^2
 \le\int_\sigma
  \operatorname{centreResponse}_{D.\pi}
   (\operatorname{phaseObservable}(B,\sigma),P,P)
   -2\langle p,q\rangle.
$$
At an ideal `celiso` the last value equals $\bar{\mathbf s}d/2$ per axis, and
$\bar{\mathbf s}d$ in total after axis addition. This direct
fair-phase residual-defect lemma takes advantage of the exact $-2\langle p,q\rangle$
subtraction. By contrast, the coarse inequality $64O-2\langle p,q\rangle$, when
$O=2\bar{\mathbf s}(1+d/2)$, reads $126\bar{\mathbf s}+32\bar{\mathbf s}d$,
and is not an argument for the small target $\bar{\mathbf s}d$. The latter
cannot be earned by simply inserting `celiso` into the 64-fold theorem.

The checked declaration is
`AreaGluing.augmentedResidualZ_sq_le_phaseCentreResponse`, with its public
normalized identity alongside it in `AEChangingCellResidualDirectDefect`.
The separately conditional `s*d/2` specialization is in
`AEChangingCellResidualDirectDefectScalar`; its exact supplied phase-averaged
cell evaluation is not constructed. Constant-height shear now supplies exact
native celgaug conversions with nondegenerate clients. Adjacent cutoffs supply
a literal residual Young bound but discard its mixed term. A separate augmented
The transposition construction proves seed saturation and fixed-phase comparison.
Now `AEChangingCellResidualTranslatedFairPhase` also discharges the fixed-band
`hfair` equality from seed saturation and transpose invariance: the common
oriented value is independent of the anchoring phase, so it identifies the
fixed and diagonal representatives at every auxiliary phase before fair
integration. This does not substitute a diagonal integral or assert invariance
of an unrestricted band and it does not provide scalar mean-cell evaluation.
The next normalized-response layer is now checked in
`AEChangingCellResidualDihedralFourBlock`,
`AENormalizedMeanCellFixedBand`, `AENormalizedMeanCellScalarity` and
`AESaturatedFairMeanCell`. Fixed-band mixed blocks vanish by reversal;
one-phase duality gives $qq_{00}>0$ and $pp_{00}qq_{00}\ge1$. A separate
criterion equates fixed-band pp/qq scalarity with same-marked native-axis
reflection/transpose covariance, without asserting either side. After
four-observable averaging, the fair response has explicit diagonal half-trace
coefficients $a_B=(R_B(p_0,p_0)+R_B(p_1,p_1))/2$ and
$b_B=(R_B(q_0,q_0)+R_B(q_1,q_1))/2$, with positive pure-flux coefficient and
zero mixed blocks. This is not a numerical $2\bar{\mathbf s}+\bar{\mathbf s}d/2$
evaluation and does not remove the orbit average. Fair local energy/difference
transport preserves $-2\langle p,q\rangle$.

At this earlier stage, the remaining next steps were genuine same-marked canonical-field covariance,
an autonomous actual mean-cell evaluation and changing-scale defect control,
still using the same $hfinite$, local maps and phase covariance as the
two-cell package. They are not supplied by arbitrary marked-family transpose
conversion, a finite augmented client or the four-observable evaluation alone.
See `SMWYZZR70_INTEGRATION.md` for the three reviewed scopes and the exact
same-band gap.

**Complete-index saturated-field covariance.** `AESaturatedSameField` proves
that seed saturation at a fixed scale determines the complete all-odd AE band,
so its affine reindexed transposed and reflected marked representatives are
literally the original band. The actual zero-on-infinite primitives, finite
support gauges, sign orientation and radius interval are preserved. Hence the
same fixed band/phase/cell has reflection and transpose covariance and scalar
pp/qq diagonal blocks. This does not assert covariance of an arbitrary marked
subfamily, construct the intended plane law or replace the common AE witness.

`AESaturatedFixedBandNormalization` then defines the fixed-band $b^{-1}$ and
$d=2(ab-1)$ on the actual normalized native matrix. One-phase duality gives
$d\ge0$, zero trial gives $\nu\le b^{-1}$, the pure-flux coefficient is strictly
positive, and height reversal kills the mixed blocks. The literal matrix has
pp block $b^{-1}(1+d/2)I_2$ and qq block $bI_2$. These are fixed-cell algebraic
identities, not yet the autonomous fair-phase energy/residual evaluation or a
scale-uniform small estimate. The immediate next obligation is to carry this
normalization through the actual fair-phase `phaseJointCellDataMap`, retain
$-2\langle p,q\rangle$, and only then address the changing-scale response.
The later fair-phase packages below carry this normalization through the
actual `phaseJointCellDataMap`. Its independently checked `m2`/`m3` covariance
proofs are not duplicated.

**Actual fair-phase normalization and matched moments.** `AEFairMeanCellDuality`
averages Young before scaling and proves the two-axis product bound and
zero-trial $\nu\le s$ for the actual fair response.
`AESaturatedFairNormalization` defines its matrix directly on
`nativeMeanCellBasis` and proves the literal diagonal shape and its equality
with the earlier evaluated four-block assembly; no additional orbit is
inserted. `AESaturatedFairPhysical` then proves, for either native unit axis
$e_i$ and $P=(e_i,se_i)$, the actual joint-cell identities
$$\nu\mathbb E(\|F\|^2+\|R\|^2)=2s+sd/2,\qquad
  \nu\mathbb E\|F-R\|^2=sd/2.$$
The mixed terms are zero by reversal; the native unit norm evaluates
$\langle e_i,se_i\rangle=s$, so the exact $-2\langle p,q\rangle$
subtraction is retained. The matched energy is positive from $s>0$ and
$d\ge0$, not from assuming $d>0$. Its canonical coefficient aliases are
checked by `rfl`. This is not an autonomous spectral-scale statement, a
scale-uniform defect bound, a changing-cell contraction or a physical
response asymptotic. The next `AESaturatedFairResidual` and `AESaturatedFairCelener` packages
consume exactly that evaluation on the literal phase-joint law.

**Evaluated fair residual and `celener`.** `AESaturatedFairResidual` discharges
the direct residual theorem's former exact quadratic-response premise using
the matched fair evaluation, and proves both-axis bounds
$\nu\mathbb E z_i^2\le sd/2$ for the actual phase-joint residual.
`AESaturatedFairCelener` applies Fubini on the original phase-law product with
uniform offsets and obtains
$|\nu\,\texttt{cellGradientMoment}-(s-\nu)|\le s\sqrt d$ for the literal
zero-boundary Dirichlet minimizer. The condition $d\le1$ is retained.
`AESaturatedFairResidualSemantics` proves the exact two-axis decomposition
$\nu(R_i+S_i+T_i)=sd/2$, retaining all boundary-half weights and transverse
terms. A positive residual implies $d>0$, but no positive-residual example is
constructed. These fixed-cell results do not establish changing-scale defect
smallness, spectral response, E1, MainMomentStatement or QIP.

**Potential statistics and the native zero-cutoff dictionary.** The latest
`AESaturatedFairLocalStatistics` package defines the actual normalized
zero-boundary potential second moment and massive-primal quantity
$M_\lambda=2\lambda P+\nu G$. It proves direct Poincare/radius control,
$|M_\lambda-(s-\nu)|\le2\lambda N^2G+s\sqrt d$, and a common-scale estimate
with `1 <= s`, `d <= 1` and the literal `lambda*N^2*s^2 = 1` conditions explicit.
The legacy `cellMassivePrimalMoment = celmass2Primal` identity is confined to
`fieldCellDataMap` on `jointLaw`; it is not used to identify this law with the
phase-augmented product. The separate local-mass package proves
`nu * fullResidual = s*d` without dropping seam/transverse terms.

`NativePhaseJointMultiplicityDictionary` proves raw summand = component
multiplicity times one-copy normalized summand. At cutoff zero every active
component is a singleton, giving the literal native normalized field and
potential/Dirichlet dictionary on the same phase-augmented product measure.
The successor cutoff is old field plus next normalized band and cannot be
absorbed by this zero-band proof. A real four-mark sample gives normalized =
raw/4 and raw != normalized, retaining the exact obstruction outside level zero.
The next missing analytic steps are the positive-cutoff normalization/response
dictionary, successor-corrector interface, correct bounded-covariant phase
carrier and scale-dependent defect estimates, not another fixed-cell alias.

**Raw multiplicity, joint carrier and successor correctors.** The current
raw physical-component comparison gives the exact $\sum_C(m_C^2-1)A_C(x)A_C(y)$
excess and transports it through the explicitly assumed E3 sign law to the
original and phase fields; four coherent marks give a positive-level strict
counterexample. The next proof must retain these multiplicities while treating
all cross-band terms, not substitute one-copy normalization gratuitously.
The joint carrier constructs the canonical bounded cumulative field on
`Environment × Phase`, with all three native path identities one-product-law
a.e. and literal `L²` omitted increments. Its native-budget response assembly
remains restricted to genuine finite-range dictionaries and keeps the tail
budgets, `celiso`, `d <= 1` and radius conditions explicit. A formal
counterexample rules out only a universal value-preserving finite-range
substitution, not a direct augmented operator.
The successor corrector is built by subtracting the actual Euler equations,
and its massive-primal difference preserves all mixed moments. This is the
equipment needed for the bounded phase-cell/response and cutoff-comparison
steps, not a verification of those steps. No logarithmic response or QIP is
inferred.

**Bounded augmenteron trials, full diminishment and whole residuals.** The
literal bounded augmented-cell data are covariant and integrable with the
independent phase and offset, while their actual local minimizers, fluxes and
fourth gradient moments can be measured directly. The stationary tiled
potential and its true `hU4` conversion remain to be built from these objects.
`RawCumulativePhysicalComparison` expands every cross-band pair on the same
cylinder. Distinct dyadic components force coherent cross averages to zero, so
the finite-cutoff error is exactly the diagonal multiplicity-excess sum;
`integral_cumulativeNormalizedSecondMoment_le_raw` is not a matrix inequality.
Likewise the joint-phase $L^2$ `N2` forcing and existing phase `N4` budget
must be combined with this genuine carrier, not mistaken for the missing
bounded primal/dual response.

`WholeResidualStrongMarkov` closes the two whole-residual inputs to
`ConditionalResidualIncrement` for i.i.d. exponential clocks. It uses
finite-block renewal-cylinder products and infinite-product/process extension,
proving exact rate-two $N_t-N_s∼Po(2(t-s))$ for $0<s≤t$. Its
strict gap-prefix independence does not yet yield arbitrary multi-interval
independence or independence from the actual square-ice choice path.

**Tiled U4, mean-cell correction and finite clock unions.** The literal
bounded tiled potential now has a bounded L4 representative and exact
phase/offset conversion of its fourth moment. The direct Sobolev-gradient chain
gives its square-cell quotient ‖u‖²/(r²s²) ≤ 4*correctorGradientConstant(ν,G.bound),
without inventing finite-range data or stationarizing the infinite cutoff. To
get the primal-dual response one must still carry the band-source and residual
current dictionaries on that carrier.
`NativeAugmentedSuccessorResponse` keeps the mixed old/new Dirichlet moments,
and the zero difference of mean-current responses is explicitly not annihilation
of random increments. `RawCumulativeMeanCellCorrection` compares the actual raw
and normalized finite-cutoff matrices through bounded Young duality and exact
inverse-flux/pressure/potential formulas; its scalar covariance surplus must
not be promoted to matrix ordering. `CanonicalFiniteUnionJointLaw` extends
product interval-ring independence to arbitrary finite blocks of disjoint
unions with exact extended-Poisson rates, including reversed/empty intervals.
This is still short of arbitrary Borel Poisson-process characterization,
actual selection from optional prefixes and independence increments globally.

**Countably disjoint clocks, mean-cell blocks and band coercivity.** The
canonical clock now extends mutual independence from finite interval rings to
arbitrary disjoint interval families and countable unions, with exact finite
product joint laws and a correct summable-rate void probability. The dyadic
proof is exact, not schematic: lengths sum to one, shift by three gives a
disjoint independent union, and void probability is exp(-2). One-copy/countable-
union Poisson convolution and arbitrary-Borel process characterization are not
claimed.

On raw and normalized mean-cell matrices, reversal kills pq/qp blocks, while
reflection/transposition scalarizes the genuine fourfold average. The remaining
locals b, a and inverse flux have exact algebraic corrections but no numeric or
spectral identification. To compare scales, use the exact band forcing rather
than scalar positivity alone. In particular, self-testing the subtracted
minimizer now yields ν*energy_difference = ⟨R_Y,KbF₀⟩−⟨F_Y,KbR₀⟩. Weighted
Young bounds its transition by |KbF₀|²+ν⁻²|KbR₀|². This is the explicit coercive
energy term whose statistical tail must be controlled. Zero forcing forces
identical minimizers; smallness of the forcing is not asserted. The normalized
residual has extra ν⁻¹(KbF₀), with factor two.
Then U4-to-second-moment and exact common-scale omitted-stream identities give
4λu2≤16*Cν and their dual term bounds in native style, preserving ν and 2λ.
The scalar obstruction shows this is not yet a small mass/current bound or a
spectral response limit: the complete band forcing and cell/hEnergy response
must still be estimated on one carrier.

**Joint moments, row-band response, arbitrary-finite compensation and two-row enumeration.**
Native bounded fields give unconditional finite-cutoff integrability for the
literal and converted joint moments, including the unscaled old residual. The
resulting cap is not size-uniform. RowBandSmallMassSpectrum proves exact
symmetric eigenvectors, source-weight laws and mass-independent finite positive
response bounds, so nonzero source mass alone does not force a logarithm.

A true arbitrary-finite family of predictable clock/choice coefficients now
forms a martingale and compensated square on the actual history-conditioned
kernel. New spatial choices appear at their realized arrival indices, with
grid bracket sum Fi²/4. This is not cross-n projectivity or a continuum limit.

N×2 balanced states have cardinality 3^N+1 out of total
3^N+2^(N+1)+1, with exact probability formula and limit one. Balancing the
other transverse dimension, ordered slices, winding and the intended plane
law remain independent problems.

**Projective coherence, zero mode, weighted band rates and ordered slices.**
The common full observed clock/choice kernel has exact finite marginals and
canonical coefficient restriction, with joint normalized process/bracket law
preserved at common horizons. This solves discrete projectivity, not continuous
FCLT or physical observable selection.

Direct box-Cesàro averages of the normalized cumulative fields tend to zero
using 2^N covariance range; invariant components are exactly zero. This remains
a zero-frequency statement, not a spectral resolvent or response bound.

At fixed fourth moment, cumulative old bands give the N⁴ estimate and next
bands a level-uniform second-moment budget, so A_N=O(N²). Inverse-fourth-log
weights are summable on the literal augmented law. Removing that cutoff growth
still needs stronger changing-cell correlations.

Each positive N has a nonempty first-change slice family with conditional
floor 1/9 at every active edge and terminal weight 1/2, exact balanced coverage
and positive cardinality. This yields real ordered-slice probability bounds
only in the transverse-two setting, not a free full rectangle model.

**Finite two-period compensation, absolute-face conversion, sharp slices and dyadic bands.**
Two actual residual periods now form a predictable clock/coefficient martingale
and compensated-square martingale on the original history-conditioned finite
kernel. The second coefficient remains restricted to the first gap and current
state; this is not the whole next-choice spatial process or its FCLT.

The literal old-minimizer weight is bounded by the constant-datum trial and
then by an explicit old/new absolute-face moment, with no residual channel or
independence shortcut. Constant old streams have an exact equality client.
Actual nonzero smallness and joint-moment integrability remain unproved.

Actual horizontal-arrow two-torus slices have cardinalities six and four, exact
successive conditional probabilities 1/3, and sharp universal two-slice ceiling
1/3. This finite computation does not produce uniform limiting statistics.

The exact periodic source A H_lambda⁻¹ V has a low-window and open-left/closed-
right dyadic decomposition with explicit denominator comparisons, retaining
the physical Laplacian and response-amplitude normalization. Its nonzero large-
mass three-torus client is not nonzero small-mass data. No upper response or
logarithmic trace follows without genuine band-mass rates and skew-energy
bounds on the intended nonperiodic law.

**Absolute-band datum, mixed-scale obstruction and coherent rectangular transport.**
Finite-face Cauchy--Schwarz now bounds the complete old-minimizer source by
4mn times the integrated product of its coercive norm and the actual absolute
band-face square sum. This retains both F0 and the unscaled old residual and
propagates physical 2lambda through the true old/new local massive, residual
and dual-residual responses. No smallness of the new absolute datum is proved.

The actual normalized two-by-two old and one-by-one new finite-orbit cells have
new zero defect but nonzero old/new mixed potential and current inputs, with
explicit positive lower bounds and equator q*c^2. This rejects a zero-input
shortcut without implying a changing-scale contraction.

One conditionally constructed rectangular E1 realization now carries balanced
and full both-zero-winding convergence, centred-height variance and shared
finite-component cumulative-cell symmetry on the same law. Raw convergence,
slice floor, nonzero limiting horizontal probability, mixing, DCHLRR and radius
statistics remain explicit premises, not constructions of the intended model.

**Full four-face weak endpoint, band stability and capped brackets.** All
eight augmented first/second-corrector rows now have non-vacuous mass-uniform
weak-(1,1) bounds. Finite PiLp 1 union thresholds assemble them into genuine
vector estimates with full constant 4Σ(rowConstant), and the same vector is
matched AE to the actual phaseFaceMapLp massive-corrector output. This is not
strong L1 or discrete Mikhlin.

The actual massive successor's complete old-minimizer forcing controls its
massive corrector difference, normalized residual and local dual-residual
increment, with radius, ν and 2λ retained. Signed polarization increment admits
precise Hilbert CS propagation using complete/old-potential sources and
old/new sum energies. Native cumulative corollaries preserve hfinite and the
specified integrability premises. These do not prove smallness of absolute band
data or glued current/seam/transverse corrections.

The capped-current holding Exp(2) decomposition now computes capped variance,
unfinished variance and the nonzero capped/unfinished covariance, summing to
1/4. A current-history kernel has conditional mean zero and exact conditional
bracket cappedBracket_h ∫F² on the actual partial-trajectory law. At h=log 2,
normalized east bracket is (15−16log2)/(64log2)>0 and mixed cross bracket
log2/8−3/64>0. This supplies interpolation data, but not yet a common
multi-arrival martingale or Whitt/J1 convergence.

**Actual strict flux, polarization and observed moments.** A signed corner
inside the original normalized four-torus gives exact local flux 59/62. Its
mean bound q₀≤3965/3968, qnew=1, current c≥3/3965 and positive equator are a
strict finite-model obstruction, not changing-scale contraction or E1.

The huge residual-current gap becomes algebraically explicit:
Π=ν(E‖F‖²−E‖R‖²), Mλ=2λV+C/2−ν‖p‖²+Π/2, and Z+H+T=2D. At matched fair data
ν(Z+H+T)=sd, with the negative −νH−νT terms retained in the current-only
identity. The exact Cauchy bound uses √(sd/2) and √(4s+sd/2) separately; no
small defect/current or physical response is inferred. A nonzero saturated
two-by-two band is checked at λ=(4s²)⁻¹.

For actual observed residual-gap weighted bounded spatial observables,
conditional mean zero and second moment (1/4)∫ΣF_i² are now proved on the
genuine prefix-conditioned partial-trajectory kernel, with genuine condExp
and compProd integrability on positive strata. The spatial law is not IID.
A native diagonal client gives raw mean 3/4 and exact conditional second
moment 3/8. This is not spatial independence, optional stopping, a finite-time
Brownian bracket, tightness or QIP.

**Concrete B1A1 weak endpoint.** The first massive corrector's east and
diagonal B1A1 phase-gradient rows now have mass-uniform weak-(1,1) bounds on
every stationary augmented model for every μ>0. Their raw offsets are
[1,0] and [1,1], with opposite face signs. Generic untruncated signed/reflected
action transfer preserves the finite raw B1A1 constant on genuine full lattice
rows. Both wnorm and all-input HasWeakType forms are proved; the two-torus
phase sign supplies a nonconstant unit-L1 client. Do not infer strong L1,
whole weak-vector, B1A2/B2A1, general singular-Mikhlin or physical response.

**Residual currents, ordered clock/choice histories and conditional height
variance.** The direct second-moment/dual bound is not a complete response:
a constant bounded augmented field can have zero corrector and zero direct
mass/stream budget while the genuine residual-current two-axis moment is
4c²‖p‖². This computes a precise missing term; it does not disprove the direct
estimate or provide its missing physical hEnergy comparison.

For complete band forcing, absolute face data on the actual old minimizer give
Sband≤4δ²(‖F₀‖²+ν⁻²‖R₀‖²), with an unconditional finite-cell absSum version
and exact constant-field sharpness. This locates the datum absent from the
three increments, but does not bound it statistically or equate it with the
separate omitted full-height tail. On changing normalization, the exact
relation e=(d/2+c²)/b′ makes weak equator equivalent to simultaneous zero new
defect and zero current, while e=d₀/2+q₀(p−p₀)+c identifies the mixed inputs
still to be bounded. The nonzero unequal-scale client computes no numerical
response, and the strict obstruction retains its strictness premise.

The canonical rate-two clock has arbitrary finite ordered whole-path block
laws and simultaneous AE-cadlag transport, without an optional-stopping claim.
Finite clock-plus-choice observations have explicit conditional Exp(2)
residual-gap times prefix-conditioned partial-trajectory laws on positive
strata; later choices are not declared independent of their past, and the
zero-count stratum is not promoted.

The actual augmented Green mass μ⁻¹ yields two-sided massive resolvent inverses
and |μ−ν|μ⁻¹ν⁻¹ defect on every Lp, including both stream correctors with their
mass-dependent constants. This is not discrete Mikhlin. Finally, a prescribed
E1 limit plus p_winding→1 identifies the complete both-zero-winding sequence
with the same law. Under PositiveLogTorusDCHLRRInput, its literal centred height
variance has two-sided log bounds, with a nonzero 4/3 antipodal calculation and
an explicit qhcomp premise downstream. The rectangular raw limit, both winding
limits and analytic positive-log input all remain hypotheses, not E1/QIP closure.

**Direct second moments, ordered blocks and exact forcing obstruction.** On
the actual augmented bounded product carrier, the tiled zero-boundary potential
has u2≤U.m²*g by the exact vertex-weight covariance conversion and horizontal
Poincare estimate. Thus 2λu2+νg≤(2λU.m²+ν)g. This can replace the constant
U4-only mass term in the direct dual budget only when the genuine cell-gradient
bound g≤CG*s is supplied; the native N4/N2 budgets remain explicit. It is not
an infinite-volume hEnergy or a changing-scale response.

Changing old normalization to a′=ab₀ and b′=b/b₀ gives the exact identity
d=2b′(a′+b′−2)−2(b′−1)². A probabilistic/contraction step therefore needs an
upper bound on the new equator and a current-residual normalization. The
nonconstant unequal-cutoff client verifies the statement's applicability, but
does not supply those bounds; the equal-pressure arithmetic obstruction is not
a physical weak-equator model.

For deterministic r≤s, the canonical exponential clock now has a whole-path
triple product law: coupled past, the entire truncated middle increment path,
and fresh future. AE monotonicity handles natural subtraction; this is not an
optional-stopping or actual choice-prefix theorem. Finally, for a constant
covariant field every native band increment vanishes while the complete old-
minimizer source can be 4c²(p₀²+p₁²). Any usable band bound must include the
omitted full-height-minus-cutoff/datums, not merely the three native increments.

Split omitted increments into stream intervals and error $t_n$:
$$d(h-g)=d\bar h_{>R}+dt_n.$$
Use the mask-gradient and region regularization to obtain the eighth-moment
scales
$$\|\max_{Q^+}|t_n|\|_8\le q_n,
\qquad \|\max_{Q^+}|\mathrm d\bar h_{>R}|\|_8\le b_n,
$$
with $q_n$ and the product $r^2\bar{\mathbf s}^2b_n^2$ small enough for the
actual sequence. Their product estimates use ordinary finite-radius cell
moments and bounded masked-stream operators. No positivity assumption
of old/new field independence is needed; Hölder bounds on cell suprema are
performed first and then passed to the infinite-radius series.


The exact glued correction
$$(m+\mathcal L_\nu)u+F_i =
 mu+\nu\nabla^*z+\nabla^*\mathcal K_{\bar h_{>R}}
   (e_i+\nabla u)+\nabla^*\mathcal K_{t_n}(e_i+\nabla u)$$
is checked in the $H^{-1}_{m,\nu}$ dual topology, where
$\|v\|_{1,m,\nu}^2=m\mathbb E|v|^2+\nu\mathbb E|\nabla v|^2$.
Dual-norm estimates for every term lead to
$$
\|(m+\mathcal L_\nu)u+F_i\|_{-1,m,\nu}^2
 \le C_\nu(\bar{\mathbf s}d+\bar{\mathbf s}^{-1}).
$$
**Mass parameter convention.** The paper writes $m=r^{-2}\bar{\mathbf s}^{-2}$,
whereas many Lean interfaces use $\lambda$ for a resolvent mass. These must not
be identified casually. `JointCelmass2Comparison` displays $2\lambda$ in its
decomposition. If it is used for the source's $m$, the appropriate comparison
is $m=2\lambda$; hence the normalized response needs the bounded-ratio argument
already given, not an unsupported ratio-one identification. The return-to-rate-
one interface `scaledMassiveResponse_base_sandwich` uses base mass
$\lambda/\nu$ with factors $\nu^{-1}$ and $\nu$, and its renaming must also be
recorded in the statement assembled later.

The invariance of the arrow-generated subspace under the generator and adjoint
lets one identify the exact resolvent corrector with the glued cell corrector;
say this explicitly when removing the auxiliary offset and phase. Subtracting
that exact corrector from $u$ bounds the norm defect by the same
error. Comparing
$\|v\|_{1,m,\nu}^2=\mathcal R_{\nu,i}(m)$ then yields
$$|\mathcal R_{\nu,i}(m)-(\bar{\mathbf s}-\nu)|
 \le C_\nu(\bar{\mathbf s}\sqrt d+1).
$$

Because $d_k\le C\bar{\mathbf s}_k^{-1/2}$ and
$\bar{\mathbf s}_k\asymp\sqrt k$, at $m_k=r_k^{-2}\bar{\mathbf s}_k^{-2}$,
$$\mathcal R_{\nu,i}(m_k)\asymp\sqrt{\log(1/m_k)}.
$$
Do not claim monotonicity for an arbitrary nonreversible response. Instead use
the operator variational form to compare bounded mass ratios
$H_m+B^*H_m^{-1}B$: bounded mass ratios compare their resolvent responses with
bounded multiplicative errors. After the sequence is bounded below and above
with ratios, use ratio-comparison to get two-sided estimates at all small mass.


For $\nu>0$, the symmetric coefficient change gives
$$\nu^{-1}\mathcal R_{1,i}(m/\nu)\le\mathcal R_{\nu,i}(m)\le
\nu\mathcal R_{1,i}(m/\nu).$$
This recovers the original rate-one physical response. The Green--Kubo identity
is then proved with the local drift, mass-zero correctors and actual
$L^2$-integrability, not just matrix extrapolation.

### 15. From response to the second-moment target in time

Green--Kubo supplies the continuous-time displacement/resolvent dictionary. The
mass $m$ and $\lambda$ dictionary must be checked against the root acceleration
and resolvent conventions before taking a final exponential factor and normalizing.

The associated time-only statement is
$$\boxed{C^{-1}t\sqrt{\log t}\le\mathbb E|X_t|^2\le Ct\sqrt{\log t}.}
$$
The Laplace bound is instrumental in reaching it, not needed in the README.
Stationarity of the walk increments provides the physical proof:


- let $N(t)=\mathbb E|X_t|^2$. By increments stationarity,
  $\mathbb E|X_t-X_s|^2=N(t-s)$;
- use the $L^2$ triangle inequality and Cauchy-Schwarz, then integrate to control
  a time integral of $N$ in terms of $N(t)$;
- for the lower estimate, split at multiples $nt$ and apply the upper bound within
  short intervals (using the sum $e^{-n/q}$ and $n^2 e^{-n/q}$). Choosing a
  fixed $q$ larger than a constant closes the inequality.

When the source uses Tauberian conversion, do not assume response monotonicity
or an exact asymptotic without a comparison result. Any moment assembly should
also retain integrability of time moments, so differentiation, integration and
stationary bounds are legitimate. `QipMainMomentAssembly` and
`PaperTransverseScaleBridge` can consume the actual terminal covariance and
squared log-scale bounds, but pathwise weak convergence alone does not supply
terminal UI. Their direct moment arguments therefore have to be proven rather
than inferred from the QIP picture.

## III. Quenched process and tightness

### 16. Auxiliary phases and local correctors

Use an odd offset period where convenient. The phase-augmented process carries
arrow env, checkerboard phase, and uniform offset; define its translation by
translation of all three with the phase/offset increment. Uniform offset makes
local cell means stationary. The quenched hypothesis for $n,i$ is the joint all
axes/paths statement, not just a real axis occupation formula.

For fixed datum $p=(e_i,\bar{\mathbf s}e_i)$ let $u_{n,i}$ be the stationary
zero-boundary cell potential at phase/offset. Define the local density
$$d_r^p:=\text{vertex average}(|F|^2+|R_U|^2),$$
and, in the normalized current convention,
$$g_r^p:=\bar{\mathbf s}^{-1}\text{vertex average}(|F-R_U|^2).$$
Critical missing facts are
$$\mathbb E g_r^p\le C(\log r)^{-a},\qquad
|\mathbb E d_r^p-2\bar{\mathbf s}|p|^2|
 \le C\bar{\mathbf s}(\log r)^{-a}.
$$
This is `qmatrix`, not just an identity of deterministic cell matrices.

The cell local conveniences give decompositions $d_r^p=b_r^d+\nabla^*V_r^d$,
$g_r^p=b_r^g+\nabla^*V_r^g$ satisfying, at standard normalized choices,
$$
\mathbb E|b_r^d|^2+\mathbb E|b_r^g|^2\le C\bar{\mathbf s}^8,
$$
$$
\mathbb E|V_r^d|^2+\mathbb E|V_r^g|^2\le Cr^2\bar{\mathbf s}^{14},
$$
$$
\mathbb E\langle|F|^4+|R_U|^4\rangle_U\le Cr^2\bar{\mathbf s}^8,
\qquad
 \|\|u\|_\infty+\|\psi\|_\infty\|_k\le C_k r\bar{\mathbf s}^3.
$$
The local maxima and error densities from `qlocal` need both primal and adjoint
boundary equations. The graph gluing and the duplicate-boundary-vertex
construction is where one checks nonnegative rates and invariant weights before
using Moser iteration.

### 17. Compensated forward/backward currents

For square-integrable edge currents $V_j$ define jump sums by evaluation on
arrival, and subtract their natural compensator. For its backward counterpart,
reverse arrivals and apply the adjoint rates. The compensated forward formula is
$$
M_t^V=A_t^V-\int_0^t\sum_j(c_{e_j}V_j-c_{-e_j}T_{-e_j}V_j)(\eta_s)ds.
$$
The backward martingale is defined similarly with the time-reversed trajectory
and adjoint rates. Adding them gives the exact Wu forward/backward identity
$$\boxed{\int_0^t\nabla^*V(\eta_s)ds
 =M_t^V+\widehat M_T^V-\widehat M_{(T-t)-}^V.}$$
The deterministic-time no-jump event and left limits at $0^T$ are explicit.
Run both arguments first on bounded currents and extend in $L^2$ via truncation.
Doob and stationarity yield
$$\mathbb E\sup_{t\le T}\left|\int_0^t\nabla^* V(\eta_s)ds\right|^2
 \le C T\mathbb E|V|^2,
$$
which is the basic `qcur` estimate. It handles divergence currents, not an
unbounded local function directly, and is the base of current-tail and drift
bounds.

The actual predictable-basis issue must not be hidden: conditional projections
of occupancy at fixed times are not automatically common predictable paths.
For one such path use prefix reconstruction/null-completion or a direct
identification with a known compensator. If that is the chosen route, the root
explicitly retains `R,hnull`; it is not a theorem by abstract conditional
expectation. The nonconstant diagonal-arrow obstruction is a warning that strict
prefix reconstruction is only one route and may be false, not disproof of QIP.


For scalar centered $v$ and a symmetric operator $H$ set $w=(T^{-1}+H)^{-1}v$.
The above current method and spectral resolvent norm estimates produce
$$
\mathbb E\sup_{t\le T}\left|\int_0^tv(\eta_s)ds\right|^2
 \le CT\langle v,(T^{-1}+H)^{-1}v\rangle.
$$


### 18. Local occupation estimates (`qoccup` / `qavsum`)

For localized bounded functions with bounded radius dependence $L$, write
$v_0=v-\mathbb E[v\mid\sigma,\theta]$, where $(\sigma,\theta)$ are the phase and
offset. Region coupling bounds covariances of $v_0$ with a translate, the symmetric
walk controls annealed translation frequency, and nonzero phase characters
have gap at least $cr^{-2}$ (here the offset has odd period $r$). Integrating
along massive resolvent gives a bound of shape
$$CK^2\left[T^2\min\{1,(L^2/T)^{\gamma/2}\}+Tr^2\right],$$
where $K$ truncates $v$. The tail of the local function is handled by
Markov and $\mathbb E b^2/K$ rather than by pretending it is bounded.

Add this to the divergence-current bound. Making the truncation level $K=
\bar{\mathbf s}^{40}$, accelerated threshold $T_n\bar{\mathbf s}^{-\delta}$, and
choosing the fixed triadic side $r_n$ so $r_n/\sqrt{T_n}$ is comparable
with $\bar{\mathbf s}_{\sqrt{T_n}}^{-A}$ yields
$$
\mathbb P\left(\sup_{t\le m}\left|\int_0^{tT_n}
 (f_{r_n}-\mathbb Ef_{r_n})(\eta_s)ds\right|>T_n\bar{\mathbf s}_n^{-\delta}\right)
 \le C_m\bar{\mathbf s}_n^{-12},
$$
for $f\in\{g^p,d^p\}$. The exponents are selected in order: finite moment order
and $a_0$, then $s$, then $A$, with
$\delta<\min\{a,1/8\}$ and $\gamma(A-s)>100$ where $\gamma$ is the separated-region decay exponent. `qgood` records, on one good event across all $n$,
$$\int_0^{mT_n}g_{r_n}^p(\eta_s)ds
 \le C_mT_n\bar{\mathbf s}_n^{-\delta},
\qquad \int_0^{mT_n}d_{r_n}^p(\eta_s)ds
 \le C_mT_n\bar{\mathbf s}_n.
$$
That global event is a basis for current truncation, not merely a counting
argument.

### 19. Omitted drift and its eighth moment

At cutoff $R=2^N$, let $\bar\psi_j=\eta_{\rho_j}*\psi_j$ for intervals beyond
that cutoff. The weighted derivative sum of excluded heights $v_R$ is defined
by its absolutely convergent moments. Distinguish:


- explicit resolvent multiplier estimates at each band,
  $$\begin{aligned}
  \|\nabla w_j\|_8&\le C\min\{1,\sqrt T(1+j)^{a_0}2^{-j}\},\\
  \|w_j\|_8&\le C\sqrt T\min\{1,\sqrt T(1+j)^{a_0}2^{-j}\},
  \end{aligned}$$
  and
- the summation across $j$ after dividing the cutoff index at a log-scale.

The sum of these bounds is of order
$$\ell_T:=1+\log^+(\sqrt T/R)+\log\log(3+T),
$$
with the corresponding resolvent potential norm
$\|w\|_8\le C\sqrt T\ell_T$. For each adapted current $\nabla w$, use the forward
and backward embedding, eighth-moment power martingale expansion and absorption
at one half before Fatou. The additional residual $T^{-1}w$ is of order
$\mathbb E|w|^8$. Consequently
$$
\mathbb E\sup_{t\le mT}\left|\int_0^tv_R(\eta_s)ds\right|^8
 \le C_mT^4\ell_T^8.
$$
At the chosen scales, $\ell_T\lesssim\log(2+\bar{\mathbf s})$. The chosen
interval moment bounds require general Mikhlin/transference support. A
(non-summable) raw Wiener-norm approximation obstruction does not prove this
process estimate; it records exactly the missing operator theorem, not a reason
to assume it implicitly.

The other omitted current estimates repackage them into $c_{n,i}$ with
$$\mathbb E|c_{n,i}|^2\le C\bar{\mathbf s}^{-100}.
$$
They consist of the explicit stream residual and a Riesz representer for
stationary-gradient pairings. Do not infer that the current constructed by Riesz
representation is predictable or adapted merely because its operator exists.
The dual current form belongs to the generator/corrector decomposition
$$-2(\Phi_i+\mathcal G u_{n,i})=v_R+\nabla^*(z_{r,i}+c_{n,i}).$$
This replaces drift by known scalar errors plus divergence currents.


### 20. Drift-error summation and FCLT prerequisites

Define
$$M_{n,i}(t)=X_i(t)+u_{n,i}(\eta_t)-u_{n,i}(\eta_0)
 -\int_0^t(\Phi_i+\mathcal G u_{n,i})(\eta_s)ds.
$$
Quenched Dynkin formulas on finite time intervals establish martingales,
predictable local finite-variation brackets/versions and square integrability.
Square-integrability and bounded rates alone do not take care of arbitrary time
identity, so the projected current/unfinished-null visibility or explicit
variance computation has to be preserved.

For $p=e_1,e_2,e_1+e_2$, define $q_r^p$ by the raw jump product
$$q_r^p=\frac12\sum_j\bigl[(1+\omega_j(0))F_j^2
 +(1-T_{-e_j}\omega_j)(T_{-e_j}F_j)^2\bigr].
$$
Then $\langle p\cdot M_n\rangle_t=\int_0^tq_r^p(\eta_s)ds$ is a continuous
predictable bracket **if** the occupied process is proven continuous/locally
integrable on that filtration. On a grid there are useful Doob covariance
identities, but a naive application of conditional time law without global grid
continuum filtrations must not pretend it supplies the required continuum
bracket.

The following steps must be shown with normalized residuals explicit:


1. **Drift error.** Truncate each component of the residual current $z_{r,i}$ at
   $a_T\bar{\mathbf s}^{-\delta}$, apply bounded-jump Freedman to its truncated
   path with the good bracket cap $C_mT\bar{\mathbf s}^{1-\delta}$, then estimate
   removed tails with `qcur` and cell fourth/eighth-moment bounds. The current
   $c_n$ has squared mean at most $C\bar{\mathbf s}^{-100}$, while $v_R$ is
   controlled by its eighth-moment estimate.
   Summing the tolerances gives `qerrsum`.
2. **Bracket error.** Use `qbrack`,
   $$q_r^p=\tfrac12d_r^p-\tfrac12\nabla^*(\omega_j(0)F_j^2)_j
     +\varepsilon_r^p,\qquad
     |\varepsilon_r^p|\le C\sqrt{\bar{\mathbf s}g_r^pd_r^p},$$
   on `qgood`, Cauchy--Schwarz gives the **pathwise**
   $$\int_0^{mT}|\varepsilon_r^p(\eta_s)|\,ds
     \le C_mT\bar{\mathbf s}^{1-\delta/2}.$$
   This is not a square-mean bound on $\int\varepsilon$; its good-event
   quantifier is essential to the subsequent quenched-probability estimate. Use the divergence-compensated
   current bound with its $r^2\bar{\mathbf s}^6$ threshold-error, and
   `qavsum`/the $d_r^p$ mean to obtain `qbrsum`. The expected value of the $p$-density is not $2\bar{\mathbf s}|p|^2$:
   `qmom` gives $\mathbf Ed_r^p=2\bar{\mathbf s}|p|^2+O(\bar{\mathbf s}(\log r)^{-a})$,
   whereas divergence has expectation zero, and
   `qbrack` gives $\mathbf Eq_r^p=\bar{\mathbf s}|p|^2+O(\bar{\mathbf s}(\log r)^{-a/2})$.
   Time integration multiplies this by $T$, yielding the deterministic piece of
   the normalized bracket rather than a postulated Brownian bracket.
3. **Jumps.** The jump of $p\cdot M_n$ along a given coordinate arrow is the
   matching $F_j$. Use bounded rates, stationarity and fourth-moment cell
   estimates to get `qjump`: the normalized fourth-jump sum is bounded by
   $(r_n^2/T_n)\bar{\mathbf s}^6$, summable at the desired scales. Then for
   almost every augmented environment the quenched fourth-jump series tends to
   zero, and Cauchy-Schwarz gives the squared-largest-jump bound.


The precise goals are
$$\sum_n\mathbb P\!\left(\sup_{t\le mT_n}\left|\int_0^t
   (\Phi_i+\mathcal G u_{n,i})(\eta_s)ds\right|
   >\epsilon a_{T_n}\right)<\infty \qquad (\text{`qerrsum`}),
$$
$$\sum_n\mathbb P\!\left(\sup_{t\le m}\left|a_{T_n}^{-2}
   \langle p\cdot M_n\rangle_{T_nt}-t|p|^2\right|>\epsilon\right)<\infty
 \qquad (\text{`qbrsum`}),$$
and
$$\sum_n\mathbb E\sum_{t\le mT_n}
   \frac{|\Delta M_n(t)|^4}{a_{T_n}^4}<\infty
 \qquad (\text{`qjump`}).
$$
Each is summable over $n$ on the actual sequence; the indices $m$ and direction
vectors $p$ are fixed separately.

Count $m\in\mathbb N$ and $\epsilon\in\mathbb Q_+$ so Tonelli gives **one
common AE event** on which all these normalized drift/bracket errors vanish in
quenched probability and the squared maximal jump tends to zero in the relevant
quenched sense. More explicitly, for a quenched probability $p_n(\omega)$,
$$\sum_n\int p_n(\omega)\,d\pi(\omega)<\infty
 \quad\Longrightarrow\quad \sum_np_n(\omega)<\infty$$
for a.e. augmented $\omega$ by Tonelli; in particular $p_n(\omega)\to0$, and
Borel--Cantelli upgrades summable event probabilities to eventual path events.
The jump conditions use the analogous quenched expectations. Intersect
countably over $n$, integer horizons, positive rational tolerances, axes,
$p\in\{e_1,e_2,e_1+e_2\}$, and integer localization radii. This is not an
uncountable all-environment intersection. A stronger almost-sure-in-$T$
statement still needs a direct summability/Cauchy or subsequence argument;
additional time-grid selection must preserve the same filtration and not
replace the martingale by a convenience process.

### 20.1 The actual process interface behind Whitt

When citing Whitt's theorem, tightness is part of its proof once its
hypotheses hold: local square-integrable martingales, bracket maximal-jump
control, squared-process maximal jumps and pointwise predictable-covariation
convergence. The root's
`tendstoInDistribution_normalizedAcceleratedCorrectedBoundedPath_of_whitt`
has exactly those inputs (plus global martingale and integrable conditions),
not an additional free tightness premise. Internal tightness and characterization
of convergent subsequences are distinct from its hypotheses, whereas a native
re-proof of Whitt or an alternative Aldous proof must supply them explicitly.
For example, a compensated Poisson martingale $N_t-\lambda t$ has
deterministic predictable quadratic variation $\lambda t$ but is not Brownian:
its process jump sizes do not satisfy the Brownian maximal-jump condition.
Bracket existence alone is therefore not enough, and tightness by itself
cannot supply the missing martingale/covariation assumptions.

Also, the bracket integral is not automatically the process used by the current
bounded-path interface. The root has `CorrectedPredictableCovariationCondition`,
`CorrectedBracketJumpCondition`, `CorrectedProcessJumpCondition`,
`CorrectedBracketConvergence`, `MemLp 2` and the continuous-bracket jump
reduction as separate obligations. In particular, a desired interface such as
`H n : ℝ → WithLp 2 (ℝ × ℝ)` describes a **deterministic** compensator, while
the actual paper uses a path-dependent occupied-time compensator:
$$-\int_0^t(\Phi_i+\mathcal G u_{n,i})(\eta_s)ds.$$
That compensator depends on the arrows, the offset, the checkerboard phase and
the actual clock/choice history. A scalar offset average such as
`environmentMarginalTrialValue` is not the same pathwise object. Generalizing
this vector interface to an augmented path-dependent compensator—or constructing
a direct adapter retaining the usual raw-kernel marginals, sample space and
filtration—is required before one can instantiate Whitt. The augmented
clock/choice/environment sigma algebra and null completions must describe the
same history for every jump/bracket/product-martingale statement. If corrected
natural filtrations are retained instead, prefix reconstruction, null visibility,
projected current residue and a continuous/predictable version must all be
resolved there.

At corrector removal, no second independent raw tightness proof is needed on
that route: the corrected FCLT plus a Slutsky argument at identity time is
one admissible route. The growing-ball corrector maximum and first-exit
comparison must nevertheless be proved, rather than deduced from bracket
convergence.

### 21. Corrector removal, tightness and arbitrary times

Once the cited Whitt hypotheses hold on the actual augmented process, they
yield the corrected FCLT $a_{T_n}^{-1}M_n(T_nt)\Longrightarrow B_t$.
No second raw tightness proof is required if the following localization and
Slutsky route is completed. The source's deterministic `H n` mismatch has still
to be repaired first, as explained above.

The right process substitution is not to drop $u_n$: it is to prove its
 bounded-horizon normalized maximum is negligible.

For $L>0$, $La_T$ encloses $O((La_T/r+2)^2)$ relevant cells. Use uniform finite
cell moment $(k=8)$ and a union bound to obtain
$$\mathbb P\bigl(\max_{|x|\le La_T}|u_n(\widehat\tau_x\omega)|
 >\epsilon a_T\bigr)
 \le C_{L,\epsilon}(r/a_T)^{k-2}\bar{\mathbf s}^{3k}
$$
and increase $A$ until the exponent is below $-12$, so summing over $n$ works.
To first exit $\tau_{n,L}$ from that ball, the endpoint is within one unit of the
boundary if $\tau_{n,L}\le mT_n$. Stopping the corrected martingale and applying
closed-set weak upper bounds gives
$$
\limsup_n\mathbf P_\omega(\tau_{n,L}\le mT_n)
 \le\mathbb P(\sup_{t\le m}|B_t|\ge L-1),
$$with a small perturbation of threshold handled carefully. The right side tends
to zero as $L\to\infty$, so escapes of bounded-order horizon have vanishing
probability. For each fixed $L$, first establish eventual-in-$n$ corrector smallness on
that spatial ball, and let $n\to\infty$ while using the escape comparison.
Then let $L\to\infty$ to obtain
$$\sup_{t\le m}|u_n(\eta_{T_nt})-u_n(\eta_0)|/a_{T_n}\to0
$$
in quenched probability. Keeping the prescribed sequence (or a further
subsequence selected for it) fixed during this last step distinguishes
localization on one bounded horizon from the open-ended time horizon.

To prove convergence at arbitrary $T$, choose dyadic $T_n\le T<2T_n$. Use the
cutoff additivity to prove $a_T/a_{T_n}-\sqrt{T/T_n}\to0$ uniformly on each such
interval. Any subsequence has $T/T_n\to c\in[1,2]$ after restriction, and the
continuous time change identifies $c^{-1/2}B_{ct}$ with $B_t$. This step needs a
slowly varying scale; constant corrector scale or sum-radius tail alone is not
enough.

Finally remove the auxiliary phase: the quenched walk depends only on arrows,
not on checkerboard or offset integration. Integrating the phase-augmented
quenched path law over the product phase law proves the quenched law for the
original arrow environment. No cheating by writing an arbitrary stationary phase
model as $\pi$ is permissible.


Finally, assemble bounded-horizon whole-path $J_1$ convergence on the raw
original walk using the corrected FCLT and corrector-removal/Slutsky interface.
Convergence of a different auxiliary grid helps only once the grid, filtration
and path law are identified with those of the actual process. The subsequent
arrow-AE quenched convergence uses `annealedLocalJ1Convergence_of_ae_quenched`
with the existing strong path measurability; this annealing step uses bounded
continuous tests and no terminal uniform-integrability premise.

### 22. Annealed covariance and UI

The last step is not an application of a universal expectation exchange under
weak convergence. Use the exact second-moment identities.

Arrow reversal gives $\mathbb EX_T=T\mathbb E\Phi=0$. The zero-boundary Poincaré
bound gives $\mathbb E|u_{n,i}|^2\le Cr^2\bar{\mathbf s}$, hence
$$\mathbb E|u_{n,i}(\eta_T)-u_{n,i}(\eta_0)|^2
 \le4\mathbb E|u_{n,i}|^2\le Cr^2\bar{\mathbf s}.
$$
Keep both corrector endpoints and all three drift components. The paper's
full normalized terminal residual estimate is
$$\frac{\mathbb E|X_i(T)-M_{n,i}(T)|^2}{T\bar{\mathbf s}_n}
 \le C\left[\frac{r_n^2}{T}+(\log r_n)^{-a}
   +\bar{\mathbf s}_n^{-101}+\frac{\ell_T^2}{\bar{\mathbf s}_n}\right]
 \longrightarrow0.$$
The terms use respectively the two corrector endpoints,
`qcur` on $z_{r,i}$, the auxiliary current $c_{n,i}$, and the fourth root of
`qlow8`; none is an implicit terminal-UI assertion. Meanwhile, for
$p=e_1,e_2,e_1+e_2$,
$$\frac{\mathbb E(p\cdot M_n(T))^2}{T\bar{\mathbf s}_n}
 =\frac{\mathbb E q_r^p}{\bar{\mathbf s}_n}\longrightarrow|p|^2.$$
Cauchy--Schwarz and the physical scale comparison then give the diagonal
moments, while polarization from $p=e_1+e_2$ gives the off-diagonal zero. All
of this happens on one actual augmented/annealed model and is independent of
the separate quenched/annealed path convergence.

For every $S$ in $[T_n,2T_n]$, use the cell choice indexed by $T_n$, prove
these same estimates uniformly in $S$, and use
$a_S^2/(S\bar{\mathbf s}_n)\to1$ uniformly. This, rather than terminal weak
convergence alone, passes the direct covariance argument to arbitrary times.
Separately, bounded continuous path functionals and the existing strong path
measurability transport quenched whole-path weak convergence to annealed weak
convergence; no terminal UI is required for that transport.

The direct proof does more than weakly identify covariance: it proves the exact
normalised terminal $L^2$ moment through martingale bracket expectation and an
explicit residual estimate. It is still not generic terminal UI. Any alternative
proof using weak convergence plus expectations needs terminal UI or uniform
square domination. A raw Poisson count upper bound that grows at logarithmic
scale will not suffice for terminal UI or for full bracket localization.

### 22.1 Current direct covariance reducers

Two useful direct reducers are
`normalizedIdentityCovariance_of_corrected_polarized_L2`, which consumes
corrected axis limits $1,1$, corrected $e_1+e_2$ limit $2$ and normalized
residual $L^2$ errors tending to zero; and
`normalizedIdentityCovariance_of_corrected_L2`, which instead consumes every
normalized corrected terminal product limit to $\delta_{ij}$, with the same
residual condition. Both also require their displayed `MemLp 2` premises.
They do not ask for terminal-product UI. Their current fixed, bounded-
observable interface must first be generalized to the paper's changing,
augmented, not globally bounded corrector family, with the same sample offsets,
phase and filtration.

The alternative UI route
`normalizedIdentityCovariance_of_terminal_product_sq_bounds` explicitly requires
a uniform bound on actual normalized terminal products; it is not free
justification of that bound. The direct martingale residual proof given above
avoids it by using bracket expectations and error-$L^2$ control, just as the
paper's Step 8 does. Do not relabel a raw count or fixed-horizon class-DL bound
as terminal UI.

## IV. A concrete formalisation order

### 23. Separate interfaces from pieces of proof


Suggested nested inputs, each independently testable:


1. **Common law/data:** the literal Gibbs model, translations/isometries/reversal,
   proper-colouring law, AE finiteness, finite seed boxes, sign laws and cell phase
   maps. Prove and retain full balanced/diagonal/rectangular quantifiers selected
   by the source; no strong empty all-environment band.
2. **Statistical objects:** component invariants, radius-arm/circuit tails,
   conditional Khintchine and separated-region covariance decay. Attach each
   downstream theorem to its exact dead assumptions rather than naming all
   inputs `hprop`.
3. **Finite-cell layer:** full minimizers, dual form, shear/gluing, local
   integrability and phase-exact offset maps. Prove any side conventions before
   importing assertions as a native main lemma.
4. **Changing-cell ladders:** fixed defect contraction, short and long
   comparison, and induction with recomputed normalization. This is not the
   earlier centralized lemma `celiso` newly renamed; preserve norm/threshold
   quantifiers.
5. **Physical response:** actual corrector gluing with local $F,R,z$, omitted
   currents, dual resolvent equations, two-sided mass interpolation and return
   to $\nu=1$. Large estimates on `16` finite-augmentation clients cannot be
   elevated into this bridge.
6. **Local statistics:** qref local maxima, finite fourth/eighth moments,
   density-decomposition and region covariance/occupation errors. Separate
   these from finite enumerated clients.
7. **Continuous process:** common right-continuous predictable covariation on a
   common filtration and the conditional variance assuming no more than actual
   reconstruction/null visibility. Prove a full-time Ohm law before taking a
   wire-grid limit.
8. **Quenched path assembly:** one common AE event on which normalized drift/bracket errors and normalized
   maximal jumps vanish, then apply Whitt, localization,
   arbitrary times and phase removal.
9. **Covariance and moment:** direct terminal second moments and elementary
   internal Tauberian assembly once the physical normalization is identified.
   The README now correctly advertises only the time inequality; intermediate
   Laplace bounds need not be displayed there but still matter in the proof.

### 24. Pre-Lean checks that avoid common false steps


- Write cell-data types and flux constraints before proving a theorem about
  `coarseOperator`.
- Distinguish $\mathbb E$ on $\pi$, $\widehat\pi$, offset-augmented law, and
  probability conditional on a flat family, drawing the measure in the statement.
- Show every conditional expectation using `IsFiniteMeasure`, `Integrable` and
  measurability of a genuine cell joint map, not only a nice-looking operator
  formula.
- If a full-time version is required, do not conclude it from a measurable
  representative per fixed $t$: patch all $t$ on one path with cadlag/local-BV
  continuity, then check predictability and null-set visibility.
- Do not mark an external theorem complete merely because a related underlying
  combinatorial fact has been proved: a GFF limit, a coupling etc require their
  actual statistical hypotheses. In particular, the DKKLM GFF theorem is not a
  replacement for the square-ice component/circuit inputs used here.
- Strong finite-orbit clients are obstruction tests, not the infinite Gibbs law.
  Translation-invariant diagonal-arrow processes are useful pilot processes but
  their normalized deterministic bracket is not changing-cell qbrsum.

## V. Reliable verification without 33-minute iterations


### 25. Two-level build strategy

The present full registry remains the checkpoint, not an optional side project:
it catches instance collisions, name conflicts, bad imports and axioms.
However, during mathematical development use **two levels**:

1. a new local module plus its real client, direct full signature and standard-
   axioms audit, compiled against a private symlink/hardlink overlay of the
   current root cache; then
2. a full root aggregate check of that module and complete registry gate at
   integration checkpoint, not after every small hypothesis edit.

This keeps errors close to the new statement while preserving the full root
certificate. Private reproducers should use only canonical `PicksTheorem.*`,
`SquareIce.*` and `Carleson.*` imports (not private paths in the delivered
modules), no foreign OLEans, and the exact pinned Lean 4.33.1/Mathlib.


The cached build script preserves dependency hashes already: it invalidates
changed local modules and dependents, as well as changed configuration. The
namespace relocation correctly forced a wide elaboration. No cache deletion
should be used to "speed up" such a valid recompilation.

### 26. Measured optimization targets


- Use `--jobs 2` for ordinary audits. The registry already supports that flag.
  The latest completed gate took 1,265s for resumed dependency compilation, then
  **1,065s for the audit stage** (about 18 min), versus about **33 min** serial.
  Keep `--jobs 1` for memory-heavy enumerations if needed; the four-torus kernel
  filter previously reached approximately 10GB RSS. Two such computations should
  not run in parallel on a 15GiB VM.
- A background gate avoids the foreground one-hour limit and leaves progress
  visible. It must be coupled with reading final exit status and the
  `Verified N audits ...` freshness sentinels; interruption is not success.
- For future engineering work, add an **opt-in private development cache**;
  this is currently only a design, not an implemented or trusted replacement
  for the global gate. Key every successful audit record by its exact name,
  audit source bytes and complete transitive local cluster hash, plus the
  verifier semantic digest, ordered registry manifest, configuration digest,
  Lean executable/version and the declared external-artifact fingerprint
  policy. Separate execution semantics from the `AUDITS` list so adding an
  audit need not invalidate all earlier entries. Any source, configuration,
  semantic or environment mismatch must invalidate the entry.
- Store positive successes atomically in a private `.scratch/audit-cache`,
  including source/config/import fingerprints, return code, complete stdout
  bytes and digest, and exact registration identity. Never seed trusted
  entries from historical logs. Missing, malformed, failed, superseded or
  partial entries are diagnostic misses. On a hit, replay stdout in
  registration order and reapply all axiom, sorry and error checks.
- Always run the final source scan live. Use a single-writer lock and
  pre/post source/config/artifact snapshots, rejecting a mixed or unstable run
  before printing global success. A cache-assisted development run must print
  explicit hit/miss/accounting and never claim a from-empty or complete fresh
  verification. The uncached complete registry with `--jobs 2` remains the
  integration checkpoint. Do not race it with another root build or audit
  sweep, and do not raise workers beyond two without suitable aggregate
  memory measurements.
- Direct `lean foo.lean` consumes existing OLEans; after a source change it
  is not a check of the current dependency graph until the dependency-aware
  build has succeeded. Use real client probes against a private overlay during
  development and the complete gate at integration.

The occasionally heavy kernel enumerations, type-class proof search and global
cache invalidation remain actual costs, not removable bookkeeping. Recompressing
proof scripts or dropping clients is therefore not a sound general performance
fix. The largest gains come from not rechecking unchanged contexts during
ordinary experimentation, rebuilding when the math really changes, bounding
parallelism by memory, and using resumable per-audit state with explicit
invalidation.

### 27. Final acceptance checklist


Before calling any attempt at this blueprint "formalised":


- the exact `qip` proposition with its scale and all three conclusion clauses is
  proved, not only a conditional local bracket;
- primary external/cited inputs are simultaneously instantiated at the intended
  Gibbs law, with the separate diagonal/rectangular/conditional distinction in
  the statement itself;
- changing-field `celiso` and `celall` are proved at every required scale, at
  least as conditional statements constraining the real changing-cell model,
  rather than transplanted from a scalar/finite-orbit corpus;
- the predictable-bracket, jump, drift-residual and terminal-moment estimates
  share the correct normalization and filtration, including mixed terms and
  completed/holding residues;
- quenched compact-horizon whole-path $J_1$ holds along $T\to\infty$: either
  the complete cited Whitt hypotheses establish tightness internally and the
  corrector-removal/Slutsky route transfers it to the raw path, or an
  independently proved native FCLT supplies its own tightness; then arbitrary
  times and auxiliary phases are removed;
- the time covariance is identified, and the separate second-moment target is
  assembled with stationarity and normalization;
- no `sorry`, placeholder declarations or custom axioms appear. The full root
  build and full registered audit list pass, with only standard Lean logical
  axioms. Cached aggregate imports do not replace that verification.

This is the mathematical route in the paper. Each finite verified module can
support it, but there is no sound shortcut that replaces these unresolved inputs
by their names.
