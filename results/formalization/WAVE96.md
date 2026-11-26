# Wave 96: changing-cell, scale, projection and winding interfaces

**Verified scope.** Swarm `smwwvs5tz`, Lean 4.33.1 and pinned
Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, developed from root
commit `54f912b5fbf56facf1f8a5211ffe8054e6202902`. Six bounded submissions
were accepted: G, A, F, D, C and E. Directions H and B ended abandoned but
left useful artifacts; those were separately reproduced by the coordinator and
are **not** board acceptances. The complete integrated gate passed at **990
modules / 699 audits / 919 aggregate imports / 1,182 artifacts**. Literal
`qip`, conditional QIP, `thm:main` and `MainMomentStatement` remain unproved.
A solved fragment board is not a proof of the paper.

## Five accepted directions G, A, F, D and C

Each of these five submissions was independently read and replayed by the
coordinator:

- **G / m8, 18 declarations.** `ActualCutoffPositiveMassCellStatistics` and
  client: for bounded covariant fields and positive `ν`, the canonical
  amplitude `max (max 1 (2*G.bound)) ν⁻¹` makes the actual positive-mass
  minimizer/fourth-energy estimate `50*area(U)*sν^8`. Square cells give
  `50*N²*sν^8` under `jointLaw`. Joint measurability and integrability are
  proved, not just arithmetic. The literal normalized dyadic field retains its
  explicit all-seeds AE component-finiteness premise. The unit-bounded
  east-arrow physical stream perturbation is nonconstant (values 1 and -1 on
  diagonal/reversal), and its genuine finite-orbit rect22 client at ν=1/4
  is bounded by `50*2²*4⁸ = 13,107,200`. Crucially, the new bounded-covariant
  integral is **not** the separate `FullPlaneWalk.coordinateFourthCellMoment`
  for finite-range fields. The old finite-range sextic-tail interface remains
  unbridged. Source bound/mass amplitude degrades like ν⁻¹ as ν→0; radius
  decay/growth, physical-scale comparison, full-plane finiteness, general band
  nonconstancy and small-ν conclusions remain open.

- **A / m2, 13 declarations.** `CorrectedNaturalMixedZeroArrival` and client:
  uses `condExp_bot` and the actual initial residual-gap/choice law. Initial
  completed Hermitian Doob density equals the raw initial product moment.
  The unfinished mixed product has density as conditional mean, the complete
  unfinished mixed residue minus that density, and current occupation the
  same density. The full current+residue correction has conditional mean zero,
  and the product minus fixed occupation minus completed-holding residual also
  has conditional mean zero. Successor cases preserve all mixed self/cross
  terms; the k=0/succ split establishes these statements on every count
  stratum. This is not unconditioned deconditioning, a joint-natural projection
  or a mixed martingale. All common continuous-time versions, predictable
  refined brackets, actual `R,hnull` and convergence remain open.

- **F / m6, 23 declarations.** `SingularSheetRawPhaseControlledCompatibility`
  and clients: all-finite-cutoff parity dictionaries use the actual augmented
  translation, not a replacement phase. Exact defects are
  `2*(inner E_Nu O_Nv + inner O_Nu E_Nv)` for complex bilinear forms and
  `4*Re(inner E_Nv O_Nv)` for squared norms. Norms agree iff that real cross
  term is zero. On the explicit four-step translation-fixed subspace,
  involution cancels the even horizontal part, so phase outputs lift ±the odd
  part and complex inner products agree. Nonzero period-four client has self
  inner real part 4/9 and nonzero odd part. A different six-periodic example
  identifies cutoff three with cutoff two and gives unequal squared norms 6
  and 2/3, refuting universal cutoff-three compatibility. This is preparatory
  to raw/phase norm identification, not an operator-norm identification,
  untruncated approximation, singular Mikhlin/CCW or QIP result.

- **D / m4, 17 declarations.** `PaperTransverseScaleBridge` and spectral
  client: `transverseEnergyAmplitude V r = sqrt(V r)`, and the actual
  paperSpatialScale is the manuscript `sqrt T * sqrt(sqrt(V(sqrt T)))`. Its
  square is exactly `T*sqrt(V(sqrt T))`. Eventual `c log r≤V≤C log r` yields
  the hscale input of QipMainMomentAssembly with constants `sqrt(c/2)` and
  `sqrt(C/2)`; the lower half log radius supplies the factor 1/2. Native
  DCHLRR/zero-winding transfer bounds only original-height energy
  `2*heightSecondMoment π ((floor r,0),0)`. A separate explicit `|V-H|≤K₀`
  (qhcomp) is indispensable to obtain the physical logarithmic energy and hence
  qip⇒MainMomentStatement, not inferred or renamed as proved. Unit spectral
  weight at (π,0) has mass 1, energy 4, and unit-time squared scale 2: variance
  and transverse energy are not definitionally the same. Full-plane augmented
  cutoff spectral measure, zero mode, qhcomp, phase/Gibbs identification,
  `π=D.π`, qip and unconditional MainMomentStatement stay open.

- **C / m3, 20 declarations.** `CellJoinedReflectedEnergy` and client:
  optional H/V edge transport preserves collapsed seams and orientation in
  the squared composed gradient. Target edge fibres have at most three starts
  in the gradient coordinate and three transverse coordinates, so at most nine
  bonds. Each transverse coordinate weight is at most twice its target. Hence
  the actual weighted horizontal, vertical and unnormalized energies after
  reflection are each bounded by `9*2=18` times the base energy for every
  function on a native rectangle. This repairs the abandoned two-endpoint/36
  route, not by deleting seams. A nonconstant corner function on the one-cell
  has exact reflected/base horizontal ratio 15; bound 18 is not claimed sharp.
  No solenoidal/minimizer/model condition was inserted, and no physical Moser/
  Sobolev iteration, changing-cell estimates, response or QIP follows.

Accepted reproduction receipts (each independently rerun):
`.scratch/review-smwwvs5tz/m8.log`, `m2.log`, `m6.log`, `m4.log`, `m3.log`.
No new axiom-free declarations were reported by these packages.

## Accepted E — the old striped ratio vanishes (`d7/m5`)

`TorusLimit/BalancedStripedRatioVanishing` and client supply ten declarations.
Independent reversals of the $m^2$ edge-disjoint even/even directed
checkerboard faces inject into actual `ZeroWindingEnvironment (2*m)`. Ice and
both winding cancellations are proved natively, and lower-left arrows recover
all Boolean choices. Hence

$$2^{m^2}\le N_{\mathrm{ZW}}(2m)\le N_{\mathrm{Balanced}}(2m).$$

For the particular former striped ratio
$r(m)=2\binom{2m}{m}/N_{\mathrm{Balanced}}(2m)$, the elementary bounds
$\binom{2m}{m}\le2^{2m}$ and $m^2\ge3m$ for $m\ge3$ give
$r(m)\le2(1/2)^m$. The literal Wave 95 ratio sequence therefore tends to zero
and has no positive volume-uniform floor. Clients prove $r(1)=2/5$ exactly,
$16\le N_{\mathrm{ZW}}(4)$ as a lower bound only, and $r(3)\le1/4$.

This **does not** estimate the full complementary-winding sector or its
integral, decide its limiting density or any cluster parameter, or establish
Gibbs/DKKLM identification, mixing, height statistics or QIP. It rules out only
the old two-stripe injection as a positive-floor mechanism; the full complement
may have entirely different behaviour. The coordinator reran `reproduce.sh`
successfully, obtaining matching ten direct/aggregate standard-axiom reports,
fresh principal/client and exact 903+2 aggregate, and unchanged baseline
source/cache inventories. The submitted source hashes match that replay.

## Late independently reviewed artifacts, not board acceptances

**H / m1, eight declarations.** `QuenchedJ1TerminalCovariance` plus its audit
client was an abandoned run, but contains two non-vacuous results. The explicit
logarithmic-order function `logarithmicPaperSbar r = sqrt(log(1+r²))` gives
sbar² = log(1+T), forcing the *old raw-count fourth moment majorant* to tend to
infinity at each fixed positive horizon; the older uniform count criterion
cannot be used at physical logarithmic normalization. This is an obstruction to
that majorant, not to the physical corrector itself.

Independently it identifies the horizon-one annealed terminal product with the
literal normalized full-plane entry. Quenched local J1 convergence plus a
**uniform bound on actual terminal-product squared moments** therefore yields
`NormalizedIdentityCovariance`. This is the missing UI/now-product-square
implication at the literal definition; it does not discharge physical UI or
supply the path limit. The annealing/horizon-one measure identities use the
actual clocks and regular fallback, no reconstruction claim.

The original client had a documentation-comment parser error:
`/-- Direct schema... -/` attached to command syntax. The coordinator preserves
that failed log. Only the leading doc-comment delimiter was changed, to module
comment syntax `/-! ... -/`; the principal was not edited, and no declaration
or proof term was weakened. Fresh principal/client/full-root aggregate and
independent identical direct/aggregate audits pass with eight probes each and
only permitted axioms, under `.scratch/review-smwwvs5tz/m1-late/`. All baseline
source/cache state remains unchanged.

**B / m7, seventeen declarations.** `CorrectedNaturalJointInitialVisibility`
and client use both corrected coordinates on the good one-arrival stratum at
time one. Adding the deterministic diagonal drift back to a measurable joint
path recovers raw displacement. Countable rational time detection recovers the
first gap, and terminal nonzero displacement recovers the first directed choice.
The actual `jointInitialPastObservation` is measurable and has exact first
prefix value there, including preservation of the *restricted* quenched
pushforward measure. The positive-mass lost-prefix cylinder recovers both gap
and south choice, and the explicit old one-axis collision is separated. This is
**only the initial prefix**: no higher-prefix reconstruction, all-strata,
full-time occupation compensation, `R,hnull` or null completion is proved.
It does not contradict the earlier one-axis obstruction or make a general
nonzero-corrector visibility claim. `REPRODUCE.sh` was independently rerun
with fresh principal/client/root+candidate aggregate, 17 direct and 17 aggregate
standard-only reports, and matching source/cache inventories.

## Combined verification and integrated gate

The private combined overlay included all sixteen new modules against the
unchanged Wave 95 root and had **919 aggregate imports**. Its final paired
reports contained **126 direct and 126 aggregate probes**, all with only
`propext`, `Classical.choice` and `Quot.sound`, with no new axiom-free
declaration. Accepted packages contribute 101 probes (91 from G/A/F/D/C and ten
from E); the two late artifact sets contribute 25. All sixteen integrated
sources matched their independently replayed hashes.

The intermediate root gate, including the fourteen G/A/F/D/C/H/B modules,
passed at **988 modules / 698 audits / 917 imports / 1,180 artifacts / 2,463
unique integrated probes / 13,495 permitted axiom groups / 47 unique
axiom-free declarations**. After E was accepted and its two modules and one
audit were registered, the final complete root build and all registered audits
passed at **990 modules / 699 audits / 919 imports / 1,182 artifacts / 2,473
unique integrated probes / 13,515 permitted axiom groups / 47 unique
axiom-free declarations**. All 2,473 integrated probe names are unique.

Authoritative outputs are [`BUILD_990.log`](BUILD_990.log) and
[`verification/run-990.log`](verification/run-990.log), with machine counts in
`verification/wave96-targeted-pass.json` and hashes in
`verification/run-990-checkpoint.sha256` and
`verification/wave96-sources-and-audits.sha256`. The intermediate
`BUILD_988.log` and `verification/run-988.log` are also retained. The final
build passed and the final 699-audit registry exited successfully after about
14m40. Compilation was cache-assisted and incremental, not from empty.
Several coordinator audit **launcher** attempts were killed by short
foreground timeouts before a corrected complete invocation; their partial logs
remain in scratch and are not gate receipts. No Lean statement was weakened or
replaced during those retries.

## External-input boundaries and remaining native work

The main README now distinguishes full proved, partial proved and not proved
at all for the exact external DKKLM, DCHLRR, Ray–Spinka, Mikhlin/CCW, Ransford,
Moser, Wu, Freedman and Whitt inputs. Wave 96 changes no external row to full
proved. In particular `PositiveLogTorusDCHLRRInput` and `qhcomp` remain
explicit hypotheses; a cited theorem or conditional transfer is not proof of
its intended square-ice instantiation.

The next critical native work is arbitrary-$k$ joint prefix reconstruction and
law preservation; all-count pre-stopping/joint-natural projection; a faithful
bounded-covariant replacement for the finite-range cell consumer or a precise
obstruction; a same-model Gibbs/component/sign/radius package; physical cutoff
spectral `qhcomp`, zero-mode treatment and small-mass response; singular
nonperiodic approximation and normalized natural brackets; and terminal
product UI, maximal-path tightness, corrector removal and Whitt/FCLT assembly.
The final literal `qip` and moment corollary are not promoted by this wave.

Existing immutable reuse receipts were rechecked before these next directions.
Narrow public searches for Lean covariation/square-compensator and Skorokhod
$J_1$ martingale-tightness mechanisms returned no new candidates. That is not
a nonexistence claim. Known LevyStochCalc and conditional-variance/Aldous
sources remain inspection/adaptation leads only; no new external code was
imported into Wave 96. GitHub synchronization remains scheduled for Wave 98
under the five-wave cadence, not this checkpoint.
