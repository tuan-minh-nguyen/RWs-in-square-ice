# Full square-ice QIP: current strategy and critical path

## Status and acceptance of strategy versus proof

This is the working plan for the **full formalisation**, not a claim that QIP is
proved. `qip`, the proposed cited-input conditional QIP, and `MainMomentStatement`
remain open. The latest completed gate has **1,308 modules and 852 audits**,
with 22,030 permitted axiom groups and 348 axiom-free declarations. The nine
source/client modules and four audits from `smwykyr97` are integrated; their
mathematical scope is recorded in `SMWYKYR97_INTEGRATION.md`. The
arbitrary-limit, balanced high-probability, reconstruction/null-visibility,
changing-cell nonlocal and remaining Whitt/FCLT inputs are still unproved.
The new 160F and (9216/ν)K² bounds are specifically for the phase mean.
Every accepted fragment below is bounded by its actual hypotheses; none is an
integration certificate for the main theorem.

The literal paper target is in `attachments/autoformalise-the-lean-code-rnuv/main.tex`,
`qip` (lines 335–344). The corresponding definition, not a proof, is
`SquareIce.FullPlaneWalk.QuenchedJ1.qip` in
`SquareIce/Probability/QuenchedJ1Statement.lean`. Its three parts are:

1. almost-everywhere quenched convergence of the scaled whole trajectory on
   every bounded horizon in the real Skorokhod J1 topology to standard planar
   Brownian motion;
2. the corresponding annealed whole-path convergence;
3. normalized covariance tending to `I_2`.

The manuscript scale agrees with the implemented `paperSpatialScale`: both are
`a_T = sqrt(T * sbar(sqrt T))`, where `sbar(r)^2` is the actual cutoff-energy
quantity, not an arbitrarily supplied scale. No covariance-only or
finite-dimensional substitute is acceptable for `qip`.

## Recommended critical path

### 0. One actual model with one physical normalization

E1 first has to supply the intended plane law, not an arbitrary stationary
model. Balanced reflection is now proved, and the native rectangular family
has exact square/even-square reduction. An arbitrary rectangular limit still
has to be supplied or proved; the additional diagonal balancedness probability
`evenTorusVerticalPeriodProbability k → 1` remains a separate input. DKKLM's
ordered-cylinder conditioning bound does not prove this diagonal assertion.

On that common model, identify the actual selected/conditional sign field,
bounded relevant components, radius/count laws and section-normalized height.
The new coherent-E3 coefficient class fixes the earlier unrestricted
sign-modulated-observable defect, and a finite two-component flip ensemble
proves genuine conditional fair signs. It is not the full-plane law. The
finite-DLR/coherent-consumer directions are therefore ahead of downstream
moment asymptotics, not optional alternative sketches.

Assert E2/E3/E5 and the other cited theorem inputs only in source-faithful
form with visible hypotheses. They form a useful **conditional proof stage**,
but those premises are subsequently native obligations for the full proof.

### 1. Complete the natural continuous-time joint process

Prove a compatible whole-future clock/arrival construction, not just fixed
marginal Poisson counts. It must preserve the corrected spatial past, include
all future intervals and subsequent outgoing choices, and expose the real
natural filtration and conditional expectations. An artificial IID sequence
or a restart that loses the past cannot support the QIP.

Then adapt the forward/backward martingale decomposition at this actual
process with the original environment-process state and stationarity.
Fixed-time count laws, grid compensations and prefix constructions are inputs
to this work, not substitutes for it.

### 2. Establish physical cell statistics and the small-mass response

The necessary chain is physical height components → quantitative changing
cell statistics → spectral/full-field current control → one-/two-sided
small-mass logarithmic response. Specific scalar-cell estimates, finite-mass
Green–Kubo formulas, kernel endpoint bounds and geometric motif clients do not
replace that chain.

Priorities here are the remaining nonperiodic source/spectral estimates,
actual changing-cell moment controls, corrected Schur/nonlinear defects and
the missing analytical mechanisms (true Moser/CBC/Mikhlin/transference inputs
where the proof uses them). A named theorem may be used as a transient
source-faithful hypothesis; the desired physical response itself must not be
buried in `ExternalInputs`.

This route is mandatory for the physically correct normalization and for
`MainMomentStatement`. It does not automatically produce a J1 process limit.

### 3. Pass from finite-time controls to the continuous joint bracket

Use existing compensated-square and grid results to construct actual
joint-natural covariation and match its deterministic normalized limiting
bracket. Include same-block cross terms and the terminal residue, with
pointwise-in-time integrability, a right-continuous process version and the required
predictability. The paper's `qbrsum` needs a summable bracket error on the
eventually selected subsequence, rather than a theorem with the desired
normalized convergence as a field.

The relevant condition cannot be discharged by defining a new `QIPInput` that
already contains normalized bracket convergence.

### 4. Prove quenched tightness and the martingale FCLT

The relevant manuscript steps are `qerrsum`, `qbrsum` and `qjump`: summable
uniform drift/bracket errors and fourth-moment jump control after scaling,
followed by a quenched FCLT. Using Whitt requires actual stopping/localization,
predictable-bracket and jump conditions with original versus augmented path
law handled on a common space.

Finite Aldous calculations, a fixed-time fourth-jump sum and J1 measurability
are useful, but are not a substitute for mesh-uniform modulus/tightness and
quenched subsequence selection. Large-kernel or rough-cutoff counterexamples
must not be hidden in an assumed convergent approximation. Preserve the
largest-jump and truncated-current conventions so that the spatial corrector
is removed uniformly on bounded horizons.

The related local PDF is a three-dimensional Manhattan/Matheron–de Marsily
paper (`Quenched_invariance_principle_for_random_walks_divergence_free_environments.pdf`).
Its mechanisms are relevant, but its model, geometry and analytic estimates
are not square ice. Local `main-2.tex` and the square-ice manuscript must be
used to compare actual arguments, not to import the conclusion of another
model.

### 5. Assemble the three real QIP conclusions

Use existing path-restriction/corrector-removal and quenched-to-annealed
transports only after proving the corrected-process convergence. Carry the
same standard Brownian model through all three conclusions. Prove its
continuity/local-horizon measurability and planar isotropy where those lemmas
are genuinely missing.

Covariance requires normalized corrected terminal moments and vanishing
corrector/drift residuals, plus real UI or appropriate moment domination.
A raw clock-count majorant that blows up under the physical scale cannot
serve as terminal UI. The axis sum alone needs the existing diagonal and
isotropy reduction for the off-diagonal identity covariance.

The proposed conditional target `CitedExternalInputs → qip` is an assembly
milestone. It is not completion unless every premise is either proved natively
or the report explicitly retains the conditional status. Full QIP subsequently
requires discharging genuine source inputs E1–E7 as applicable, with no custom
axioms or placeholders. E8 can remain ordinary published theorem applications
only after all their native hypotheses are established.

## Recently closed and live directions

The `smwy13iux` and `smwy191jj` runs have ended with bounded acceptances only.
Their latest four independently replayed packages are:

- a constructive four-state zero-winding four-torus fibre, with exactly two
  disjoint four-point physical components, a positive conditioning denominator,
  exact conditional sign probabilities `1/4`, and a nonconstant coherent
  observable with integral five; it is not an exterior-DLR or full-plane theorem;
- an all-count physical Hermitian bridge with arbitrary axes, zero conditional
  mean of the signed current correction and the completed/holding residual
  retained; it is not a common predictable version or a normalized bracket;
- strong-measurable bounded-Lipschitz/J1 corrector removal without global second
  countability; corrected-path measurability and the actual vanishing spatial
  correction are still explicit premises;
- local `celmass2` potential/gradient/primal/residual-current statistics derived
  from `celiso`, including a nonzero finite-orbit client; the nonlocal `hU4`,
  `hN4`, `hN2` estimates and `celiso` for changing fields remain open.

The `smwy59aqs` run has ended with four bounded, independently replayed
acceptances. They supply a joint-natural residual-projection martingale and
conditional physical compensation/grid formulas; an absolute Hilbert-$L^2$
omitted-tail estimate; an ordered fixed-$L$ balanced convergence theorem from
raw convergence and explicit conditional slice floors; and strong measurability
of the actual normalized accelerated corrected path. The adaptation and
right-continuity premises, crossing-arm/radius interface, raw torus convergence
and geometric slice floors, and all bracket/tightness/corrector estimates remain
explicit. No square-diagonal balancedness estimate or QIP conclusion follows.
Their nine new source modules and 116 declarations have now passed the combined
1,225-module/812-audit gate. These verified integrations do not change the scope
above or prove QIP.


The subsequent `smwy7nze9` run is closed with four bounded, independently
replayed acceptances: a coherent full-plane marked-sign law on varying physical
partitions; absolute real-$L^4$ omitted-band tails and three-face amplitudes;
the native `celmass2N2xi` dictionary under three explicit path-gradient
identities; and literal mixed-occupation path regularity, strong predictability
from adaptation, and common-event local bounded variation. The coherent E3
flip input and raw torus/radius inputs are not discharged. The native budget
needed for `hN2`, the finite-range dictionary for changing cutoffs, `hU4/hN4`,
arbitrary off-diagonal adaptedness, normalized bracket convergence, tightness
and QIP remain open. These eight modules and 121 declarations passed the
1,233-module/816-audit gate with all 2,075 frozen inputs unchanged.


The next run `smwy8xib0` also closed with four bounded, independently replayed
acceptances: whole-environment bounded-flip invariance of selected geometry and
one-seed conditional symmetry; the exact complex-$L^4$ N4 bridge; an explicit
least-dyadic `hN2` budget; and an unphased finite dyadic field whose arbitrary
path differences equal the cumulative normalized path sum, plus a bounded
covariant N2 bridge. The intended full-plane flip law, joint coherent E3
boundary and changing-cutoff promotion are still open. In particular, the
unphased field only has even covariance; promotion requires a fully covariant
representative agreeing at all four requested faces. These eight modules and
125 declarations passed the 1,241-module/820-audit gate with all 2,087 frozen
inputs unchanged.

## The 1,258-module checkpoint and exact live boundaries

The completed `smwyaacag` run and follow-up `smwybbvkf` both ended with four
bounded acceptances. Exact source/audit lists, reproduction and scope evidence
are in [SMWYAACAG_INTEGRATION.md](SMWYAACAG_INTEGRATION.md) and
[SMWYBBVKF_INTEGRATION.md](SMWYBBVKF_INTEGRATION.md).

They add coherent E3 transport from the explicitly retained all-seed native
flip family on one measure; the scalar-promotion covariance obstruction and
full checkerboard-phase three-path dictionary; scalar geometric hN4 under
arm/radius/dictionary inputs; an unconditional square-cell hU4 with an
explicit nonnegative corrector-gradient constant; exact period-family flip
equimeasure together with a genuine failure of native-flip invariance on fixed
zero-winding lifts; the uniform-slice-floor versus accelerated-diagonal
distinction; native cell Young/celdual bounds, nonnegative defect and inverse
flux normalization conditional on orbit well-posedness and symmetries; and the
literal phase-augmented omitted-face N2 bridge with factor-two two-endpoint
transport and unit-datum constant `160*dyadicIncrementSecondFactor`.

The sbar/d diagonal normalization uses native reflection/transposition
scalarity, not a newly invented scalarity hypothesis. The empty band client is
just a normalization test. Mixed-block celiso, genuine nonempty changing-cell
integrability/symmetry, phase N4, intended-law per-seed flip invariance,
raw rectangular torus convergence and size-uniform slice floors remain open.
The fixed-torus negative flip result does not refute the intended limiting law;
it prohibits proving it by asserting invariance of each periodic lift.
These distinctions are essential when using the new sources downstream.

## Process, nested geometry and phase-L4 increments

The follow-up [SMWYCO4JC_PHASE_INTEGRATION.md](SMWYCO4JC_PHASE_INTEGRATION.md)
records the independently replayed 1,266-module/832-audit checkpoint. The
actual B_ij(t)=E[O_ij(t)|N_t] product compensator is now a joint-natural
martingale, with every normalized finite natural-time grid expressed through
conditional physical occupation. This removes literal mixed-occupation
adaptedness from the grid law but leaves common path-space predictability,
local BV, normalized convergence and qbrsum open.

Native flip transport passes to a restricted flat-family sector of a real
zero-winding weak cluster, using residue-unique windows rather than
invariance of fixed torus lifts. Positive normalized conditioning mass, full
arbitrary-component hflip and intended-law realization remain inputs.
NestedTent now has a nonempty source-simple, strictly nested pair of true
Jordan interiors with oriented potentials and the correct nonzero origin
gauge; general E4 remains open.

The phase-augmented L4 bridge has both phase anchors and an exact fair fourth-
moment average. Two translated native origin tails give its factor-two
geometric bound and all three literal phase omitted increments for β>18.
Weighted N4 and shared deterministic N4 budgets are the immediate analytic
follow-up, not a solved existing consequence. Full four-block celiso,
non-vacuous band mean-cell inputs and the physical response chain remain open.

## What not to repeat

- Do not weaken `qip`, substitute arbitrary stationary data, or prove a theorem
  whose fields already contain the missing bracket/response/tightness result.
- Do not mistake a custom finite height/sign ensemble for the intended Gibbs
  conditional law.
- Do not revive the unrestricted E3 physical coefficient quantifier. The
  actual finite counterexample is real, while its positivity at an intended
  balanced limit is unknown.
- Do not revive strong all-environment `ActualBandData`; genuine unbounded
  components make that carrier uninhabitable. Use the native AE interface.
- Do not confuse the DKKLM ordered balanced limit with its arbitrary raw
  rectangular limit or infer square-diagonal balancedness from Lemma 18.7's
  displayed conditioning bound.
- Do not use Gaussian/Wick/free-fermion closures for square-ice signs, infer
  spatial independence from finite conditioned paths, or conflate related
  Manhattan/GFF models with square ice.
- Avoid the rejected summable-Wiener closure and sharp-cutoff Cauchy routes;
  the repository retains exact counterexamples rather than a reason to conceal
  them.
- Distinguish finite-grid/one-window identities from joint-natural continuous
  brackets and global tightness. Check actual terminal UI rather than raw-count
  upper bounds at the physical scale.

## Integration and retention policy

Preserve all native proof sources, papers, manuals, proof reports, full-@
declarations, axiom reports, provenance and transcripts. Current verification
uses Lean 4.33.1 and pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Expected foundational axioms are
`propext`, `Classical.choice`, `Quot.sound` only. The full registry is an
incremental dependency-aware check, not a from-empty rebuild or a formal proof
of every cited theorem named in a hypothesis.

Obsolete information is old superseded *claims*, not the original evidence for
them. `QIP_CONDITIONAL_TARGET.md` and `QIP_EXTERNAL_REMAINING.md` are retained
as the history of the scoped conditional programme; this file states the full
endpoint and is the current work order. Old historical records must not be
silently rewritten to claim current results.

The separate user-requested cleanup concerns identified rebuildable files.
`scripts/cleanup_obsolete_caches.py` defaults to dry-run and has an explicit
`--apply` switch. Its scope is inactive member/review build caches and the old
release-check build, excluding active-swarm/current-gate/review paths. Only
`.olean`, `.olean.private`, `.olean.server` and `.ilean` files are candidates.
No source, report, audit text, Git repository, root build or live workspace is
removed. The dry run audited 292,003 such files, nominal 31.4 GiB; whether the
space was reclaimed must be measured separately since hard links are common.
The detailed dry-run/apply records live at `.scratch/cache-cleanup/`; the
project-root `.lake` build is outside the cleanup.
