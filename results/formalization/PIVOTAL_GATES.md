# Pivotal proof gates for square ice

## Purpose

This is a lightweight work order for the remaining formalization, not an
architectural rewrite or a claim that the listed interfaces are proved. The
pinned Lean 4.33.1 / Mathlib configuration and the existing umbrella aggregate
stay in place. Source declarations keep their exact carriers, quantifiers and
normalization. External cited results are usable only with their actual
hypotheses instantiated; a named input is not evidence that it has been
verified for the intended law.

The central point is that **several major downstream statements become much
smaller once four completion contracts are discharged.** The available
Tauberian, Whitt and covariance interfaces may then be applied instead of
re-proving another family of unrelated auxiliary estimates.

## Dependency direction

```text
coherent physical model
       ↓
changing-cell / singular / spectral estimates
       ↓
continuous-time compensated process and normalized bracket
       ↓
small-mass response → Green–Kubo → MainMomentStatement
       ↘                         ↗
normalized process → Whitt / J1 / quenched and annealed QIP / covariance
```

The first arrow is logical, not a license to invent a model: the same law must
supply finite components, phase/offset covariance, cell statistics and actual
clock/choice histories. Finite four-torus and constant-stream clients are
validation examples, not the intended plane model.

## Gate 1 — One coherent physical realization and field dictionary

### Required completion test

Construct the intended stationary law and simultaneously establish all inputs
used downstream on **that same law**:

- a raw rectangular/DKKLM-compatible limit and the prescribed balanced
  positive-even sequence, with both controller/winding limiting probabilities
  transported to the full zero-winding family;
- the existing reversal/translation/lattice isometry interfaces, not merely a
  new structure parameter with these properties demanded;
- all-odd-seed finite components, conditional sign/geometry law, parent and
  external circuits, radius/crossing-arm estimates, and changing-sector bounds;
- the actual normalized cumulative field, phase augmentation, offsets,
  cell conventions and one shared finiteness witness;
- a dictionary from these native objects to the genuinely current and residual
  observables used by the massive cell and process formulas.

The existing `E1BothWindingHeightVariance` bridge is conditional at its own
level. The newer entropy client supplies its two full tendencies but retains
`RectangularTorusLimitInput`, maximal-entropy uniqueness and
`PositiveLogTorusDCHLRRInput`; it does not supply the rest of Gate 1. A supplied
`BalancedPlaneLimit` record never constructs the whole coherent realization.

### Existing useful pieces

Raw torus convergence, balanced and zero-winding transport, reversal and
centred-height dictionaries are available. The bounded entropy scope below now
constructs their common law and per-axis reversible logarithmic bounds under
the named sourced inputs. Closed-form normalized band data and
local nonzero examples are useful tests, but do not supply a full-plane law.
`NativeBalancedWidthTwoCharge/Transfer/Obstruction` evaluates the marked
transfer matrix on width two at arbitrary positive transverse length and proves
balanced probability at most $1/2$ at every even size at least four. This is not
an all-rectangle or square-limit result; increasing length at fixed width two
cannot substitute for two-sided balanced-slice control.

### What remains hardest here

Conditional symmetric signs are not independent geometry. Square ice is off
the free-fermion slice, so Wick/Gaussian shortcuts are not available. Nor does
a restricted sector flip prove global conditional sign invariance. The honest
work is a joint realization and covariance package, not an `E1` structure with
the desired conclusions repeated as fields.

### Unlock

All following constants and cells can be attached to a single meaningful model
instead of separate test measures. This eliminates a major source of failed
transfers between raw, normalized and phase-augmented fields.

## Gate 2 — Changing-cell statistics to the small-mass response

### Required completion test

With Gate 1 fixed, prove the actual changing-scale estimates rather than only
their algebraic forms:

- the full mean-cell `celiso` family with its actual symmetry and four-block
  normalization, followed by `celshort`, `celwide`, `celall` and `celmass2`;
- changing-cell source/current statistics, including exact mixed scale terms,
  nonzero residual-current, seam and transverse components, and all hfinite,
  phase, offsets and boundary-half weights;
- the relevant spectral/nonperiodic and singular-augmented-action dictionary,
  preserving augmented versus ordinary convolution and `2λ`/mass scaling;
- a proof of `SmallMassMassiveResponseLogBounds D C lam0`, namely
  for sufficiently small positive `lambda`, two-sided bounds on
  `2 + Σ_i D.massiveResponse hlambda (D.phi i)` of the stated
  $C^{-1}\sqrt{\log(1/\lambda)}$ and $C\sqrt{\log(1/\lambda)}$ form.

`NativeAbsoluteBandKhintchineRate` now gives the quadratic cumulative fourth-
moment rate and, after the real old-minimizer conversion, a linear complete
absolute-band bound on the actual augmented/offset carrier. It retains every
E3/radius/crossing and integrability premise. This yields inverse-third-log
weighted sums rather than unweighted smallness. `ReversibleZeroModeWindow`
proves exact scalar zero-mode formulas, shows failure of the unprojected
derivative-window sufficient input, and retains the projected window and
operator premise on the actual current. The source must not be weakened to
symmetry or asserted `d≤1`. Raw saturated bands and normalized one-copy bands
must remain distinct when components have multiplicity.

### Existing useful pieces

Full vector weak-(1,1) and all eight augmented row estimates identify the
actual corrector reps with finite constants, not merely row aliases.
`NativeMassiveBandResponse` propagates the **complete** old-minimizer source
through massive corrector energy, residuals and signed polarization. The strict
four-torus response has a genuine numerical q₀ estimate and current mismatch.
`AESaturatedFairEnergyAssembly` preserves full polarization and doubled
current/seam/transverse decomposition. `BandForcingAbsoluteDatum` supplies the
absolute-datum estimate needed because increment-only budgets can vanish.
`NativeAbsoluteBandResponseRate` expands the old datum into every literal
normalized level/new pair and turns its quadratic mixed budget into weighted
complete-source, $B_F$, normalized-residual, local $F-R$ and massive-primal
summability. `NonperiodicGreenLowerWindow` adds a geometrical lower bound for
the diagonal heat/Green coefficient, but physical response estimates retain
nonnegative intended-source covariance, $a\ge1$, and the dual-skew control at
the reversible minimizer. No replacement of that open dual-skew estimate is
claimed. The nonperiodic Green/covariance identity and
`massiveWalkKernel_le_four_mul_log_window` moreover give explicit finite-range
upper response windows with the physical $2\lambda$ scaling. Neither replaces
the missing mixed-scale statistics, omitted tails, lower response or
reversible-minimizer dual-skew estimate.

These are useful contracting mechanisms, but not the missing statistics:
B/B_F, absolute-band data, omitted-tail budgets, N4/N2, changing-block errors,
and full glued current/seam/transverse estimates are still open.

### What not to miscount as closure

`d=2(ab-1)` does not prove `d→0`; positivity does not provide small defect.
Finite cell coercivity does not imply small absolute face data. Finite-pressure
bounds do not imply matrix contraction. No current-smallness or arbitrary
spectral invariance may be inserted to obtain these estimates.

### Unlock

The decisive main-moment reduction is already present:

```text
FullPlaneLaplaceGreenKuboIdentity
+ SmallMassMassiveResponseLogBounds
  → MainMomentStatement (fullPlaneAnnealedSecondMoment ...)
```

Also, normalized changing-cell data feed the true residual/current and the
physical scale used by the process proof. This is the main analytical keystone.

## Gate 3 — Actual compensated process and normalized bracket/FCLT

### Required completion test

Build one actual continuous-time compensated process on the proper clock/choice
filtration, then establish:

- the natural predictability/two-time tower and regularity of its compensated
  observations, with the actual spatial history—not only clock gaps;
- path-dependent bracket/compensator and normalized second-moment convergence
  on a common augmented carrier, including correlated-vs-fixed-time data and
  every unfinished lag/residual term;
- finite-dimensional Gaussian limits followed by Whitt-internal tightness,
  corrector/localization removal and true bounded-horizon J1 convergence;
- quenched almost-every arrow-environment J1 convergence, annealed J1
  convergence and `NormalizedIdentityCovariance`, with the same Brownian model.

The target remains the definition of `qip`: all three clauses are required.
Finite block independence and compensated-moment identities are useful input,
but do not establish a common predictive covariation or tightness.

### Existing useful pieces

`ObservedFiniteSegmentMoments` gives exact conditional zero mean and
`(1/4)*ΣF_i²` second moments while preserving arbitrary correlated spatial
laws. `ObservedFiniteSegmentCappedLag` proves the capped current-holding bracket,
its unfinished remainder and nonzero mixed term, with exact condExp and positive
normalized east-prefix brackets. These make the interpolation compensation
explicit instead of hiding it in a definition.

A restriction-stable genuine physical next-choice coefficient is now available.
`ObservedFiniteSegmentPredictableFinite` and `ObservedFiniteSegmentCoherence`
give arbitrary-finite compensated processes and exact marginals;
`ObservedPhysicalCadlag` instantiates that family, subordinates its joint
normalized profile to literal residual arrivals and proves an almost-everywhere
càdlàg representation, with its nonzero evaluated client. No unfinished
arrival is inserted and no spatial choice independence is assumed.

### Remaining gap

The new càdlàg candidate is not the complete corrected walk on its corrected
natural filtration. It supplies neither its compensated-product martingales,
predictable locally bounded-variation real covariation, deterministic
normalized-bracket/jump limits, nor bounded-horizon tightness or Whitt/FCLT.
Every current/holding/unfinished/mixed lag must still be controlled. Spatial
choices remain history dependent, so independent Exp(2) clocks must not be
promoted to spatial independence or optional stopping, and fixed-time
measurability/pathwise càdlàg does not give joint strong path measurability.

### Unlock

Supplying the actual normalized bracket and jump/localization obligations lets
us use the Whitt/J1 interfaces for the real process, rather than inventing a new
FCLT. Quenched/anne transport then reduces to faithful measure transfer and
control of phase/offset/localization errors.

## Gate 4 — Final physical-scale and moment assembly

### Required completion test

Do not repeat assembly definitions as if they were proof of their hypotheses.
Instantiate them on the realized process and prove the remaining physical-scale
identifications:

- the actual massive-response/Green–Kubo identity, including derivative and
  raw moment domination;
- the physical `sbar = V(h≤r)` normalization and its two-sided power-law/log
  comparison—not a surrogate time rescaling;
- time and Laplace integral estimates on the actual `N` function;
- only then `MainMomentStatement` and the main QIP/moment conclusion.

### Existing useful pieces

`mainMomentStatement_fullPlane_of_massiveResponse`,
`mainMomentStatement_fullPlane_of_laplaceLogBounds`,
`mainMomentStatement_fullPlane_of_timeLogBounds`, and the covariance-based
assembly make this last step substantially shorter once Gates 1–3 are closed.
There is already a separate link from QIP covariance plus the physical scale
comparison to `MainMomentStatement`; QIP alone must not be confused with
verification of all evidence for that comparison.

### Unlock

This is the intended main theorem and covariance conclusion, not just a
conditional Laplace-bound or an unproved `qip` predicate. All named external
statistical premises remaining after Gate 4 must be called out individually.

## Bounded entropy, common-limit and covariation scope

The accepted conditional entropy construction identifies raw, balanced and
both-zero-winding positive-even-square limits on one actual `Environment` law.
It uses fixed-colour fibre bounds for actual mapped uniform sources, corrected
sector entropy densities, maximal-colouring recovery and the supplied
stationary maximal-entropy uniqueness input. From `commonLimitCertificate H U`,
`balancedPlaneLimit` constructs an `E1.BalancedPlaneLimit` using the balanced tendency and
raw-torus transposition. The final application is integrated in the completed
1,550-source / 961-audit gate;
old rejected probability-one winding shortcuts and the
uncompiled singular `LocalFiber` helper are not part of it. Under
`PositiveLogTorusDCHLRRInput`, the same model has the per-axis reversible
`hMinusEnergy` logarithmic bounds with the original $K^{-1}$ lower and $2K$
upper slack. The three explicit sourced premises are
`RectangularTorusLimitInput`,
`MaxEntropyColoringUniquenessInput Entropy.boxTopologicalEntropy` and
`PositiveLogTorusDCHLRRInput`. This is neither physical `massiveResponse` nor
a coherent realization of every component, sign, circuit and cell statistic.

Raw pre-stopping mixed occupation now supplies a genuinely compensated
Hermitian product with continuity, adaptedness/predictability, fixed-time
integrability, AE local bounded variation and a martingale theorem. Its spatial
history remains arbitrary and correlated. It gives no corrected-natural
covariation, normalized-bracket limit, Whitt/FCLT step or QIP. Separately, the
compact-window theorem still assumes the actual pointwise bracket convergence,
zero initialization and monotonicity.

For the completed 1,550-source / 961-audit checkpoint, see
[SMX0EMYPP_INTEGRATION.md](SMX0EMYPP_INTEGRATION.md),
[HANDOFF_NEXT_PIVOTAL.md](HANDOFF_NEXT_PIVOTAL.md) and
`verification/final-1550-gate.json`. The remaining geometry, changing-cell,
physical-response and correct-process contracts below are still open.

## Further bounded mechanisms: `smx0g4zwa`

The completed 1,559-source / 969-audit registry adds exact but conditional
mechanisms rather than closure of these four gates:

- restricted `GoodSeeds` finite-word flips give corrected E3 and a marked-sign
  client on the common model, but restricted DLR, radius/crossing and
  parent/external geometry remain explicit inputs;
- fixed-cutoff N2/N4 tails at $\beta\ge26$ and cumulative fixed-phase mean-cell
  matrices give exact normalization on the actual augmented fields, with
  `hceliso`, changing-field statistics and small-defect estimates still open;
- for full/reversible minimizers $x,y$ and $d=x-y$, exact identities
  $s=g+t$ and $q=a-s+t$ are transported to the literal physical response at
  augmented mass $2\lambda$. They do not give $s\le C a^{3/2}$ or a small-mass
  asymptotic. An abstract dyadic spectral example independently shows why a
  reversible log window alone cannot imply that estimate; it is not a refutation
  of the intended square-ice statement;
- arbitrary bounded stopped increments have exact second-moment identities,
  including the complete projected residue together with right-version and
  occupation inputs. Symmetric real corrected-natural covariation, diagonal-sum
  compensation and polarization give `CorrectedBracketConvergence` from actual
  AE axis and $e_1+e_2$ limits, while prefix reconstruction, null visibility,
  pointwise reality and those limits remain unproved;
- finite-box entropy concavity and stationary-cylinder identification leave
  ergodic/Gibbs-maximality bridges unresolved, rather than proving external
  maximal-colouring uniqueness.

See [SMX0G4ZWA_INTEGRATION.md](SMX0G4ZWA_INTEGRATION.md) for exact exports,
retained premises and the measured 25,468 nonempty groups / 371 axiom-free
reports. In particular the combination of exact algebra, finite cutoff and
these interfaces does not invoke tightness, `qip` or `thm:main`.

## Verified symmetry record: `smx06or8n`

The 1,516-source / 949-audit registry includes exact square-axis and unitary
transport. For every supplied `BalancedPlaneLimit`, its existing transpose
invariance now gives unsigned raw-drift axis interchange, signed normalized-height
transport, an actual $L^2$ transpose unitary, reversible and separately full
nonreversible resolvent covariance, and equality of the two axis energies at
each positive mass. Generic results explicitly retain measure-preserving,
symmetric-part or full-generator intertwining and source-identification
assumptions as applicable.

No `BalancedPlaneLimit`, torus log-height statistic, DCHLRR input or small-mass
asymptotic is constructed here. Conditional component logarithmic corollaries
retain the two genuine height bounds and mass-window hypotheses. Full physical
response, changing-cell statistics, the intended common realization and the
process/QIP gates therefore remain open; see
[SMX06OR8N_INTEGRATION.md](SMX06OR8N_INTEGRATION.md).

## Conditional radius transfer and the winding gap

The completed 1,518-source / 950-audit registry adds the exact conversion of
the same-law lattice-Manhattan logarithmic height estimate to the stopped-walk
radius for supplied `E`, `hp`, and `PositiveLogTorusDCHLRRInput`. It feeds the
already established balanced axis transport to obtain conditional two-axis
reversible-energy windows, but it does not prove the physical response
hypothesis in `FullPlaneTauberianAssembly.lean`.

`smx0991zq` independently rules out extending the two-torus striped exhaustion
to any larger even torus: an actual balanced complementary configuration with
nonmaximal vertical winding exists at every such size. The probability/carrier
identities `j_k=q_k*p_k`, `q_k=B_k/A_k`, `j_k=J_k/A_k`, `p_k=J_k/B_k` show that
the existing inequalities alone do not close the high-probability gate. DKKLM's
local finite-edge/cylinder limits cannot be substituted for a uniform changing
noncontractible-winding ratio. The positive-density/mixing alternative remains
open too. Read [SMX0991ZQ_WINDING_AUDIT.md](SMX0991ZQ_WINDING_AUDIT.md) and do
not count a finite count trend or a scoped obstruction as an asymptotic proof.

## Compact bracket-window transport

`SMX0ARC3O_PHASE1_INTEGRATION.md` records the completed monotone diagonal
compact-window upgrade on the raw clock/choice space. Deterministic weak limits
become convergence in probability via closed-set Portmanteau, and grid errors
bound the whole window. The literal supremum formulation needs no attainment.
This still assumes actual pointwise bracket convergence, zero initialization
and monotonicity, and supplies no predictable bracket, off-diagonal coverage,
summable qbrsum rate, fourth-jump bound, tightness/FCLT or QIP.

## Next four owned directions

1. **Physical realization and field transport:** Gate 1, a shared coherent
   carrier and one genuinely instantiated conditional finite-component/sign
   dictionary. The exact arbitrary-length width-two enumeration shows that
   transverse growth alone is not a substitute for balanced limiting statistics.
2. **Changing-cell error statistics:** Gate 2, use the literal mixed-level
   budgets to bound actual scale error and every physical residual channel,
   including glued current/seams and omitted tails. Quadratic weighted
   summability is not contraction, and the aligned mixed-face budget saturates.
3. **Current/band/spectral response:** use the exact component/grouped
   Khintchine rate and the reversible projection layer to attack the actual
   centered current's projected window, not just constant-kernel computations.
   Keep nonnegative source covariance, dual-skew and lower response separate.
   A finite left-mass increment may replace an unproved differentiable full
   spectral measure. Continue the physical $2\lambda$ normalization and
   even-lift normalization toward the intended source window, explicitly
   separating the needed reversible-minimizer dual-skew estimate and the lower
   response from the already-proved finite-range upper window.
4. **Continuous compensated process:** instantiate the actual corrected walk
   and its natural filtration, not merely the observed next-choice subordinator.
   Prove regular covariation, all unfinished-lag controls and deterministic
   bracket/jump limits before invoking Whitt, tightness and the J1 transport.

Cross-direction API choices remain here: use the **same** carrier, field tower,
law and parameter conventions throughout. No member may create its own Gibbs
substitute or put the final desired estimate back into a new proof structure.

## Integration and acceptance rules

- Every direction must provide real nonzero data or a precise computed
  obstruction and separate proof status from assumption status.
- Existing external cited conclusions are external inputs, not new Lean proofs.
  Any additional hfinite, E3, source-integrability, hG, B/B_F or symmetry
  assumption stays explicit until actually discharged.
- Full registry acceptance uses only `propext`, `Classical.choice` and
  `Quot.sound`; no `sorry`, `admit`, custom axiom, `native_decide`, `unsafe`,
  `opaque` or hidden main-goal premise is accepted.
- A bounded counterexample may reject a proposed shortcut, but it is not proof
  of the main theorem. A completed conditional reduction has value only with
  its scope and open inputs stated separately.
- The next review should start at Gates 1–3, not from how many aliases/modules
  have been added. Acceptance is not based on module count, board completion,
  source-line count or merely successful elaboration of a weakened statement.
