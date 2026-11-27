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

The existing `E1BothWindingHeightVariance` bridge is conditional: it needs
`H`, both winding limits and `PositiveLogTorusDCHLRRInput`. It is not Gate 1.
The `BalancedPlaneLimit` record does not construct its own premises either.

### Existing useful pieces

Raw torus convergence, balanced and zero-winding transport, reversal and
centred-height dictionaries, and the current same-law logarithmic-height bound
under the named inputs are available. Closed-form normalized band data and
local nonzero examples are useful tests, but do not supply a full-plane law.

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

The source must not be weakened to fixed cells, unit rate, finite finite-orbit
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

### Remaining gap

These are single-period/finite-dimensional results, not a common multi-arrival
martingale, mesh-limit, normalized bracket or Whitt application. Spatial choices
are history dependent, so independent Exp(2) clock increments must not be
promoted to spatial independence or optional stopping.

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

## Next four owned directions

1. **Physical realization and field transport:** Gate 1, a shared coherent
   carrier and one genuinely instantiated conditional finite-component/sign
   dictionary.
2. **Changing-cell error statistics:** Gate 2, a real mixed-scale error bound or
   a fully specified physical counterexample that identifies what must be added,
   rather than another normalized-restating identity.
3. **Current/band/spectral response:** continue the complete B/B_F and
   omitted-tail/spectral work to the small-mass log response, keeping signs and
   normalization. Positivity alone does not finish this direction.
4. **Continuous compensated process:** extend one-period innovations to the
   actual natural-time normalized bracket, unfinished-lag control and
   Whitt/FCLT obligations, rather than stopping at another capped arithmetic
   evaluation.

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
