# Wave 45: full-field jumps, cell statistics, real-time occupation and finite probabilistic mechanisms

This wave integrates all eight accepted components of `smwskc0ci`. Nine new
Lean source files were added (one submission has two modules) and eight new
root audit files were registered. The completed aggregate
[BUILD_513.log](BUILD_513.log) reports:

```text
Built 513 local SquareIce/Carleson/JordanPick modules (using the verified local cache where eligible).
```

The complete corresponding
[run-513.log](verification/run-513.log) finished with exit status zero and
reports:

```text
Verified 311 audits and scanned 513 local Lean source files.
Only propext, Classical.choice and Quot.sound occur in audited declarations.
```

Thus the verified checkpoint is **513 local modules and 311 passing audits**.
These are bounded/formal components. Neither `thm:main` nor `qip` is proved.

## Adaptive geometry and cell convexity

* `SquareIce/TorusLimit/WiredAdaptivePivotalBudget.lean` changes the iteration
  origin rather than asserting the impossible strict full-cover interface. It
  proves `p_{m+1} <= p_m/2 + u_m`, the exact weighted expansion, and the
  contraction bound under a separately assumed relative-uncovered ratio. It
  retains nonempty-analysis and uncaught mass explicitly. The flat odd profile
  gives a positive K>=1 estimate with counter one, not an arm exponent. The
  relative uncovered ratio and nontrivial scaled cover remain unconstructed.
* `SquareIce/CellMoserConvex.lean` proves `qconv_even` for every real test pair
  and every even exponent, including mixed signs, using the recurrence and a
  Bregman factorization. It also proves exact finite weighted-generator
  invariance and a half-power generator inequality, with nonnegative
  off-diagonal rates invoked only after diagonal cancellation. The explicit
  symmetric two-vertex audit is nontrivial and uses k=4. This is not the actual
  joined cell graph, `qjoin`, Sobolev/Moser absorption, repeated-exponent
  moment control or global `qmax`.

## Original torus local limits and repeated finite geometry

* `SquareIce/TorusLimit/ZeroWindingExteriorLocalLimits.lean` transports the
  actual original normalized exterior-height conditional law through the
  original `periodicLift`. It converts fixed finite-arrow-cylinder convergence
  to convergence of all bounded-continuous expectations. At D=univ the fibre
  law is exactly the original torus law; reversal gives normalized
  height-difference mean zero and a genuine common F=0 representative. This
  does not construct a general frozen-domain limiting representative, or prove
  thermodynamic DLR/uniqueness.
* `SquareIce/Probability/RaySpinkaRepeatedOuterLoss.lean` proves genuine
  complete-circuit separation and eligible-cardinality forcing: the radius-ten
  cone trace has domains 8,6,4,2, heights 2,4,6,8 and four consecutive losses
  0,1,0,1. `RaySpinkaRepeatedOuterLossFiber.lean` supplies a saturated,
  positive, non-singleton diamond-12 proper-colouring event with an actual
  third-colour alternative, exact conditional stopped resampling and each
  sample's own global height. The successful conditional fibre has loss pair
  (1,1) with probability one and total loss two. This is a fixed finite event,
  not a scale-uniform probability, independent stages or an arm-tail theorem.

## Cell moments, covariance and time occupation

* `SquareIce/Probability/TiledCorrectorFullFieldQjump.lean` identifies the
  literal corrected skeleton increment with
  `Delta_x + u(translate Delta_x omega) - u omega`. Its four-choice stationary
  `fullFieldFourthMoment` gives skeleton energy <= N*M4(F), and the existing
  independent rate-two Poisson clock/Fubini gives <= 2*timeCut(t)*M4(F). The
  a_T=sqrt(T*s) normalization and dyadic scale reduction are exact, with sharp
  M4 and scale comparison/series explicit premises. This process full-field
  moment is not `environmentFourthMoment` nor the joint-offset
  `Rect.fourthEnergy`; their missing transfer and the sharp r^2*sbar^8 bound
  remain open.
* `SquareIce/Probability/TiledCorrectorQmomCovariance.lean` proves real L2
  covariance Cauch--Schwarz and specializes it to the literal glued residual
  `tiledResidualZValue`. Under the explicitly displayed `hceliso` evaluation at
  a unit p it proves cov(Z0,Z1)^2 <= ((s*d/2)/nu)^2 and the absolute bound,
  without zero-mean/isotropy assumptions. `hceliso` itself, global qmom and
  qmax remain unproved.
* `SquareIce/Probability/TiledCorrectorTimeBracket.lean` constructs the
  environment/offset state at the actual outgoing skeleton positions, adapts
  it to the natural lattice-position filtration, and subordinates by the
  existing independent rate-two clock. It proves bounded-observable annealed
  stationarity and the real interval occupation identity, hence
  `Occ_ann[q_r^p](T)=T*(E||localResidual||^2 + 2*E cellBracketError)` with the
  literal full field and backward bonds. This is an annealed fixed-time
  expectation integrated in time, not an all-times cadlag trajectory,
  pathwise predictable bracket, continuous-time martingale/FCLT or qbrsum.
* `SquareIce/Components/OriginalCellProjectedResponse.lean` retains the actual
  sixteen-sample law and gives the exact non-isotropic pp/qq matrices, sharp
  Rayleigh constants (83/62,1519/992 and 115/124,1), positive-definiteness and
  an algebraic quarter-turn projection under symmetry. Its projectedS/D are
  explicitly not the paper's global bar-s/d; no environment averaging or
  source-level celiso is inferred.

## Review and reproduction

The five latter reports (full-field, covariance, time bracket, repeated loss,
projected response) were fully read and their reproduction scripts rerun.
All five returned exit status zero. The time-bracket script was run from its
member directory as documented; an attempted invocation from the project root
was an invalid coordinator command and was not a Lean proof error. The three
early staged accepted modules and all new root copies were also built from the
integrated source graph, with their source-derived audits imported
separately. All 9 root sources match their original accepted member files
byte-for-byte. Member sources and worktrees were preserved; only root
integration/canonical audit imports and the registration lists were changed.

The main root commands are:

```bash
TMPDIR="$PWD/.scratch/tmp" python3 scripts/build_square_ice.py --incremental
python3 scripts/verify_square_ice_additions.py
```

Individual member reproduction commands are in the original
`.ultramath/smwskc0ci/m{1..8}` directories. `BACKGROUND.md` documents each
substantive public-source inspection with immutable GitHub commits, source
paths, proof mechanisms, licenses and toolchains. No external dependency or
other toolchain was installed. Fresh module builds, separate signature/axiom
checks, forbidden-construct scans and aggregate imports were used rather than
accepting report names or summaries. The individual principal declarations use
only `propext`, `Classical.choice` and `Quot.sound`.

Provenance:
[wave45-sources-and-audits.sha256](verification/wave45-sources-and-audits.sha256).

The follow-up campaign `smwsl8sjb` targets the sharp process full-field
moment, actual joined cell/Moser input, genuine physical spectral window,
continuous-time martingale data, general thermodynamic representative,
scale-indexed repeated-loss probability, bracket-scale error and a
response/transfer obstruction. Closing this wave does not close those inputs.
