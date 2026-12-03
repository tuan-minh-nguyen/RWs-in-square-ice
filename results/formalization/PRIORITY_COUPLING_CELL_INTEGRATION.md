# Priority coupling/cell integration — four bounded packages

Parent mathematical source: `0ebc5bf352c735484a3a68de929ae41283f2e7d0`
(local targeted checkpoint; public `main` remains
`44bbba44ec6f4fd20ae01342ac19e4529dedb155`). The evidence note, manifest and
wide-insertion audit log were first committed in evidence-only commit
`a5753b848cda79fe1e98b97ef50dc2c8dd494dfc`, immediately before the
source-and-registry integration commit described below.

This integrates the coordinator-reviewed `smx6sseom/m6`, `smx6us5dx/m2`,
`smx6us5dx/m5`, and `smx6us5dx/m8` packages byte-identically from their
source-read and independently reproduced submissions. The integrated copy
has no O4 changes and no manuscript, dependency or toolchain edits.

## Exact bounded mathematics

* `Probability/RaySpinkaProperLimitIdentification` proves the full proper
  subtype limit and exact raw marginal from weak limits of exact proper
  pushforwards, including the varying-domain/full-extension version. Under
  the same Ray–Spinka limiting law's sourced maximal-entropy property `hmax`,
  and the existing `H : RectangularTorusLimitInput` and
  `U : MaxEntropyColoringUniquenessInput boxTopologicalEntropy`, it identifies
  the maximal-entropy law with `shiftedColoringLaw E.law`, gives the exact
  joint arrow/uniform-origin colour law and `map environmentOfColoring μ =
  E.model.π`. Arbitrary three-colour permutations preserve finite-box entropy
  and stationarity, so uniqueness gives their invariance. `hmax`, `H` and `U`
  remain explicit externally sourced inputs, not invented covariance or
  contraction hypotheses. The Ray–Spinka primary source at arXiv:2004.00028v1,
  introduction, does state maximal entropy of its limiting measure and
  uniqueness (via cited results). This package does **not** construct the
  quantitative exterior coupling or prove ergodicity.
* `Probability/RaySpinkaBalancedColoringExteriorFloor` gives the canonical
  native marginal of the shifted balanced-colouring law and exact product
  baselines. Every coupling satisfying the old exterior-independence interface
  has disagreement `2/3` at a retained colour and `1/2` at a retained arrow,
  with corresponding constant product couplings. This is a sharp interface
  property, not a positive-power local-mixing argument. It does not preclude
  the required exterior construction whose disagreement rate depends on
  position. All balanced/coherent-plane inputs remain explicit.
* `Components/CumulativeChangingCellFairInitialEnergy` proves the uniform
  phase/offset strict-circuit rough complement and the fair new-minus-old
  response. A common corrected-coherent fourth-moment constant controls all
  sections; it does not sum independently selected constants over phase or
  offset. At the old fair normalisation, the old dual energy is literally the
  old mean defect divided by two. The pure-flux `bandJ` term and the rough
  `(r/R)^(β/2)` term retain their native constants. Radius/same-scale
  interfaces, strict-circuit identification `hK`, corrected coherent signs,
  reflection/transposition/reversal, physical source bounds and geometry
  remain explicit. This is the initial `celstart` comparison, not `celnewl2`,
  `celnewgd`, the defect identity, or full `celshort`.
* `NativeWideCorrectorInsertion` proves the microscopic `F~=F+∇u_Q` and
  `J~=J+j_Q+(I-Π_Q)K_ψ,Q∇u_Q` insertion, both admissibility properties, the
  exact old-residual plus macro defect minus projected-corrector-defect
  identity, the one-cell variational bound and full signed energy expansion.
  It also proves exact nonconstant cumulative cutoff subtraction and applies
  the bound to the literal new-cutoff observable. This is Step 3's local
  construction in `lem:celwide.correctors`; global weighted gluing, spectral
  and moment budgets and the final Step 4 comparison are not proved.

## Deliberately open

There is still no common-interior/exterior coupling with a quantitative power,
no exact full-plane cell covariance/canonical mean-defect completion, no
complete `celdec`, `celshort`, `celwide`, `celall` or `qrate`, and no
small-mass response, `qip`, `MainMomentStatement` or `thm:main`. None of
these packages is counted as closing either principal committee objective.

## Native verification

Each member's own `reproduce.sh` was independently rerun by the coordinator;
the preserved logs are
`SMX6SSEOM_M6_COORDINATOR_REPLAY.log`,
`SMX6US5DX_M2_M8_COORDINATOR_REPLAY.log`, and
`SMX6US5DX_M5_COORDINATOR_REPLAY.log`. They passed exact BASE/pins,
warning-fatal fresh source/client/audit/aggregate elaboration, absolute-source
overlays with real copied state, negative oracles, integrity checks, and
individual signatures/axiom reports.

The integrated `BUILD_PRIORITY_COUPLING_CELL_TARGETED.log` exits 0 after
1:53.16 and builds **2,177 modules**, with a 7.22 GiB reported peak RSS
(7,565,792 KiB), using dependency-aware cached artifacts. The independent
selected-audit helper preserves the registry but prepends the local build
library to `LEAN_PATH`. `verification/run-priority-coupling-cell-targeted.log`
exits 0 and checks **4 of 1,351 registered audits** while scanning all 2,177
source files. It covers 140 compiler-attributed axiom entries, including four
private exterior-floor helpers, five private fair-energy helpers, and seven
retained metadata artifacts; only `propext`, `Classical.choice` and
`Quot.sound` occur. Candidate sources were additionally checked for the
campaign's other prohibited mechanisms.

The first invocation of the selection helper omitted `LEAN_PATH`; its
`unknown module prefix` failure is retained at
`verification/RaySpinkaBalancedColoringExteriorFloorAudit.initial-path-error.log`.
It was repaired before the successful replay and is not counted as evidence.

This is an exact **targeted cache-assisted** checkpoint, not a cold build, a
new full 2,177-module/1,351-audit gate, or publication. The build-state hash
is recorded in `PRIORITY_COUPLING_CELL_INTEGRATION.sha256`, along with the
integrated sources, umbrella, audit registry, logs and this note.
