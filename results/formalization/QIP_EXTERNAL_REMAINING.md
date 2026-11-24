# Remaining external QIP inputs and their proof status

This list covers external mathematical results actually invoked in the square
ice argument, not bibliographic citations used only for background. The
status refers to **the cited result or the needed substantial fragment**, not
to whether vaguely related notation exists elsewhere in the project.

**Partial proved** means that some checked useful specialization, reduction or
actual-model fragment exists. It does not license omission of the missing
clauses or the stronger external theorem. **Not yet proved anything** means
that no consequential portion of the cited result has been established locally;
surrounding APIs do not change that status.

**NguyenQ is explicitly not an external input to the conditional QIP.**
Its mechanisms relevant to this paper are internal adaptation obligations. The
supplied manuscript is used to check those arguments, not to assume conclusions
or applicable intermediate propositions rather than prove them. Its unfinished
native adaptation steps therefore remain work, but are excluded from this table
of dependencies available as external hypotheses.

The current Wave 66 scope has 666 modules and 463 registered audits. Status
below still refers to the exact external clause and its intended application,
not to whether a useful bounded fragment has been integrated.

## DKKLM — full-plane law, geometry, signs and arms

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Theorem 2.2 and discussion after (6): full-plane square-ice Gibbs law, including symmetries | **Partial proved** | `exists_balanced_cluster`/`exists_torus_cluster` give actual finite-torus weak-cluster measures; translation and reversal pass to them. Complete one-/two-arrow test laws are also available. This does not identify the intended full-plane DKKLM Gibbs law or the entire balanced-torus convergence statement. |
| Definitions 14.4–14.5 and Theorem 17.1(i): bounded complementary components almost surely | **Partial proved** | Literal `FiniteComponentAt`, zero-on-infinite potentials, and the simultaneous marked countable intersection `AllFiniteAt` exist. There is a proved implication `radius-tail ⇒ a.e. finiteness` and moment gates from that tail. The actual component-finiteness/tail statement at the cited model is not discharged by these definitions and implications. |
| Theorem 17.1(ii), Lemma 14.7 and Lemma 18.7(iii): conditional independent symmetric signs and identification of the pinned arrow marginal | **Partial proved** | Exact real sign marginals and finite wired/profile fibres with free-component fair-sign calculations exist; there is also a generic projective fair-sign law. None is yet the actual full-plane DKKLM conditional sign law, including the pinning and selected-field conditioning. |
| Definition 20.1 and Lemma 20.4(iv): nested external boundaries and alternating selected signs | **Partial proved** | `NestedTent`/`CircuitGeometry` and finite component/reconstruction geometry are available. The required full-plane nesting/selected-sign alternation statement has not been proved. |
| Lemma 19.1 and Theorem 19.7: rectangle-crossing and quadratic alternating-arm tails, and the derived per-seed radius tail | **Partial proved** | Pivotal/wired-arm and radius/moment machinery and finite specializations exist, and `ActualCylinderRadiusMoments` proves consequences conditional on the tail. The actual uniform crossing/arm exponents or the literal per-seed DKKLM radius tail have not been proved. |
| Corollary 16.6 and Theorem 17.1(vi): selected-spin circuits with uniformly positive probability | **Partial proved** | Finite wired/rooted/circuit constructions and residual/arm estimates exist. The full selected-circuit positive-probability statement for the intended full-plane law is missing. |

No irrelevant global DKKLM GFF theorem outside the required square-ice
specialization is asserted as an extra external dependency.

## DCHLRR — logarithmic height variance

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Theorem 1.1: two-sided logarithmic variance bounds for the square-ice height function, transferred through the torus limit | **Partial proved** | `log_height_variance_of_cluster` / `log_height_variance_of_finiteArrowCylinder_tendsto` prove cluster-limit bounds conditional on the corresponding finite-volume uniform two-sided logarithmic estimates and cylinder convergence. The required torus-uniform DCHLRR bounds are not proved. |

## Ray–Spinka — proper-colouring law and separated-region mixing

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Section 3.1 / Proposition 2.2 / Theorem 3.1: identify the infinite-volume proper-3-colouring law | **Partial proved** | The project has fully proved the deterministic height/proper-3-colouring correspondence with uniqueness at fixed residue. That does not identify the relevant random full-plane colouring law as the Ray–Spinka measure; that identification is still missing. |
| Section 4.2, equations (4.7)–(4.8): separated-region coupling, with its enrichment/exploration argument | **Not yet proved anything** | The repository has exploratory/coloring histories, finite traces and geometric mechanisms, but not the cited exponential-region coupling or a complete two-region mixing estimate for the actual full-plane law. |

The deterministic lattice colouring dictionary is therefore **not** to be
retained as an external hypothesis; only the probabilistic law and mixing are
not yet discharged. `TorusLimit/FlatStarRemoteIndependence.lean` separately
proves exact sign/remote-height-cylinder factorization on its two-flat-star
sector. That is an expected-law local sector result, not the cited exploration
or separated-region coupling, and does not change the coupling status above.

## Other analytic inputs actually used in the square ice argument

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Amri–Kerfaf Theorem 2.8: discrete Mikhlin multiplier theorem | **Not yet proved anything** | The repository has square-ice-specific symbol/derivative and some exact multiplier estimates, but not the general discrete singular Mikhlin theorem in the correct generality. |
| Calderón–Coifman–Weiss transference, for the required augmented measure-preserving action | **Not yet proved anything** | Exact constant-one/unit or finite-support special cases and action-transfer mechanisms exist. They do not prove the needed general augmented-action transference theorem. |
| Moser iteration on the finite cell graph, together with both adjoint cell equations | **Partial proved** | Cell-minimizer adjoint/duality and source-absorption identities exist. The full local iteration and corresponding uniform cutoff estimate have not been proved. |
| Ransford two-constants estimate (log-subharmonic maximum principle on a disk/slit) | **Partial proved** | `Analysis/JoukowskiTwoConstants.lean` proves a vector-valued Hadamard--Joukowski estimate on an ellipse/focal slit, both real-target directions, a positive exponent and the vanishing-slit-error limit. The actual square-ice holomorphic continuation, compact outer bounds, real-slit errors and geometric containment still have to be supplied. This does not prove the general Ransford harmonic-measure theorem or the complete return to coefficient one. |
NguyenQ Sections 4.2, 4.4, 5.1 and 6.1 are deliberately absent from this
external table: despite their partial native progress, they are not to be
handled by bibliographic assumption. The required finite-cell, common-cutoff,
Moser, additive-functional and changing-corrector arguments are proving-ground
work inside this campaign. Notation borrowed from ABK Section 2 does not create
an extra missing theorem: the cell/gauge formulas actually cited are already
formulated and proved internally, while the remaining cell statistics are
paper-specific obligations rather than an external ABK theorem.

## Stationary/path/martingale results

| cited input | local status | what is actually established, and what is not |
|---|---|---|
| Wu: stationary forward/backward additive-functional decomposition, in the required jump-current form | **Partial proved** | There are genuine forward natural-filtration and stratified/current-occupation martingale statements. The full reversible forward/backward pair with two-time brackets and residual-current control is not yet proved. |
| Freedman: bounded-jump martingale tail inequality, with the truncation argument actually used | **Partial proved** | `Probability/BoundedFreedmanExponential.lean` proves the genuine discrete-time fixed-terminal, two-sided bounded-increment theorem with predictable bracket truncation and all 33 declarations audited. It still does not supply physical bounded jumps/brackets, a running-maximum or continuous-time version, or the paper's two-direction truncated-current estimate. |
| Whitt Theorem 2.1(ii): martingale functional central limit theorem | **Not yet proved anything** | Canonical continuous/J1 Brownian path laws, restrictions and Gaussian-cylinder/path identifications exist. They do not establish Whitt's FCLT theorem, its tightness under bracket hypotheses, or square-ice weak convergence from moment outputs alone. |

## Explicitly not left as an external hypothesis

* Conditional Khintchine on a finite independent fair-sign family: the exact
  even-moment finite-signed-band inequality is already proved in
  `Probability/Rademacher.lean` for every natural moment order. E3 is still
  needed to supply the literal square-ice conditional sign law, but Khintchine
  itself need not be repostulated.
* Deterministic height/proper-3-colouring correspondence: done, including
  existence/uniqueness at a fixed residue (`HeightColoring.lean`).
* Earlier cell/gauge/perturbation identities from ABK whose literal formulas
  are already proved in the cell modules. Missing cell statistics are not
  being hidden as an external result though.
* Tonelli, standard Jensen, weak Doob, resolvent contraction and ordinary
  measure-theoretic facts: either available in the pinned Lean libraries or
  already proved locally. They need not be assumed as new external results.
* `qip` itself, `MainMomentStatement`, scaled/unit physical response, normalized
  brackets, corrector removal and tightness. These are the principal targets or
  their paper-specific missing arguments, **not** external statements to
  import as assumptions just because a conditional reduction accepts them.

## Rule for the conditional target

The conditional campaign should assume only the sourced statements above while
they remain incomplete, recording every clause separately. Results already
proved natively must be used directly rather than repeated as premises. Each
new external declaration still needs its original source checked for exact
hypotheses, and `qip` itself must not be restated as one of them.

The accepted m7 four-torus nonempty-initial-boundary counterexample is not yet
integrated into this root; it narrows an internal insertion proof strategy and
does not add another external theorem to this list. Neither the conditional
assembly nor an unconditional principal QIP proof is currently claimed.
