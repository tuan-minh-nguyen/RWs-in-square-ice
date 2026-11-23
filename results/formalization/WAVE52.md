# Wave 52: actual residual clock law, finite-cylinder composition and completed-jump martingale

The final integrated state of `smwsvnqtd` is verified at **568 local modules /
366 audits**. The first seven increment/clock modules were integrated before
the 564-module build; the four pending accepted contributions are now added
and freshly checked with the complete root verifier. This is not a proof of
`thm:main`, `qip`, the Poisson point process, or canonical
`HasIndepIncrements`.

## New mathematical content

* `Probability/PostStraddleCount.lean`, `ResidualFuture.lean`,
  `IncrementDeconditioning.lean`, `ConditionalResidualIncrement.lean` and the
  coordinator `CanonicalIndependentIncrement.lean` give the exact
  post-straddle residual dictionary, its untruncated iid exponential product
  law, and countable conditional deconditioning.
  `hasLaw_canonical_count_sub_of_actual_residual_law` proves the literal
  stationary rate-two increment law for `0 < s ≤ t`. The already-integrated
  zero/equal-endpoint results remain separate; the subsequent interval module
  is deliberately not part of this checkpoint.
* `Probability/CanonicalArrivalPointMeasure.lean` defines the actual canonical
  Dirac point measure, with Giry measurability, exact `[0,t]`/`(s,t]` count
  formulas on the good fibre, no double points and local finiteness. It does
  not derive the finite disjoint-set PPP law. `AEIncrementClockBridge.lean`
  transports AE equalities, independence and counts while preserving the
  quenched/annealed tensor order and any explicit canonical-renewal premise.
* `Probability/PartitionIndependence.lean` proves common-law and
  independence deconditioning over a countable AE measurable partition, with
  nullable strata handled. `FiniteIncrementComposition.lean` upgrades
  next-increment independence from the complete earlier-increment vector to
  mutual finite-cylinder independence and then `HasIndepIncrements`, using the
  measurable last-coordinate product equivalence. Its canonical theorem still
  has the explicit `hseq` hypothesis; that renewal input is **not proved**.
* `SixVertexBridge.lean` independently establishes the positive-square-torus
  `Configuration ≃ ArrowConfig` dictionary, exact local/global ice rules,
  reciprocal-uniform-mass transport, size-one loop handling and the genuine
  size-zero obstruction. It supplies no transfer-matrix trace theorem, Bethe
  argument, external DKKLM/DCHLRR input or asymptotic square-ice result.
* `Probability/CompletedJumpProductMartingale.lean` proves the genuine
  quenched `MeasureTheory.Martingale` for the raw completed-jump Dynkin
  innovations. The filtration records exactly the clock and outgoing-choice
  prefixes. The next independent exponential gap and original
  history-dependent next-choice kernel give the conditional joint law, with
  holding/choice cancellation and integrability checked separately. This is
  arrival-index compensation, not deterministic-time optional sampling or an
  FCLT.

## Verified boundary

The main missing renewal input is still independence of the next canonical
increment from the full earlier-increment vector. Neither the scalar stationary
law nor the actual arrival point measure supplies it by definition. Also open
are deterministic-real-time holding correction, the full corrected-process
martingale/FCLT, model-level normalized bracket/corrector errors, the external
DKKLM/DCHLRR inputs, and the actual small-mass cell/spectral response estimates
needed by `thm:main`/`qip`.

The older dependency prose predates `StreamGradientEqMul1MassUniform.lean`:
the mass-uniform finite-`p` gradient-vector `eq:mul1` estimates are present;
`StreamGradientEqMul3.lean` proves the corresponding literal result at `L²`.
Neither line is targeted as newly open helper work.

## Verification and provenance

* [BUILD_568.log](BUILD_568.log): `Built 568 local
  SquareIce/Carleson/JordanPick modules`.
* [verification/run-568.log](verification/run-568.log): `Verified 366 audits
  and scanned 568 local Lean source files`; the final marker allows only
  `propext`, `Classical.choice` and `Quot.sound`.
* [verification/wave52-sources-and-audits.sha256](verification/wave52-sources-and-audits.sha256)
  and [verification/run-568-checkpoint.sha256](verification/run-568-checkpoint.sha256)
  pin this state.

The four newly integrated module sources were compared byte-for-byte with
their accepted exports under `.ultramath/smwsvnqtd/m1/`, `m3/` and `m6/`.
That swarm was already closed with eight bounded acceptances; delayed
notification replays were not judged again. Public auxiliary mechanisms were
independently re-elaborated under the pinned Lean 4.33.1, rather than imported
from a later-toolchain package. Source proof status and source fidelity are
not confused: no accepted conditional lemma is promoted into its missing
probabilistic or probabilistic-to-analytic input.
