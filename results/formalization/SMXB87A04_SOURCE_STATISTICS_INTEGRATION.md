# Bounded source/statistics integration — smxb87a04

## Status

Base: `3a2adb6652fae627da0399dfc4670fe1ee4f0b94`. This integration has
2,495 local modules and 1,500 registered audits. Its complete registry passed
with only `propext`, `Classical.choice`, and `Quot.sound` in audited
declarations. It is not a proof of full `qheight`, O1, `qip`,
`MainMomentStatement`, or `thm:main`, and it does not construct an intended
full-plane DKKLM `SourceInput`.

## Nine production modules and their actual scope

- `Components/O1SpinFlipSourceInput` and `TorusLimit/O1TwoGaugeSpinFlipClient`:
  exact spin-reversal dictionary for ordered crossings and real-radius arms,
  exact measure equality under an involutive measure-preserving spin flip, and
  `SourceInput.ofSpinFlip`, which reduces both minus-orientation fields to
  supplied positive-orientation estimates. The finite client realizes the flip
  on the existing uniform two-gauge, both-zero-winding law, with arrow
  invariance. Literal `h∘f = h+2` is not incorrectly assumed for an involution.
  This is no full-plane source law, arrow marginal, AE height compatibility,
  full-plane flip, or positive rectangle/arm estimate.
- `Probability/SourceTerminalBridge`: `stoppedSourcePrime` from the actual
  source-stopped iterate, prefix survival/nesting, later-domain bridge on the
  coincident-current branch, and a zero-success continuation with the fresh
  interior-product law. The full strict asymmetric common-cap history is not
  realized. `newPrime`, bounded loss, `P`, `hgeom`, `hdom`, and scale inputs stay
  explicit; the coincident equality does not imply the physical process enters
  that branch.
- `Analysis/CumulativeSelectedCutoffPhaseTail`: an explicit horizontal carrier
  gives delay at most `Nat.log 2 |k|+7`, and at most eight after both phase
  anchors. Thus at `Nat.log 2 |k|`, a single constant controls
  `phaseTailEnergy` for all integer east endpoints with `|k|≥4` and every
  positive arm exponent. At the same cutoff it gives a nonperiodic spectral
  comparison with `2^level≤|k|`. This is not an all-level/all-endpoint estimate
  and not full real-radius qheight or its `qadd` step. Coherent E3 and legacy
  Parseval inputs remain separate premises. This does not construct
  `SourceInput` or the actual component-finiteness law.
- `Probability/RaySpinkaTentaclesConditionalDecay`: actual finite signed-planar
  law transport, literal padded height-two diagonal crossings and CBC
  comparison, plus `P(C_1∩…∩C_n) ≤ exp(-ε*n)` from conditional failure at each
  next scale. A supplied event `B` contained in those crossings inherits the
  bound. The uniform RSW/*-loop lower bound, even-domain dictionary,
  reflection/decoupling, actual close-pair inclusion, MN∞, and `N'=n` are not
  asserted.
- `Probability/RaySpinkaTailTriviality` and its client: the actual raw
  large-diamond limit has probability zero or one on every exactly
  exterior-measurable tail event, using local mixing, disagreement bounds,
  cylinder products and Dynkin extension. This is not identification with the
  balanced/maximal-entropy/native-arrow law, translation ergodicity,
  gradient-Gibbs/ DLR structure, Bernoullicity, or a full-plane SourceInput.
- `Probability/RaySpinkaProposition41SelectedRadii` and its client: existence
  of a nonnegative east-axis circuit vertex from an actual essential loop,
  canonical finite-maximum selection, specification/uniqueness, anti-monotonicity
  and exact positive-depth/complete-trace radii. Terminal radius zero is not
  called positive. These are geometric constructions, not close-pair/tentacles
  probabilities, `N'=n`, or Proposition 4.1.

## Scoped elaboration optimization

`Components/FourTorusEnumeration.lean` removes the production-time
`#eval allData.length` and cleans historical lint diagnostics without
suppression. Public theorem statements, all `decide +kernel` certificates,
heartbeat/recursion options and allowed axioms stay unchanged. One generated
private simp artifact is explicitly accounted for by its five-occurrence rename.

The coordinator independently completed the entire reproducer. Median warm
private same-target elaboration was 50.74s with the evaluation and 12.75s
without it (74.9% reduction); the control trace spent 48.752s of self time in
`Lean.Parser.Command.eval`. This is not claimed as a full-root speedup. The
seven-root fresh build, complete 283-entry audit (199 signatures, 84 actual
metadata-empty recursive results, 11 private) and both replay modes passed.

The edit invalidates a larger downstream source-hash closure. A first attempt
committed 806 of 814 required modules before one direct failure. Exception
reporting was restored without changing proof options, and unknown-cost jobs
are now serialized under the whole build-memory budget. The remaining eight
modules then built successfully, including the large certificates. No OOM
root cause is claimed without a diagnostic record. No native decision, custom
axiom, warning suppression or heartbeat increase was introduced.

## Full verification

The complete registry checked all 1,500 audits and all 2,495 local Lean sources.
It used 1,029 safe audits in 33 bundles and 471 independent audits, with zero
bundle replays and no reference replay. The 504 audit invocations exclude two
separately logged fresh test-client builds and one separate legacy-development
build. Elapsed time: 40:42.56; maximum recorded RSS: 8,241,572 KiB.

All 28 accepted source/tool hashes and all 1,533 manifest entries passed,
including the modified builder, umbrella, registry and scoped four-torus source.
The new `SourceTerminalBridge` dynamic audit has 28 entries (6 private, 3
metadata-only); the selected-cutoff audit has 99 entries (97 signatures, 85
private, two actual-empty-boxed-metadata results); tentacles has 23 (19 public,
4 private); the selected-radii pair has 29 and 5 declarations; spin flip has 23
and 10 declarations; tail triviality has 13 and 1 declarations. Recursive
axiom checks in these audits are also within the three standard axioms. The
existing protected-finite-power audit correctly extends to 516 declarations
by including the terminal-bridge results.

Raw transcript SHA-256:
`e65109344556ad70713ae0b4471aa78ae97bc4d060bf01be3ebfa2e1c3679de9`.
XZ SHA-256:
`92f7e24356eb837fcc2ba7ed69d6e7b3a8123bf0288e7ad314073c2fdd4be337`.
XZ integrity, exact decompression, and both canonical before/after checks
passed before publication.
