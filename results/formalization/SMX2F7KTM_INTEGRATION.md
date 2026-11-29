# Nondegenerate circuit geometry and exposed-start integration

## Final verification

The accepted m1/d4 and m4/d2 packages from `smx2f7ktm` are integrated as two
source modules and three audit files. `build_square_ice_parallel.py` built the
complete dependency set: **1,702 local modules**, with three fresh elaborations
(the two new modules and the umbrella). The guarded batched registry passed
**1,081 audits** and scanned all 1,702 local sources. Only `propext`,
`Classical.choice`, and `Quot.sound` occur in audited declarations.

The 3:06.96 registry used 109 Lean invocations, including five reference
replays, and had no bundle replays. All 1,078 pre-existing reference-covered
logs matched independently after the run. The three new audits were also fully
elaborated and axiom-checked; absence of an older reference is not a missing
proof check. Initially the wrapper incorrectly demanded reference logs for new
entries and then over-enthusiastically claimed every log had a reference. It
was repaired to compare exactly the reference-covered set and report new
entries separately; this was a harness bookkeeping fix, not a Lean failure.

Evidence:

- `results/formalization/BUILD_SMX2F7KTM_INTEGRATION.log`
- `results/formalization/verification/run-SMX2F7KTM-batched-summary.log`
- the three `*Audit.log`/`AxiomScan.log` files beside it
- `results/formalization/SMX2F7KTM_INTEGRATION.sha256`

## Accepted results and exact boundaries

### Nondegenerate centre-surrounding circuit bridge

`NondegenerateSurroundingCircuitBridge.lean` adds DKKLM Definition 16.1(284)'s
noncontractibility condition to the former support-only annulus predicate. It
proves inclusion, polar-interior measurability and graph separation. A valid
nonempty period-32 polar domain at square ice has positive homogeneous-boundary
mass and positive old-event mass. A supported negative state lies in the old
event but has no centre-surrounding witness, proving that the predicates differ
on actual nondegenerate geometry. All 38 declarations passed reproduction.

This is not a quantitative circuit estimate. It proves no refined-event mass,
conditional ratio, uniform positive constant, RSW, Lemma 18.6, (330), (331),
decrement, `qip`, or `thm:main`.

### Exposed-start fibre obstruction

`ExposedStartFibreObstruction.lean` constructs an actual normalized both-zero
period-64 height with a frozen negative start below a revealed positive path.
The nonempty resampling rectangle excludes only those geometric inputs. Every
related state misses the canonical all-positive-start blocker, but the centre
is residual odd-minus-next. The fixed-fibre inequality therefore forces
`δ ≤ 0`. The adaptive theorem explicitly requires
`domain (summary exposedState) ⊆ exposedDomain`. All 38 authored declarations
and 65 constants passed their audits.

This identifies a required condition on candidate explored domains, not a
counterexample to a correct DKKLM highest-path family or to a different
protective event. It proves no protective lower bound, uniform decrement,
highest-path family, association, circuit estimate, `qip`, or `thm:main`.

## Work deliberately not integrated

The stopped highest-path and both-zero directions had no accepted final
submission. Their private findings remain unintegrated and are not represented
as completed mathematics. Continued work must address genuine below-path
exterior stability and the actual both-zero association, respectively.

The finite reveal-conditioned FKG bridge, ratio algebra and both bounded
obstructions integrated here do not complete Lemma 19.4, the uniform circuit
input, `CrossingArmTails`, `qip`, or `thm:main`.
