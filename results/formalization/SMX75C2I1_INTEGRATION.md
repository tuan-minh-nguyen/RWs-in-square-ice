# SMX75C2I1 adaptive state/law and source-geometry integration

Parent: public `main` `f5ae5978e5ee1327bf28b3cc6b4740d034222903`.

## Bounded results

`RaySpinkaAdaptiveHistoryTransition` performs a common-circuit transition on
real nested proper-colouring resampling fibres. Candidate interiors are
unobserved, so both revealed exteriors and stopping histories are unchanged.
That proves branch stability and involutivity. The adaptive exchange preserves
both original finite laws, the exact retained-exterior/second product law,
and the exact failure event for whole-interior disagreement. `adaptiveStopOrLoop`
returns either a successful common-interior pair or the unchanged unsuccessful
pair for a next exploration.

`RaySpinkaAdaptiveNestedHistoryTransition` strengthens this to arbitrary
correlated predecessor histories. The predecessor kernel is the literal
product of extension-fibre resamplers: constant on its product fibre and zero
outside it. The swap preserves membership exactly, so the whole nested law
is preserved. Actual kernel/disintegration supplies original marginals, and
`previousPairLaw` supplies the next correlated predecessor. Its subsequent
state law has exact marginals and exterior/whole-second factorization. This
is an independently selected next transition, not a construction of the next
essential-height loop or recursive stop-time.

`RaySpinkaCor43SourceGeometry` instantiates actual oldPrime/newPrime/current
certified domains with earlier `BoundedLossGeometry`: `k=2^(s-a)`,
`Δ=2^(a+1)`, `C₀=2^a`, `b=C(a+1)` and depth `b+2`. It proves parent-box,
non-enclosure, large-prescale and decrement conditions and applies the global
return estimate without any uniform per-index mass. The independent
return-index dyadic gate produces an exact-zero circuit containing the whole
observation box. Its client gives common zero-circuit height/mod-3 agreement
at every observation vertex under absolute domination. The protected estimate
uses one whole event, with no cardinality loss and no middle-centre shortcut.

## Verification boundaries

The essential-height selector, adaptive absolute domination, raw RS loop-count
statistic, joint protected final-scale mass, actual stop-time continuation,
second large-domain resampling, dynamic Q_r selection and full power remain
unproved. The correlated next operator does not discharge these items by
reusing a candidate selector. Corollary 4.3 alone is not claimed to prove the
protected scale statistic. Neither small client model nor tent demonstration
is used as a probability estimate. No local covariance or changing-cell target
is assumed. `celcoupl`, `celmix`, `celshort`, `celwide`, `celall`, `qip`,
`MainMomentStatement`, `thm:main` and O4 are not completed.

## Independent checks and exact scope

The original member reproducers were independently run:
`SMX75C2I1_M1_COORDINATOR_REPLAY.log` passes all seven fresh source/client/
audit/aggregate builds; `SMX75C2I1_M2_COORDINATOR_REPLAY.log` passes all four,
with negative overlay/scanner/UTF-8/read/empty oracles and exact BASE/package
integrity. Combined there are 356 axiom checks, 317 available full signatures
and 39 explicit metadata entries (262 vs 232/30, and 94 vs 85/9). Only
`propext`, `Classical.choice` and `Quot.sound` occur.

Seven source/client modules and both canonical dynamic audits are byte-identical
to the reviewed submissions. The integrated target
`BUILD_SMX75C2I1_TARGETED.log` builds **2,205 modules** with warnings fatal and
dependency-aware caches, exits 0 in 24.90 seconds and reaches 7,599,168 KiB
peak RSS. `verification/run-SMX75C2I1-targeted.log` passes **2 of 1,359**
registered audits while scanning all 2,205 sources. A separate full registry
replay is required before publication; this targeted record is not a cold or
complete gate.
