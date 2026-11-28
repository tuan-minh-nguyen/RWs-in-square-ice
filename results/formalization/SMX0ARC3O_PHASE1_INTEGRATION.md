# `smx0arc3o` phase 1: compact diagonal bracket-window transport

## Verified result and scope

`SquareIce/Probability/WhittCompactBracketWindow.lean` is integrated on the
current synchronized `main`. It gives a genuine deterministic/measure-theoretic
upgrade from diagonal **pointwise** bracket convergence to compact-window
**convergence in probability**, under the existing actual clock/choice carrier.
It does not construct a bracket or establish its square-ice statistics.

For fixed i,j,F,ω,start, the result does not pretend to deal with the smaller
corrected-natural filtration, changing-augmented families, or normalized paths.
The only statistical premise is the already existing
`CorrectedBracketConvergence B P`. In addition, the statements retain
`B n i i 0 z = 0` and monotonicity of each real diagonal bracket path. Neither
is inferred here.

## Proof retained in Lean

Seven declarations establish:

1. a real-valued deterministic limit in distribution becomes convergence in
   measure by closed-set Portmanteau;
2. every point in a nonnegative bounded time interval has neighbouring points
   on an equal finite grid, with explicit terminal handling;
3. monotone path error in a grid cell is at most the two endpoint errors plus
   the cell width;
4. on a finite measure space, pointwise convergence in measure yields
   measure-zero limiting probability for any fixed positive whole-window error;
5. specialization to the actual `CorrectedBracketConvergence`;
6. `realPathWindowError`, the literal supremum of `dist (X t) t` on an interval;
7. `correctedDiagonalBracketConvergence_sup_of_monotone`, returning that the
   probability of an error exceeding any positive threshold tends to zero.

The monotone-window theorem is first formulated with an existential bad time,
so no measurability or attainment of the supremum is needed. Finite grid unions
cover every intermediate error event; this is not a replacement of the full
continuous process by a finite grid. A small identity-covariance client tests
nonvacuity only, not physical square-ice statistics.

## Independent review and canonical checkpoint

The coordinator read the whole module and reran its complete private
`reproduce.sh`, then independently elaborated both principal bracket conclusions
against the full root. Seven full-`@` signatures/individual axiom reports use
only `propext`, `Classical.choice` and `Quot.sound`, with no compiler warnings
or errors and no forbidden constructs. The accepted library bytes were copied
unchanged; the audit was canonicalized to `SquareIce.*` imports and placed
immediately before the terminal `IntegratedAudit.lean` registration.

The subsequent complete dependency-aware build and serial registry checked

| Measure | Value |
|---|---:|
| Local Lean modules | 1,521 |
| Registered audits | 952 |
| Nonempty permitted-axiom groups | 24,932 |
| Axiom-free reports | 364 |
| Combined cache-assisted time | 2,361 s |

The seven extra reports belong to this Whitt package; the other eight new
reports belong to the reflected-height counting audit already present at the
synchronized handoff commit `9c184ebe`. Frozen input snapshots stayed
byte-identical, with digest
`e93b5427fabcc5b3ed4f4fac0e543683ef562b296f103e9a9e622f169589c45e`.
The run is cache-assisted, not from empty. All permitted nonempty reports use
only the three standard axioms, and the complete stripped-source scan is clean.

Selected records are `BUILD_1521_dependency_aware.log`,
`verification/run-1521.log`, `verification/final-1521-gate.json`,
`verification/source-1521-scan.txt`, and
`verification/WhittCompactBracketWindowAudit.log`. Independent reviews remain
in `.scratch/review-smx0arc3o/`. The pre-existing local
`IntegratedAudit.log` modification remains outside the publication set.

## What remains open

This proof does not construct common continuous predictable covariation,
integrability/right-continuity of that object, joint-natural predictability,
same-block cross terms or unfinished residue. It does not establish the assumed
square-ice pointwise bracket convergence, off-diagonal or `e1+e2` polarized
coverage, any summable `qbrsum` rate, `qjump`, tightness, FCLT/J1, identity
covariance, actual physical response, `MainMomentStatement`, or `thm:main`.

The separate raw pre-stopping covariation package and the finite/common torus
entropy programme are subsequent phases. Their existence is not represented as
completing the normalized bracket statistics or any pivotal gate here.
