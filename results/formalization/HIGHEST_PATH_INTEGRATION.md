# Highest-path counterexample integration

## Verified result

The accepted `smx2glzat/m1` package is integrated as four source modules and
one 151-declaration audit. The build passed **1,709 local modules**, including
five fresh elaborations (the four modules and umbrella). The full guarded
registry passed **1,086 audits** with only `propext`,
`Classical.choice`, and `Quot.sound`. The 3:08.99 run performed 109 Lean
invocations, had zero bundle failures, and all 1,085 pre-existing
reference-covered logs matched independently. The new audit
`HighestPathAudit.lean` was independently elaborated and has individual
full-`@`/axiom reports for each of 151 declarations.

A tooling issue was corrected during integration review:
`ExposedDomainStabilityObstruction.normalizedHeight_flatBlockState` and
`DKKLMPolarExplored.normalizedHeight_flatBlockState` have different fully
qualified names. The fully built environment proves they do not collide;
short-name-only checks must not call them the same declaration.

Evidence:

- `results/formalization/BUILD_HIGHEST_PATH_INTEGRATION.log`
- `results/formalization/verification/run-HighestPath-batched-summary.log`
- `results/formalization/HIGHEST_PATH_INTEGRATION.sha256`

## Mathematical scope

`FiniteGeometricHighestPathCounterexample.lean` constructs an actual normalized
full-plane square-ice environment. Its ten-vertex diagonal graph admits exactly
four self-avoiding positive width-two crossings, including a right-side
continuation. Direct neighbour/Nodup proofs exhaust that catalogue rather than
merely presenting two configurations. The direct upper chord strictly dominates
every other candidate in the defined horizontal branch-separation relation. Yet
the original detour is exactly the canonical oriented code-minimal path and is
itself strictly dominated.

This is a **global-in-instance counterexample to identifying DKKLM geometric
highest-path selection with the late oriented lexicographic rule**. It does not
assert that the paper's geometric highest path fails to exist or refute Lemma
19.4. The earlier full-code enumeration approach was abandoned rather than
being hidden behind `native_decide`; all used computations remain kernel-checked
and use only permitted axioms.

The supporting three modules re-elaborate the late catalogue loop-erasure,
canonical minimality/uniqueness, self-avoiding path and narrower on-path
stability results. Those local results do not solve the general DKKLM
below-path exterior-stability problem.

A correct continuation must use a planar upper-envelope/exploration rule that
handles detours and chord shortcuts, then show stability of its exterior
resampling region. The previous lexicographic rule cannot be renamed as that
object. No association, circuit estimate, protective decrement, infinite-volume
convergence, `qip`, or `thm:main` is asserted by this checkpoint.
