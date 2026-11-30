# DKKLM bounded geometry, obstruction, and combinatorial ingredients

## Scope

This batch integrates the five accepted, reviewed submissions from `smx2zti86`.
Three remaining directions ended without a solution. The additions are ten
canonical Lean source modules and seven registered audits, covering 335
declarations in those modules, including generated declarations.

This is **not** a proof of DKKLM (331), a general highest crossing, a
scale-uniform protective `delta > 0`, `AdaptiveOrderedPairDecrement`, `qip`,
`MainMomentStatement`, or `thm:main`. A closed or solved specialist board is
not proof completion for any of those goals.

## Accepted mathematical fragments

### Level-raised least extension

`SquareIce/Probability/DCKMOLevelRaisedMinimum.lean` constructs the
parity-correct two-valued floor and the level-raised minimum as the join of the
ordinary least signed extension with `levelFloor (m - 1)`. On the actual
finite planar square-ice fibre it proves admissibility, the exact `m - 1`
lower bound, exact nonnegative-boundary values, and unique leastness on the
source's odd-parity-propagating domains. It also constructs a finite
distributive lattice on the level-raised signed fibre and identifies the
explicit minimum with its finite meet.

For nonempty crossing chains which touch the nonnegative exact boundary it
proves the corresponding positive/absolute crossing equality, including the
exact probability comparison. `DCKMOLevelRaisedMinimumClient.lean` supplies
nonvacuous frozen finite clients. The combined audit covers 64 + 13
declarations. This is only the boundary-contact special case: the full
enlarged-boundary restricted absolute-fibre comparison of Proposition 2.6,
Corollary 2.7, spatial Markov/domain pushing, and the high-height probability
estimate remain open. The numerical lower level is `m - 1`, not `m`.

### Low height does not force a signed circuit

`SquareIce/TorusLimit/SignedLowHeightObstruction.lean` constructs an explicit
admissible two-level completion which remains below the flat boundary level
but has opposite spins at two interior even residue classes. Thus the
low-height family is not contained in the fixed positive-or-negative signed
agreement circuit event. The period-32 inner-circuit client has exactly one
negative residue, yet the same nonvacuous low-height premise retains the
existing exact `2^(-32)` finite counting lower bound.

The 46 audited declarations establish a precise obstruction to obtaining a
signed bound from unsigned low-height finite energy alone. They do not refute
the unsigned estimate, DKKLM, or alternative arguments preserving additional
mod-four information. No positive uniform circuit probability follows.

### DCKMO high-height finite combinatorics

`SquareIce/Probability/DCKMOHighHeightCombinatorics.lean` proves the short-pair
selection of Lemma 4.2, the pairwise-disjoint finite-edge budget, and the
six-arc majority counting step of Lemma 4.3. The left/right pair is retained;
averaging over individual paths would not justify the pair estimate.
`DCKMOHighHeightCombinatoricsClient.lean` checks nonempty forced-selection and
genuinely long-arc examples. The common audit covers 21 + 54 declarations.
These are deterministic finite ingredients, not a cylinder free-energy bound,
a high-height probability theorem, or a completed circuit estimate.

### First later-contact splice

`SquareIce/TorusLimit/DiagonalFirstContactSplice.lean` splits two paths at the
first vertex of the first **tail** meeting the second tail. It proves
freshness for the donor suffix, signedness, self-avoidance, rectangle support,
and preservation of the donor's terminal vertex and the fixed-start crossing
predicate. A complementary construction handles first contact from the other
end. Neither input has to be progress-monotone.

`DiagonalFirstContactSpliceClient.lean` instantiates both constructions on
actual signed braided paths in a normalized one-Lipschitz square-ice
environment. The separate audits cover 14 + 83 declarations. This is local
outer-envelope infrastructure only: it does not choose an outermost branch by
a rotation system, construct a Jordan outer boundary, or prove global
highest-path domination.

### Adaptive exterior geometry and the support obstruction

`SquareIce/TorusLimit/AdaptiveHighestPathGeometry.lean` shows that a finite
history of actual exterior-supported signed paths is an exterior event, is
invariant on the full exterior fibre, and yields an exact contour/scar/history
fibre identity. A later path strictly inside the polar interior avoids every
prescribed exterior edge endpoint and is vertex-disjoint from nontrivial
previous paths. `AdaptiveHighestPathGeometryClient.lean` proves nonvacuity on
the period-32 protective example, including the nonempty endpoint-avoidance
region. Their audit covers 14 + 4 declarations.

`SquareIce/TorusLimit/AdaptivePolarFibreSupportObstruction.lean` adds 22
audited declarations and an explicit counterexample to raw full-fibre
substitution. Flipping an auxiliary edge on an interior square preserves the
full polar exterior fibre but leaves square-ice support. Consequently a full
fibre cannot generally be identified with its intersection with a lifted
environment event; downstream conditioning must use the existing
support-aware cardinal/probability transport. This does **not** prove exterior
support of a highest crossing, identify the separated bad event `hNC`, or
supply the adaptive probability decrement.

## Integration and verification

`SquareIce.lean` imports all ten new canonical modules. Seven audit filenames
are registered uniquely in `scripts/verify_square_ice_additions.py`. Bare
private-worker imports were rewritten only to canonical module paths during
integration. No theorem statement was weakened to obtain this gate.

The handoff had already completed the following checks on this integrated
code:

```sh
python3 scripts/build_square_ice_parallel.py
python3 scripts/verify_square_ice_additions.py --jobs 1
```

Results:

- final build completed at 2026-11-30 09:22:05 UTC with **1,743 local
  modules**, three freshly elaborated modules, exit status 0;
- subsequent serial registry covered **1,111 unique registered audits** and
  scanned all **1,743 local sources**, with exit status 0;
- only `propext`, `Classical.choice`, and `Quot.sound` occurred in audited
  declarations;
- registry elapsed 47:26.92, user 1783.24 s, system 1119.17 s, max RSS
  7,810,020 KiB, no swap; its raw log completed at 2026-11-30 10:09:59 UTC;
- final build elapsed 8.09 s, max RSS 7,415,328 KiB, no swap;
- Lean 4.33.1/compiler `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`;
  Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The base before this batch was
`1685dc74b819a32a5fd5753eb5797a41df3e5b5e`. Both checks were cache-assisted,
not an empty-cache rebuild claim. During later source-only staging, trailing
whitespace was removed from one `refine` command in
`DiagonalFirstContactSpliceClient.lean`; no Lean token, declaration, or tactic
was changed. No new Lean build or audit was run at the final publication step.

The compact committed verification record is
`verification/run-SMX2ZTI86-serial-summary.log`. The handoff's original full
build log and seven canonical axiom-audit logs remain locally in
`results/formalization/` and `results/formalization/verification/`, and its
raw serial output remains in `.scratch/smx2zti86-final-serial/registry.log`.
The presence of those local logs is not a claim about a separate
GitHub-hosted CI run. Existing Lean audits in `tests/square_ice/` make the
per-declaration checks reproducible from the published code.

## Remaining mathematical work

1. Complete the low-to-high nested intermediate circuit construction and
   actual high-height/free-energy statistical estimate, rather than treating
   finite combinatorics or the low-height bound as those results.
2. Construct the outermost/highest crossing with global domination for
   arbitrary backtracking self-avoiding crossings, then establish its actual
   exterior support and separated-event identification.
3. Prove the support-aware protective local estimate with a scale-uniform
   positive constant and pass it through the genuine adaptive transport to
   `AdaptiveOrderedPairDecrement`.
4. Complete all remaining realization, changing-cell, response, corrector,
   normalized bracket/tightness and convergence work before asserting `qip`,
   `MainMomentStatement`, or `thm:main`.
