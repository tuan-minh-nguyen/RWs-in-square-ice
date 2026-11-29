# Ordered probability bridges: canonical integration record

## Verified scope

Seven accepted submissions from `smx1kf1ad`, one with two production modules,
are now canonical. The complete incremental root build and serial registry
passed **1,660 modules and 1,046 audits**, with **27,267 permitted nonempty
axiom groups and 385 axiom-free declarations**. Only `propext`,
`Classical.choice` and `Quot.sound` occur. The new package has **259 audited
declarations**, comprising **250 permitted nonempty groups and nine axiom-free
reports**.

The registry took **2,349 seconds**; the new/changed incremental production
build took about **31 seconds**. These are cache-assisted timings, not a
clean-cache rebuild. Before/after Lean input hashes agree, with digest
`b4cb1e1b7d88223d107f941207d7c7a3eb467b536a6ee98601622817e22be153`.
Machine data are in `verification/final-1660-gate.json`, the build is
`BUILD_1660_dependency_aware.log`, the registry is `verification/run-1660.log`,
and canonical asset hashes are in `ORDERED_PROBABILITY_INTEGRATION.sha256`.

All eight production files were read and independently reproduced by the
coordinator before integration. Installation was a one-time copy with no
`sorry`, placeholder, custom axiom or alternative model. The finite-energy
import path was expanded from `M7.*` to `SquareIce.Components.*`; declarations
and their mathematical premises were not weakened. The earlier root-scanner
fix on `OrderedRectangleCrossings` uses two local `classical` invocations,
also without changing a statement.

## Canonical results and their precise boundaries

| Canonical source | Audited declarations | Result and required boundary |
|---|---:|---|
| `TorusLimit/HighestOrderedExploration.lean` | 54 (53 permitted, one free) | Greedy least-start exploration with alternating signs, maximal unique complete observations, exact path reveal cells and clopenness, and literal odd/even ordered thresholds. No geometric below-path Markov law or decrement. |
| `TorusLimit/PartialCircuitBlocking.lean` | 16 | Signed trace intersections become common vertices; opposite signs prohibit winding changes and make incompatible fixed-list joint events empty on every actual finite zero-winding lift. Zero mass is only an obstruction, not a positive circuit bound. |
| `TorusLimit/OrderedPairDecrement.lean` | 7 | Exact finite exterior-fibre disintegration and a multiplied-through successive-pair reduction on actual both-zero-winding tori and their periodic lifts. The protective local estimate on every fibre remains a premise. |
| `TorusLimit/ZeroWindingTwoGauge.lean` | 58 (54 permitted, four free) | Two exact mod-four gauges, no third representative, exact original arrow marginal and two-weight expectation/order-event equalities. Also proves zero winding gains are in 8Z, while a diagonal example separates 4Z from 8Z. Full weighted Definition 18.1/FKG circuit estimates are not supplied. |
| `TorusLimit/ZeroWindingAdaptiveExteriorDLR.lean` | 27 | Explicitly stable adaptive summaries reduce to fixed exterior fibres, with exact normalized conditional kernels, support, resampling and exterior-stable boundary control. Highest-path stability and interior/exterior spin independence remain open. |
| `Probability/ActualCutArmDyadic.lean` | 17 | Exact zero normalization, circuit-pair nested-annulus transport, finite-box ceilings and conditional arm-max/dyadic comparisons. The arm-restriction premise is indispensable; it is not proved. |
| `Probability/ActualCutArmAngularObstruction.lean` | 34 (30 permitted, four free) | An actual normalized one-Lipschitz square-ice height/environment gives `2 ≤ actualCutArmK environment seed 16 4` and `actualCutArmK environment seed 16 8 ≤ 1`. It refutes the fixed-angle arm-dyadic comparison, not DKKLM's cyclic theorem. |
| `Components/ZeroWindingFibreFiniteEnergy.lean` | 46 | Complete complementary-spin fibres with a retained off-orbit event: exact legal sign pairings, `N+FP=2P+FM`, normalized reveal/resampling, and a `1/(q+1)` conditional plus bound only under the explicit frozen comparison. No uniform `q` exists here. |

The production paths above abbreviate the project prefix `SquareIce/`.
Their eight audit files are registered in `tests/square_ice/` with those
original base names. Private/local declarations are included through the
corresponding explicit-name audits. Statements were not replaced by finite or
Dirac models.

## Consequences for the next proof target

The *ordered rectangle/event formalism* is much better positioned: there is a
canonical highest-start history, an exact local blocking reduction, and
height/exterior/two-gauge bookkeeping. The outstanding probability work is now
narrow but real:

1. **Geometric adaptive stability.** Instantiate the explicit stable-summary
   and exterior-boundary conditions on DKKLM's highest-path exploration.
2. **Full E8/weighted auxiliary-edge comparison.** The finite two-gauge carrier
   and 8Z facts do not themselves prove the weighted Definition 18.1 formula,
   spin FKG, polar-domain Markov, or a partial-circuit lower bound.
3. **Uniform positive protective mass.** Construct the local blocker with a
   width-and-volume-uniform conditional lower bound (or, for small width,
   finite energy with a genuinely uniform frozen comparison).
4. **Angle repair for `actualCutArmK`.** The current fixed-`Complex.arg` dyadic
   comparison is false. Use genuine circular order or an angular cut/gauge,
   prove identification with the paper's cyclic-order event, and only then
   attempt the quadratic linear-then-quadratic arm-tail reductions.
5. **Common-D assembly.** Actual bounded `q`, beta, `K/Z` relations and
   `CrossingArmTails` on the intended common law remain separate from
   conditional transports and finite-volume checks.

In particular, this integration does **not** establish a uniform decrement,
positive partial-circuit lower bound, complete crossing/arm tails, a complete
coherent radius realization, a small-mass physical response, `qcur`,
tightness, `qip`, `MainMomentStatement` or `thm:main`. It verifies the listed
finite bridges and the counterexample, not the bottleneck itself.

## Verification and provenance

The underlying reviewed sources were independently replayed before canonical
integration. Root compilation, audit registration and the complete registry
then confirmed the installed sources. No foreign compiled `.olean`, custom
external axiom or dependency upgrade was used. The exact canonical source,
script, audit, build/registry and document hashes are recorded in
`ORDERED_PROBABILITY_INTEGRATION.sha256`.
