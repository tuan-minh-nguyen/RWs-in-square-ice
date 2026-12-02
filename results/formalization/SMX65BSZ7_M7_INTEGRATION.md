# SMX65BSZ7 m7 integration — changing-cell defect-and-scale output

Parent: `991bdfa46941b6bf207b5b3e23b5215c07777801`.
The eighth accepted package adds two canonical analysis modules and one
registered dynamic audit. It supplies the fair-mean-matrix/old-scale bridge to
an actual conditional changing-cell recursion; it does not prove
`celshort`, `celwide` or `celall`.

## Mathematical scope

`integral_augmentedCellFaceData_offset_eq_anchored` identifies independent-
offset scalar cell statistics with the zero-offset anchored statistic by an
actual cell-anchor `augTranslate`, including the checkerboard phase increment.
The fair phase follows from the proved previous phase integral identity.
Neither an environment/product-law identification nor a fixed/fair-phase
interchange is asserted.

The normalized pure-flux response has scaling `(t⁻¹)^2`.
`integral_normalizedCellCoarse_error_pureFlux_eq_oldScaleCurrentResidual`
therefore identifies the normalized response mismatch with the old-scale
current residual. Cauchy--Schwarz controls it by the actual outer-operator
normalized-error second moment. The exact reciprocal argument yields the
inverse-flux change bound `s*ε/(1-ε)`, not a first-order approximation.

The full scalar `celiso` calculation evaluates all sixteen response entries
on a diagonally scaled datum, with mixed blocks zero as prescribed by the
supplied celiso hypothesis. Thus
`integral_cumulativeNormalized_dualCellEnergy_eq_oldScaleEquatorResidual`
holds for independent cutoffs and square-cell sizes on the actual cumulative
fair law. The reflection, transposition, reversal and AE component-finiteness
laws remain explicit actual-model inputs.

For `E_big ≤ ρ E_small + R`, an initial estimate `d₀/2+η` and outer normalized
error at most `ε`,
`cumulativeNormalized_changingCell_defect_and_scale_of_energy_comparison`
proves both the defect and exact scale bounds. Under `ρ ≤ θ/(1+ε)`, the defect
bound contains the retained term `-2*oldScaleCurrentResidual^2`, alongside
`θ*d₀+2*(1+ε)*(ρη+R)`. No positivity-only or defect-only contraction is
inferred.

`actualCumulative_nestedDualEnergy_changingCell_output` uses the accepted
`actualCumulative_nestedDualEnergy_contraction` directly. It preserves the
nested geometric event, fine/coarse estimates, scale inequalities, normalized
tile error, `hd`, and exact `K`, geometric `d`, `Mn`, `R`, contraction ratio
`ρ=K/(K+1/2-d)` and error `E`. Its `hinitial`, `hOuter` and `hρθ` remain
explicit hypotheses. It does not derive those estimates, old coarse bounds,
new `herror`, protective probability, regularization, wide-band variance, or
a scale ladder.

O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain open. Acceptance of
this bridge and a solved board do not establish mathematical completion.

## Verification

`SMX65BSZ7_M7_COORDINATOR_REPLAY.log` independently reruns exact BASE/pin/package
and protected-input hashes, the correct swarm lock, fail-closed source/read
scans, two empty-log warning-fatal fresh native source builds from an
unrelated cwd, assigned BASE compatibility and protected-base checks. The
complete dynamic inventory contains **36 mean-matrix entries plus one client
entry**, all with full `@` signatures and individual axiom reports. There are
no private or metadata-only entries and no unavailable axiom reports. Only
`propext`, `Classical.choice` and `Quot.sound` occur.

All three mathematical/audit files are byte-identical to that accepted
package. `BUILD_SMX65BSZ7_M7_TARGETED.log` freshly elaborates both canonical
modules and the aggregate and independently reruns the same dynamic audit.
The checkpoint has **2,070 modules** and **1,299 unique registered audits**.
Across the eight bounded campaign packages these are **18 new modules and 8
new dynamic registered audits**. The complete build/audit gate remains a
separate next step; this targeted record alone is not a release claim.
