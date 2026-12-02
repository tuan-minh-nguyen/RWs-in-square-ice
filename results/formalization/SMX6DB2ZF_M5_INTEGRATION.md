# SMX6DB2ZF m5 integration — rough normalized outer moment

Parent: `d68343ef64e8558f591ebc17837b77c804dc7a9b`.
The seventh accepted successor package adds one canonical analysis module and
one registered dynamic audit. It supplies a genuine rough normalized outer
second-moment bound; it does not prove `celnewl2` at the manuscript's small
rate or instantiate the full changing-cell contraction.

## Mathematical scope

Starting from exact coherent fourth-moment estimates,
`coherent_exists_nativeAnchoredCoarse_rawSecondMoment_uniform_bound` produces
`K = (18 + 128*C*L^2)*s^2` for the raw quadratic coarse response. The finite
fair zero-offset cell and actual normalized field are used, including the
environment/phase Fubini swap, scale requirement and corrected `CoherentE3Input`.
No spatial independence or smallness premise is added.

`normalizedCellCoarse_isSymmetric` follows from the genuine normalized cell's
self-adjoint coarse operator and exact diagonal datum scaling. Each unit-datum
quadratic error admits the native raw bound `K`. Subtracting its mean gives the
retained centred-variance term `2*K+2`; its mean has absolute bound `sqrt K+1`.
The complete mean-square entry estimate is `V+η²`, without dropping a variance
or mean term.

Orthogonal sum/difference polarization represents every off-diagonal symmetric
entry by two unit quadratic errors. All sixteen finite datum-basis entries have
genuine integrability and the same bound. The operator norm is bounded by the
sum of absolute matrix entries, and by Cauchy--Schwarz the mean-square operator
error costs 16² times the entry budget.

In `coherent_exists_nativeAnchored_normalizedError_sq_uniform_bound`, `K`
is exactly the variable above. The resulting rough normalized outer error is
`coherentOuterErrorBudget C L s = 256 * (2*K+2+(sqrt K+1)^2)`. This gives

* the exact nested specialization on `actualCumulativeNestedCell` and `law D`;
* a positive-constant budget whenever C>0 and the normalization is nonzero;
* a square-root positive `ε` with the intended normal-form `hOuter`
  integral bounded by `ε²`.

The actual nested cell, fair phase, cutoff, diagonal normalization and
operator norm are unchanged. No legacy E3 replacement, fixed conditional cell,
hidden smallness or finite-face-dependency is used.

Not proved here are `ε<1`, useful `hρθ`, spatial mixing, celnewl2 at the
requested rate, celshort/celwide/celall, coarse/good-event/scale statistics,
the final defect bound or scale ladder. m7's fair `hinitial` and previous
coherent moment theorems are not resubmitted as this new rough outer step.
O1--O3, `qip`, `MainMomentStatement` and `thm:main` remain open.

## Verification

`SMX6DB2ZF_M5_COORDINATOR_REPLAY.log` independently reruns exact BASE/pin/package
checks, correct lock, absolute-source CP overlays and cached-link tests,
fail-closed forbidden/read/syntax/UTF-8/relative/empty-input oracles, fresh
warning-fatal native elaboration from unrelated cwd, assigned-BASE aggregate
compatibility, and integrity of all **5,968 tracked inputs and 2,090 cached
OLEans** before and after.

The full source inventory is **26 entries = 20 explicit declarations and six
generated declarations**, all with full `@` signatures and individual axiom
reports. There are no private or metadata-only entries or unavailable axiom
information. Only `propext`, `Classical.choice` and `Quot.sound` occur.

Source and audit match the accepted package byte-for-byte.
`BUILD_SMX6DB2ZF_M5_TARGETED.log` freshly elaborates the canonical source and
aggregate and independently repeats the dynamic inventory. The measured local
checkpoint is **2,101 modules / 1,314 unique registered audits**.
The full successor gate is still pending.
