# `smwywdxrf`: constant shear, adjacent bands and dihedral comparison

## Result and proof boundary

Three independently reviewed and replayed packages establish finite,
well-scoped changing-cell comparison mechanisms. They are not a proof of
`celiso`, `celshort`, `celwide`, `celall`, full E1, the physical small-mass
response, tightness, `qip`, `O1`, `MainMomentStatement`, or `thm:main`.
In particular, the new direct comparison modules do not establish the missing
`hfair` fair-phase compatibility, the scalar mean-cell evaluation, or uniform
smallness of the defect.

Seven source/client modules and three new audits are integrated, with 45 new
public declarations checked individually. The verified gate has **1,325 modules
and 859 audits**.

## 1. Exact constant-height shear

`AEChangingCellResidualConstantShear.lean` constructs an explicitly augmented
observable `constantAugmentedObservable c H`, without calling it a new actual
band, and a native sheared datum `shearDatum c P`. The correction has
orthogonal potential/flux pairing: `inner_shearDatum` proves that the direct
`-2*<p,q>` term is unchanged.

`cellCoarse_add_const_quadratic` applies the existing exact `celgaug` theorem
to actual rectangular local data. This yields the observable and centre-
response conversions at one fixed environment measure, with no reflection,
transposition or reversal symmetry needed. The direct saturated-band residual
at the sheared datum is therefore bounded by the fair-phase augmented centre
response at the original datum, with the same datum subtraction.

The conditional scalar corollary gives `s*d/2` only after independently
supplying the phase-averaged augmented-response evaluation. It does not create
the evaluation or deduce collinearity after shearing.

The client uses the original anisotropic finite orbit with source second
moment `3/4`, proves non-no-op shear at `c=1`, and proves positive local
potential-plus-residual energy. A separate seed-saturated dyadic-band client
retains the all-odd almost-everywhere finite-component premise and tests the
direct residual comparison. This does not make the original orbit symmetric or
prove physical cell scalarity.

## 2. Adjacent-band Young comparison

`AEChangingCellResidualDirectDefectCutoffComparison.lean` constructs the
finite-range square integrable difference of two literal augmented residual
maps on one common law. For seed-saturated `B` and `C` it proves

$$\nu\int (Z_B-Z_C)^2
 \le 2(R_B-2\langle p,q\rangle)+2(R_C-2\langle p,q\rangle),$$
where each `R` is the matching fair-phase centre response. The proof is just
$(b-c)^2\le2b^2+2c^2$ integrated, then the direct residual-defect estimate
applied independently to `B` and `C`. There is no derived mixed cancellation,
independence, Wick formula or omitted datum term.

Its adjacent-dyadic specialization uses exactly one `hfinite` witness. The
companion theorem shows one marked component cannot be active at adjacent
dyadic bands, but does not say cross-component products vanish. This is an
individual dyadic-band comparison, not a full-minus-cumulative-cutoff identity
and not a cutoff-Cauchy estimate. Further summability and mixed-term control
would be needed for `celshort`.

The actual unit client has strictly ordered scales, adjacent activity
disjointness and positive local energy at both cutoffs on the 2×2 cell. It
does not assert `Z_B-Z_C ≠ 0` or that the difference is uniformly small.

## 3. Augmented stationary law and transposition

`AEChangingCellResidualDihedralModel.lean` packages
`reversalAverage (dihedralAverage D.π)` as a stationary model on the original
environment carrier. Stationarity is proved by pushing translations through
all eight dihedral images and reversal. An all-odd finite-component premise is
transported through the same normalization; no all-environment
`ActualBandData` is used. This augmented model is not identified with the
original anisotropic law.

`AEChangingCellResidualDihedralComparison.lean` constructs the reindexed
transposed family with an explicit affine seed equivalence, proves its seed
saturation and oriented negated phase-value formula, and proves exact
fixed-phase `F-R` conversion at the transposed datum. A direct residual defect
for the transposed marked configuration follows immediately.

The separate `hfair` premise is deliberately retained in
`augmentedResidualZ_sq_le_originalPhaseCentreResponse_of_fairPhase`.
Pointwise/fixed-phase comparison does not identify two fair-phase integrals of
the two different fixed transposed families. This remaining compatibility, as
well as the scalar evaluation, is a genuine unproved input, not silently
imported symmetry.

The finite-orbit client has positive source moment on the explicitly augmented
law, transpose/reflection/reversal invariance on that same law, positive local
energy on the 2×2 cell, a nontrivial axis change from `e0` to `e1`, and the
direct defect for the transposed marked configuration. None of these clients
is the intended balanced plane model.

## Verification and integration proof record

The coordinator independently reran all three original reproduction drivers,
with Lean exits 0, then separately passed whole-root aggregate imports with
the new clients. Source, client and audit elaboration were replayed before
integration. Canonical `SquareIce.Components` imports replaced the member's
private `SquareIceDihedral` packaging; no extra top-level vendor tree is used.

The dependency-aware root build reports
`Built 1325 local SquareIce/Carleson/PicksTheorem modules`. Focused audits
check 16 constant-shear, four adjacent-cutoff and 25 dihedral declarations.
Only `propext`, `Classical.choice`, and `Quot.sound` occur in those reports.

The complete subsequent registry ran **859 fresh audit invocations on 1,325
local sources in 1,337 seconds**. It reports **22,165 permitted axiom groups**
and **348 axiom-free declarations**, with only the same permitted axioms. A
widened root scan found no forbidden proof constructs. The unchanged frozen
source/configuration/registered-audit digest is
`c70d68a8668f7416412e97a7b2d5c5ff5b47447522a063657bee7b7fb9897fa5`.

The root build re-elaborated only the seven new source/client modules and the
root aggregate; this is not a from-empty build. The unrelated tracked
`IntegratedAudit.log` remains outside publication staging, with its legitimately
generated current-root output retained rather than rolled back. See
[the final gate record](verification/final-1325-gate.json),
[the independent source scan](verification/source-1325-scan.txt), and
[the integration hash manifest](SMWYWDXRF_INTEGRATION.sha256).

## Remaining work

Use these mechanisms only within their named models and hypotheses. The next
steps are compatible fair-phase evaluation on an actual changing-cell field,
continued coherent short-comparison iterations, and the separate full-block
`celiso` and response statistics. The accepted local and conditional results
are not replacements for those gaps, nor for the other physical, probability,
multiplier or process obligations.
