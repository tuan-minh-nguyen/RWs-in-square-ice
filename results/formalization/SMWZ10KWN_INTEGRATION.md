# `smwz10kwn`: saturated-field covariance and fixed-band `celiso` shape

## Result and scope

Three independently reviewed members established complete-index field
covariance. The selected `m1` package additionally proves the literal native
fixed-band four-block diagonal normalization, with the duality defect and
inverse-flux coefficient defined from the actual cell response. Its three
source/client modules and one 32-declaration audit are integrated. `m2` and
`m3` provide independently checked overlapping covariance proofs and are not
duplicated in the library.

The accepted fixed-band result is: for a complete all-odd seed-saturated
`AEActualBandData B` with reflection, transposition and reversal invariance,
positive square size `N`, positive cell weight `ν`, and
$$a=\operatorname{PP}_{00},\qquad b=\operatorname{QQ}_{00},$$
the definitions
$$\bar{\mathbf s}:=b^{-1},\qquad d:=2(ab-1)$$
satisfy $d\ge0$, $b>0$, $\bar{\mathbf s}\ge\nu$, and the actual native
normalized mean-cell matrix is
$$\operatorname{diag}\!\left(\bar{\mathbf s}(1+d/2)I_2,\ 0;\
0,\ \bar{\mathbf s}^{-1}I_2\right).$$
The declaration is `normalizedMeanCellMatrix_celiso_of_isSeedSaturated`.
The mixed blocks follow from physical height reversal, not from renaming an
assumption or using a four-observable orbit.

This proves the **fixed-band normalized-cell algebraic `celiso` shape**, not
the changing-cutoff theorem or its scale recursion. No numerical value of
`a`, `b`, `sbar` or `d` is computed beyond these defining identities and
inequalities. There is no numerical `2*s+s*d/2` residual-limit theorem,
`celshort`/`celwide`/`celall`, E1, physical response, `qip`,
`MainMomentStatement` or `thm:main` claim.

## Why the marked field is covariant

On the complete index `OddFaceIndex`, seed saturation forces the seed function
to be the identity. The scale is unchanged by the relevant oriented
transports. The datatype otherwise contains only proof fields: an injectivity
proof, oddness and a.e. finite-component witnesses. Hence
`AEActualBandData.eq_of_isSeedSaturated_of_scale_eq` proves that two saturated
bands at the same scale are **literally equal**, not merely equal in law.
Consequently,
`transposedSaturatedData_eq_self` identifies the existing affine reanchored,
reindexed transposition with `B` itself. This supplies the structural fact
missing from earlier descriptions which stopped at conversions between
reindexed representatives.

The AE reflection constructor transports the genuine actual-band ingredients:
finite-component fibres; signed component potentials, including zero on
infinite components; zero-off-filled-set gauge; odd-spin orientation; the
same-scale dual-radius interval; and the complete active marked family.
Reindexing to literal odd seeds gives `reflectedSaturatedData_eq_self`.
There is no all-environment finiteness upgrade and no empty-band carrier.
An arbitrary marked subset is not claimed to have this covariance.

The original phase observable is then fixed by the oriented lattice operations:
`transposeObservable_phaseObservable_eq_self` and
`reflectObservable_phaseObservable_eq_self`. The transpose transformation
retains its oriented negative sign. The even checkerboard anchor displacement
is removed by the already proved exact saturation/translation identity; it is
not discarded by assuming a fixed translation to be a lattice isometry.
These are pointwise field identities involving the corresponding transformed
environments, not an assertion that every environment equals its transpose or
reflection.

With genuine reflection/transposition invariance of the probability law, the
native potential and flux response blocks are scalar. The generic type of the
data is retained, so the intended model's law and common AE finiteness field
remain necessary inputs. The original anisotropic finite orbit is still not
asserted to be transpose invariant.

## Coefficients and genuine nonvacuous client

`AESaturatedFixedBandNormalization.lean` defines `fixedBandSbar`, the actual
`fixedBandDefect`, and the explicit diagonal matrix shape. Its nonnegative
defect follows from the one-phase Young/duality product bound. Strict
positivity of the pure-flux coefficient uses the already proved variational
argument. The zero trial supplies $\nu\le\bar{\mathbf s}$. The potential
coefficient identity follows algebraically from $b\ne0$; it is not an added
formula-preservation axiom. The four-block equality destructs the native
sum-labelled potential/flux coordinates directly.

The client uses the explicitly dihedral/reversal-augmented `symmetricModel`
and actual level-zero `symmetricBand 0`. At `N=2`, unit cell weight and the
native nonzero `(e0,e0)` datum, it simultaneously proves:

- nonempty `OddFaceIndex` and seed saturation;
- the common all-odd AE finite-component field;
- strictly positive actual normalized local gradient-plus-residual energy;
- nonnegative defect, positive pure-flux coefficient and `1 <= sbar`;
- the complete fixed-band diagonal matrix equality above.

This is an actual positive normalized-cell input, not a default zero band or
constant-stream test. It does not construct the intended full-plane law, its
DKKLM statistics or the desired large-scale coefficient bounds.

## Verification

The original `m1` reproduction was rerun by the coordinator with exit status
zero. It freshly elaborated 18 relevant published root modules into an isolated
overlay, freshly built the three new modules, and elaborated all 32 declaration
signatures and axiom reports. The member script additionally allowed an
unqualified `choice` alias; the coordinator's independent strict parser allowed
only `propext`, `Classical.choice` and `Quot.sound`, and confirmed there was no
unqualified alias. A separate whole-root aggregate imported the published
1334-module root and the candidate client, and its central matrix/client
axiom checks passed. Independent comment/string-stripped scans found no
proof holes, custom oracle declarations or other prohibited constructs.

The independent `m2` reproduction passed all 26 signatures/axiom groups and a
whole-root aggregate; `m3` passed all 31 signatures/axiom groups and its whole-
root aggregate. The disclosed style-linter warnings are not proof gaps.
Those overlapping covariance constructions were accepted as independent
checks, not integrated again. The selected `m1` package subsumes the fixed-band
covariance theorem and adds the complete native normalization.

Canonical integration preserved the reviewed proof bodies byte-for-byte after
restoring imports and embedded audit commands. Only imports were made fully
canonical; one already integrated preceding-result import was made explicit;
member-local `#check` and `#print axioms` commands were relocated into the
registered audit. All three canonical source/client modules, a full
1334-root-plus-candidate aggregate and the strict 32-declaration audit passed
before root application.

The subsequent dependency-aware build verifies **1337 modules**. The
**1333 previously cached modules** remain cache eligible; three new
modules and the root aggregate were compiled from source. This is not a
from-empty build. The complete registry executed **865 audits** and
scanned **1337 sources**, yielding **22247 permitted axiom groups**
and **348 axiom-free declarations**, with only the permitted three.
Total build/audit elapsed time was **1123 seconds**. The widened scan
found zero prohibited constructs. Before/after frozen input hashes are
identical: `65620ee8559707afea134de68532802d6f473b67bf19a43e3c025cfc855b914b`. No broad warning-free statement is made.

See `BUILD_1337_dependency_aware.log`, `verification/run-1337.log`,
`verification/final-1337-gate.json` and `verification/source-1337-scan.txt`.
`IntegratedAudit.log` retains unrelated existing edits plus generated root
output and is outside the integration manifest and staging set. No scratch,
member or unrelated historical-log collection is committed wholesale.

## Remaining work

The local inverse-flux coefficient and defect are explicit functions of the
actual normalized cell, cut-off band, phase, square and weight. They are not
automatically the paper's scale-dependent spectral variance or a vanishing
asymptotic defect. The next concrete gap is the actual fair-phase joint-cell
response and its exact residual evaluation at a matched datum, followed by
uniform changing-scale control. The fixed-field invariance does not construct
E1 or the intended plane law, and it does not turn a fixed-cell matrix equality
into a physical second-moment or QIP proof.
