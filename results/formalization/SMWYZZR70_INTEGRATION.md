# `smwyzzr70`: normalized mean-cell response and scalarity criteria

## Outcome and proof boundary

Three independent bounded packages were reviewed, replayed, accepted and
integrated. They add seven source/client modules and four registered audits.
They establish exact fixed-band reversal and duality consequences, a
same-marked scalarity criterion, and an evaluated **four-observable** fair
mean-cell response on the explicitly augmented finite law.

The full `celiso` statement, the intended changing-cell response, residual
smallness, `celshort`/`celwide`/`celall`, E1, physical response, `qip`,
`MainMomentStatement` and `thm:main` remain unproved. In particular, none of
these packages evaluates a physical coefficient as `2*s + s*d/2`, computes a
numerical `d`, or proves a scale limit.

## Fixed-band four blocks and fair conversion

`AEChangingCellResidualDihedralFourBlock.lean` records the arbitrary-data fair
response
$$R_B(P,Q)=\int_\tau\operatorname{centreResponse}
 (B,\tau)(P,Q)\,d\tau.$$
For
$$C_\sigma=\texttt{transposedSaturatedData }B\,hs\,htrans\,\sigma,$$
the already checked off-diagonal reconstruction proves, for *every* `P,Q`,
$$R_{C_\sigma}(TP,TQ)=R_B(P,Q),$$
where `T` is the native datum transpose. This changes the marked
representative and the datum; it is not same-marked isotropy.

Height reversal proves both fixed-band mixed potential/flux blocks zero
without assuming fourfold averaging. The literal matrix in coordinate order
`(p0,p1,q0,q1)` is exactly `fourBlock pp qq`, with `pp` and `qq` left
unevaluated. A separate equivalence identifies the additional fixed-family
transpose covariance needed for a same-marked comparison. The client has
positive genuine two-by-two, unit-weight local energy and all eight named
words in the lattice-dihedral group on the **explicitly augmented** law. Its
pp/qq scalar example is expressly a four-observable orbit matrix, not the
fixed-band matrix.

## Fixed-band positivity, product bound and scalarity criterion

`AENormalizedMeanCellFixedBand.lean` identifies the native potential/flux axes
with the canonical `datum2Basis`. The actual one-phase normalized matrix is
symmetric, has zero mixed blocks under reversal, and satisfies
$$qq_{00}>0,\qquad pp_{00}\,qq_{00}\ge1,\qquad M\ne0.$$
The first two are obtained from the established finite-cell variational
Young/duality arguments, not from an assumed positive source moment or a
scalarity hypothesis. The module also exposes the arbitrary-`P,Q` fair
conversion for genuinely distinct response data.

`AENormalizedMeanCellScalarity.lean` then proves the exact equivalence
$$\operatorname{PP}=pp_{00}I_2\ \land\
  \operatorname{QQ}=qq_{00}I_2
 \iff \operatorname{Ref}(PP)=PP\ \land\ \operatorname{Tr}(PP)=PP
 \ \land\ \operatorname{Ref}(QQ)=QQ\ \land\ \operatorname{Tr}(QQ)=QQ,$$
where the datum transformations keep the band, phase, cell, mass and
probability law fixed. **Neither side is asserted.** This isolates the missing
same-marked response covariance instead of replacing it by fairness between
different transposed marked families. The compatible client again uses the
nonempty, seed-saturated all-odd level-zero band on the separately augmented
law, with positive actual `phaseJointCellDataMap` local energy.

## Evaluated four-observable fair response and residual transport

`AESaturatedFairMeanCell.lean` evaluates the response after averaging the
four transformed observables. For source fair centre response `R_B`, its pp
and qq coefficients are explicit half two-axis traces:
$$a_B=\frac{R_B(p_0,p_0)+R_B(p_1,p_1)}2,\qquad
  b_B=\frac{R_B(q_0,q_0)+R_B(q_1,q_1)}2.$$
For every reflection-, transposition- and reversal-invariant stationary law,
the four-observable fair four-block is evaluated exactly as having diagonal
scalar pp and qq blocks and zero mixed blocks. Real reflection/transposition
covariance proves the diagonal and intra-block entries; physical height
reversal proves the mixed cancellations. For the transposed seed-saturated
representative, the result has the same evaluated block as its source.

`qqFairScalar_pos` derives positivity from the existing phase-orbit Young and
nonnegative-response argument. It is not a default zero-band or positive-cell-
mass assumption. The scalar coefficients remain integrals involving the
actual cell, offsets, phase law and weight: the four-observable orbit has not
been removed.

The same fixed-band conversion supplies exact fair transport for the actual
normalized local `F+R` energy and `F-R` moment through
`phaseJointCellDataMap`. The proof preserves
$$\nu\,\mathbb E\|F-R\|^2=R_B(P,P)-2\langle p,q\rangle,$$
including the mean-datum subtraction. The concrete client combines both
seed-saturated families, positive qq and a positive genuine local energy.
This exact transport does not show that the residual defect is small.

## Verification and integration

The original `m2` and `m3` reproduction scripts were rerun successfully by the
coordinator; all three original packages had independently checked
reproductions before acceptance. Separate complete-root aggregate probes
passed. All 20 declarations in `m2`, all 13 public axiom groups in `m3`, and
all 10 in `m1` use only `propext`, `Classical.choice` and `Quot.sound`.

Canonical integration keeps source and client modules distinct. The shared
fair-conversion proof in `m1` is reused by `m2` and `m3` rather than duplicated;
no theorem statement is weakened. `m3`'s integral definition is retained so
that local `simp only` normalization keeps its original meaning. The
previously isolated alias experiment failed expectedly and was discarded in
scratch before integration. Audit bookkeeping was corrected in scratch, not
by omitting declarations. The combined focused package then built all seven
modules, an aggregate importing the complete existing root and the new
modules, and four audits: **58 full `@` declaration checks and 43 permitted
axiom groups**. The older member originals and failure logs are retained
outside the commit.

The subsequent dependency-aware root build reports **1334 modules**;
only the seven new source/client modules and the root aggregate were compiled
from source, with **1326 cached modules**. This is not a from-empty
rebuild. No broad warning-free claim is made. The complete registry executed
**864 fresh audits**, scanned **1334 local sources**, and reported
**22215 permitted axiom groups** and **348 axiom-free declarations**,
with no other axioms than the three permitted foundational ones. Build plus audit
elapsed time was **1319 seconds**. The independently widened source scan found no forbidden
constructs. The frozen source/configuration/registry/audit fingerprint is
`a4413080395ad8dc858229d3669c9a26fd94113e98281177a2c157a8071f1f7a`; before/after snapshots are identical.

Supporting records are
`BUILD_1334_dependency_aware.log`, `verification/run-1334.log`,
`verification/final-1334-gate.json`, and
`verification/source-1334-scan.txt`. The unrelated tracked
`IntegratedAudit.log` retains its pre-existing modifications and regenerated
current-root output; it is deliberately outside this package's manifest and
staging list. No scratch, member, attachment or historical-log collection is
staged wholesale.

## Remaining mathematical input

The manuscript's `celiso` argument uses square isometries of **the same
physical component-gradient and primitive field**, with oriented signs,
zero-off-filled-set gauges and preserved radius cutoff. Seed saturation and
fair conversion between different reindexed marked families do not by
themselves prove that same-marked field covariance. The next substantive
input is this canonical cutoff/mark invariance (or a precisely identified
source-level replacement), followed by a genuine source fair-response
evaluation and the changing-scale defect bound.

The new positivity and scalarity criteria do not create the intended
infinite-volume law, its DKKLM orbit structure or the required autonomous
`2*s+s*d/2` evaluation. The four-observable evaluation is not that physical
same-marked-cell evaluation. The residual `F-R` correction remains explicit,
so it cannot be discarded in favour of the coarse 64-fold upper cap.
