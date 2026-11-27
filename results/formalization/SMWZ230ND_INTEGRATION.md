# `smwz230nd`: fair normalized response and matched residual

## Result and scope

Three independently reviewed and reproduced packages were accepted. Six
source/client modules and three audits are integrated. They establish:

1. actual fair-phase Young, positivity and zero-trial bounds, including the
   two-axis half-trace product bound without added spatial-symmetry premises;
2. the actual fair normalized four-block in `celiso`'s diagonal shape on a
   complete all-odd seed-saturated AE band with square symmetries;
3. the exact matched-axis joint-cell energy and dual-residual moments, with
   the datum subtraction retained.

With $a=\texttt{ppFairScalar}$ and $b=\texttt{qqFairScalar}$, let
$$s=\texttt{fairSbar}=b^{-1},\qquad d=\texttt{fairDefect}=2(ab-1).$$
For either native unit axis $e_i$, at the genuinely matched datum
$$P=(e_i,s e_i),$$ the package proves
$$\nu\mathbb E(\|F\|^2+\|R\|^2)=2s+\frac{sd}{2},
\qquad \nu\mathbb E\|F-R\|^2=\frac{sd}{2}.$$
Here the left sides are the actual `fairLocalEnergy` and
`fairLocalDifference`, using `phaseJointCellDataMap` on the actual square,
uniform offsets and checkerboard phase. The matched energy is strictly
positive from $s>0$ and $d\ge0$; strict positivity of $d$ is not asserted.
Also $\nu\le s$, $b>0$, and the actual fair native matrix is
`fixedBandCelisoDiagonal s d`.

These are finite normalized-cell equalities and inequalities. They are not a
numerical value of the coefficients, a proof that $d\to0$ or is scale-uniformly
small, a changing-cutoff contraction, E1/DK KLM realization, a physical
small-mass response, `qip`, `MainMomentStatement` or `thm:main`.
The $s$ here is the actual inverse normalized flux trace, not automatically
$\mathcal V(h_{\le R})^{1/2}$ or the named scale-dependent variance law.

## Fair duality for the actual finite cell

`AEFairMeanCellDuality` starts from the original `fairCentreResponse` rather
than introducing a competing expectation. It proves that Young's inequality
averages over the two checkerboard phases before scaling. The two-axis trace
product bound then sums scaled fair Young inequalities on $e_0$ and $e_1$.
This is not multiplication of independent per-phase bounds and requires no
reflection, transposition, reversal or four-orbit/scalarity premise.

The fair pp and qq half-traces are positive. The literal zero trial gives the
qq upper bound $b\le\nu^{-1}$, hence $\nu\le b^{-1}$. The aligned fair product
$a b\ge1$ and the defect $2(ab-1)$ therefore has the correct sign. The zero
trial and potential/flux linearity use the actual square size, weight,
uniform offsets and native unit axes. No global physical response is inferred.

## Actual fair normalized matrix

`AESaturatedFairNormalization` defines its matrix directly by applying
`fairCentreResponse` to `nativeMeanCellBasis`. It retains the actual square,
offsets, phase observable, anchors, environment law and weight. Complete
saturated-band pointwise covariance, separately at phases 0 and 1, evaluates
its native pp and qq diagonal blocks. Reversal gives both potential/flux
mixed blocks zero before the phase average.

`fairNormalizedMeanCellMatrix_eq_fairFourBlock` proves compatibility with the
already native evaluated four-block assembly, so the unnecessary second
four-observable orbit is eliminated rather than renamed or inserted in the
definition. The $b^{-1}$ and $d=2(ab-1)$ entries and inequalities are obtained
from actual Young/duality, zero trial and finite-cell covariance. The native
matrix has pp block $b^{-1}(1+d/2)I_2$, qq block $bI_2$ and zero mixed blocks.

The client on the explicitly dihedral/reversal-augmented
`dihedralClient.symmetricModel` and `symmetricBand 0` has a nonempty index,
shared all-odd AE finite-component witness, seed saturation, positive fair
local energy, positive half-traces, nonnegative defect, $1\le s$, and both
the native normalized and four-block equalities. It is not identified with
the intended plane law.

## Matched physical data and exact subtraction

`AESaturatedFairPhysical` evaluates every mixed term using height reversal,
then computes the four-term bilinear expansion at the native matched data:
$$R(P,P)=a+s^2b,$$
where $P=(e_i,s e_i)$. Substituting $s=b^{-1}$ and $d=2(ab-1)$ gives the
actual `F+R` equality above. For `F-R`, it separately proves
$$\langle e_i,s e_i\rangle=s,$$
using the native unit-axis norm, and applies
`fairLocalDifference_eq_fairCentreResponse`. The exact
$-2\langle p,q\rangle=-2s$ correction therefore yields $sd/2$, rather than
silently disappearing into a definition or being replaced by the inadequate
64-fold upper cap.

The coefficient aliases in this package assert definitional equality with the
canonical `AESaturatedFairMeanCell.fairSbar` and `.fairDefect`; independent
`rfl` client checks cover both. A first canonical-overlay proof showed that
unfolding only the aliases' names left the parent definitions opaque to the
simplifier. Importing the canonical normalization and unfolding both names
where used fixed those three proof interfaces without altering any theorem
statement, data, cell or normalization. No competing numerical model or
alternative cell definition is introduced.

The concrete client proves both actual moment identities for each axis,
strictly positive matched energy, and a separate positive genuine
one-phase local gradient-plus-residual energy at $N=2$, unit weight, on the
same nonempty band. It is not a claim that the augmented finite orbit is the
intended plane law.

## Verification

The coordinator independently reran all three original reproduction scripts.
The results were:

- `m3`: 15 matching full signatures and permitted axiom groups;
- `m1`: 20 matching full signatures and permitted axiom groups;
- `m2`: 19 matching full signatures and permitted axiom groups, including its
  three explicitly audited local instance declarations.

All 54 reports use only `propext`, `Classical.choice`, `Quot.sound`; none uses
an unqualified `choice` or `sorryAx`. Complete-root aggregate recompiles and
comment/string-stripped forbidden scans passed. The successful root inputs at
that stage were the 1337-module baseline plus the new candidate modules, not
a full current registry claimed by a member.

Canonical integration copied those independently reviewed sources, made the
coefficient aliases explicit and checked the complete six-module aggregate,
all 54 audits and both `rfl` alias identities. Two independently packaged
copies were needed only because one member uses root-level bare file locations
and another uses canonical `SquareIce/Components/` locations; no source was
silently omitted. The failed packaging and alias-development logs remain in
scratch and are not passing proof artifacts.

The dependency-aware root build then compiled **1343 modules**, with
**1336 cached modules**, six new source/client modules and the root
aggregate compiled from source. This is cache-assisted, not from-empty. No
broad warning-free claim is made. The subsequent **868 fresh audits**
scanned the same **1343 sources** and reported **22301 permitted
axiom groups** and **348 axiom-free declarations**. Elapsed
build/audit time was **1147 seconds**. The independent widened scan
found no banned constructs. Frozen pre/post input fingerprints are identical:
`02e31b262c988a2611cbc69e0de47704cc46b90bd045ed3955aad41948325a14`.

The supports are `BUILD_1343_dependency_aware.log`,
`verification/run-1343.log`, `verification/final-1343-gate.json` and
`verification/source-1343-scan.txt`. The unrelated modified
`IntegratedAudit.log` is excluded from the package manifest and staging list;
it is neither reverted nor used as a proof result.

## Remaining mathematical input

The declarations establish the exact fixed-cell hypotheses previously retained
by `AEChangingCellResidualDirectDefectScalar`. The direct two-axis augmented
residual bound and its tiled/`celener` consumers must be wired separately;
those later binding steps must not be conflated with completed this package.
Then the real remaining statistical inputs are changing-cell bounds, control
of the defect and matching to the spectral and physical response scales.
None of these finite-cell identities proves E1, full changing-scale celiso,
quenched $J_1$ tightness, corrected covariance, or the principal moment
statement.
