# Integration of `smx0urjy2`: compensation, residual energy and scale statistics

## Scope of this checkpoint

All eight directions were accepted by the coordinator after complete source
reading and a fresh coordinator replay of each package. Reproduction logs are
`.scratch/review-smx0urjy2/m{1,2,3,4,5,6,7,8}-replay.log`. The nine modules
contain **135 new declarations**. Two pairs of related modules each share a
combined audit, so there are **eight distinct new audit files**, not ten.
Every declaration has a full-`@` signature and an individual axiom report;
private reproductions emitted only `propext`, `Classical.choice` and
`Quot.sound`, with no warnings/errors and unchanged canonical inputs.

The accepted package is a collection of bounded mechanisms. It does **not**
construct a coherent intended realization, complete real-time forward/backward
`qcur`, prove normalized almost-sure brackets, establish changing-cell
contraction or physical small-mass response, or prove `qip`,
`MainMomentStatement` or `thm:main`. An ended board is not evidence for those
principal aims.

| Modules | Declarations | Exact established content |
|---|---:|---|
| `CumulativeChangingCellQuadraticShearMoment` | 6 | Interval second-moment control and a nonnegative protected quadratic-shear expectation bound. |
| `CellJoinedMoserBaseEstimate` | 4 | Exponent-one joined-cell normalized second-moment estimate, with every boundary residual retained. |
| `TiledCorrectorForwardBackwardCurrentHcur` | 6 | Linear terminal residual/bracket-to-current moment reduction and concrete square-cell `hcur` normalization. |
| `CumulativeFairTrialNormalizedControl` | 5 | Normalized `D.H` norm and skew-energy controls of the literal fair trial, and an actual cumulative response bound. |
| `NativeComponentFourthCrossCovariance` | 7 | Exact two-point fourth covariance by physical component, transported through E3 on the original law. |
| `CorrectedNaturalProjectedScalarMoment` | 5 | Exact fixed-time means of projected diagonal covariation and occupation-based expectation-level limits. |
| `TiledCorrectorForwardJumpCompensation` | 37 | Forward completed-jump martingale and conditional second moment on the original clock/choice prefix, plus unfinished horizon decomposition. |
| `CumulativeFairResidualDefectEnergy`, `...DefectHodge` | 65 combined | Exact scalar covariance representative and Hodge/current representation, with mass/common-scale and `ν⁻¹` dual estimates. |

## 1. Changing-cell quadratic and protected terms

The remaining quadratic term for datum `J=potentialShearDatum P` satisfies,
on the complete protective event,
$$0\le\int_G c^2\langle J,A_MJ\rangle\le
 K_{\mathrm{cell}}(\operatorname{oddDF}1\,C_s\,bandJ(2^M,2^N)).$$
This uses the exact interval `(2^M,2^N]`, its second moment and a variational
bound for the complete old phase cell on one all-face cylinder. There is no
phase-product factorization. `K_cell` is finite-cylinder dependent, and no
smallness, off-event estimate, normalized convergence or changing-cell
contraction is claimed. E3, all-odd finiteness, same-scale crossings and the
uniform first source moment `Cs` remain explicit.

### Joined-cell Moser initiation

At exponent one, the actual two-copy boundary-identified rectangle, with
`W=2*area U`, gives
$$W^{-1}M_2\le\left(b+\sqrt{128m^2\beta^2+2R}\right)^2.$$
The proof combines weighted Cauchy--Schwarz with the signed source recurrence
to control the baseline deviation `(M_1-Wb)^2`. It does not set the boundary
residual or source to zero. Physical source-pair realization, higher exponents,
iteration and residual smallness remain open. A separate higher one-step is
being developed in the next wave and is not assumed by this checkpoint.

## 2. Forward dynamics and terminal `hcur` normalization

On the original augmented clock/choice path, the outgoing rate choice gives
the exact formulas
$$\mathbb E[J\mid\text{completed prefix}]=q_f/2,\qquad
 \mathbb E[J^2\mid\text{completed prefix}]=d_f/2.$$
The completed innovation `J-H*q_f` has conditional mean zero and, using
`EH=EH²=1/2`, exact conditional second moment `d_f/2`. No cross-compensator or
mark-dependent term is discarded. The raw finite sum is a genuine square-
integrable martingale for `completedJumpFiltration`, including the literal
tiled current with its minimizing-field bound supplied by the module. The
random horizon identity still subtracts the **actual unfinished terminal drift**
and does not claim real-time optional sampling.

The backward process, reversed filtration, `(T-t)-` left limit, cumulative
compensated-square bracket and Doob inequality remain outside this result.
Consequently no `qcur` is inferred from completed jumps alone.

### Fourth-current moment and terminal estimate

The arrow has absolute value one, so the literal current's squared norm is
exactly the fourth cell moment of the full minimizing field. Terminal `qfb`,
Young's inequality and the two bracket occupations give
$$\mathbb E I_T^2\le8T\,\mathbb E|V|^2,$$
provided both residual squares are integrable **and** bounded by their
corresponding forward/backward bracket occupations. These four terminal
residual facts remain premises of the current theorem, not things it proves.

The square-cell fourth-moment estimate then yields, for a fixed coordinate,
$$\mathbb E I_{2^nm}^2\le 400(2^nm)N_n^2s_{\mathrm{Cell},n}^8,$$
with `N_n²` arising from the actual square-cell area and the required horizon
nonnegativity. This identifies the remaining input much more sharply than the
old quadratic terminal-density estimate, but it is not a reversed-process proof,
a supremum bound or full `qbrsum`.

## 3. Actual trial normalization and residual assembly

The probability-space `L²`/`L⁴` comparison, followed by the literal
`fourToTwo_fairMarginalTrialL4 = fairTiledTrial` identification, proves
$$\|u\|^2/(r^2s^2)\le4C_G.$$
The same physical trial—not a surrogate potential—is therefore controlled by
$$T(u)\le16C_Gr^2s^2/\nu.$$
Changing cutoffs receive an explicit bound under uniform `C_G≤C` and
`s_N≤S`. The cumulative response comparison keeps the true augmented-mass
identity, `D.driftXi`, original `hN4/hN2/hw`, and replaces only the trial-skew
term by `(64/ν)C_Gr²s²`. These uniform estimates need not decay: no zero-limit,
constant `C/S` derivation or physical-response asymptotic is claimed.

### Scalar scalar defect and general `xi`

At an arbitrary `xi`, the real scalar representative of the actual residual
cutoff defect retains
$$F(\bar H,\xi)-F(\bar H,p)-\sum_{\text{four signed products}}\Delta.$$
At the actual aligned datum, this is exactly minus the four same-fibre
covariances, all on `phaseLaw.prod (offsetLaw U)`. The exact announced stream
and datum forcing verifications also retain the literal constant datum. This
is an AE `D.H` representative, not a declaration that any defect is zero.
Centre-second-moment radii bound those covariances without factoring them.
The mass estimate is
$$4E_m\le4m^{-1}\int d_\xi^2.$$
At common scale it becomes
$$4E_{2\lambda}\le2r^2s^2\int(\text{four-product defect})^2.$$
Changing-field convergence requires bounded `s_N≤S` **and** a separately
specified defect-moment tail. `N4/N2` are not silently substituted for that
tail.

### Hodge representation

The new bounded covariant current `B_i` is formed from the two marginalized
fields. Its covariance follows by reindexing both phase and offset; its forward
divergence is precisely the cutoff stream plus aligned datum forcing. With
`A_i` the actual marginalized current and `C_i=A_i-B_i`, the exact defect
identity is
$$\mathfrak D=-D.\operatorname{forwardDivergence}(C_0,C_1).$$
Consequently
$$E_{\nu,m}(\mathfrak D)\le\frac{2(\|C_0\|^2+\|C_1\|^2)}{\nu},$$
using the actual Hodge conversion. The final theorem expresses those norms
as explicit integrals of real current-defect squares. Neither the scalar nor
current statistical tails are shown to vanish, and the downstream old `hw`
is not instantiated automatically.

## 4. Cross covariance and projected means

For signed bands at arbitrary radii `t,u` and faces `x,y`, coherent marks are
grouped by their actual physical component. The exact formula is
$$\mathbb E X_t(x)^2X_u(y)^2=M_t(x,x)M_u(y,y)+2M_{t,u}(x,y)^2
 -2\sum_c(a^t_{c,x}a^u_{c,y})^2.$$
This is not an independent-marked-seed or Gaussian computation: duplicate
marks have correlated signs by construction, and the fourth-spin pair
contraction corrects that properly. Conditional finite-field bounds provide
E3 test integrability. The dyadic original-law statement has literal levels,
faces and a common dyadic cylinder, and uses only E3 plus all-odd finiteness—not
restricted flip invariance. It supplies no E3 realization, DLR common law,
protective tail or changing-cell contraction.

Separately, the existing completed compensated-product martingale gives
$$\mathbb E_{\mathrm{completed}}C^a_{ii}(t)
 =\operatorname{normalizedCorrectedRealSecondMoment}(a,i,t).$$
Real-valued observables further yield the exact physical budget plus the
complete unfinished residue. An explicit normalized interval occupation input
then supplies a **mean** limit, also for the fixed-cutoff tiled trial observable.
This is not the missing almost-sure `h0`, `h1`, `hplus` statement. Centred
`d_r`, divergence-current, incident-cell and changing-field inputs remain to be
handled before normalized pathwise limits or `qbrsum` can be claimed.

## 5. Moser and verification boundary

The Moser result only initiates exponent one. A full iteration requires
simultaneous higher-exponent source identities, normalized predecessor moment
control and boundary residual control. Those are not supplied merely by the
finite inequality.

The installed source footprint for the present root gate is **1,615 local
modules and 1,024 registered audits**. Frozen input digest:
`4c20a0fa2a64cecd0c45eca655b59c81a8c51154d9fdd1d6fa6b14f8788fa4c7`.

After the full gate, the publication check found one extra blank line at the end of
`CumulativeChangingCellQuadraticShearMomentAudit.lean`. Only its final extra newline
was removed. The original full-gate digest above is retained for the pre-formatting
bytes. The current frozen-input digest is
`bbb9ae8c1c9406487d02425111630665247b788ccb3fc945f4581b53bf30ddfb`. The focused replay of that one audit, with warnings as errors,
matched the previous six-signature/six-axiom log byte-for-byte; this does not
replace the full cache-assisted gate and is not a from-empty rebuild. Original
inputs and replay evidence are preserved separately from the canonical logs.
This counts two energy/Hodge and assembly-style modules together with their
shared audits correctly; declarations are not double-counted when an audit
transitively covers the dependency module.


## Completed canonical verification

Installation is from `19bdb8d25ce5ea0c27959f90839fbe89101b8581`, after
fetch/readback. The nine reviewed source modules and eight distinct audits were byte-hashed
and added without overwriting any canonical file. The umbrella gained nine
unique module imports and the registry gained eight distinct audit names.

The dependency-aware root build and serial registry verified **1,615 local
Lean sources** and **1,024 registered audits**, reporting **26,271 permitted
nonempty axiom groups** and **373 axiom-free reports**. All 135 new
declarations have full-`@` signatures and individual axiom reports. Only
`propext`, `Classical.choice` and `Quot.sound` were emitted. No Lean warning or
error occurred. The total was **2,488 seconds**, cache-assisted and **not**
from empty. Frozen inputs were byte-identical before and after, with digest
`4c20a0fa2a64cecd0c45eca655b59c81a8c51154d9fdd1d6fa6b14f8788fa4c7`
for the pre-formatting run. The current post-EOF-cleanup digest is
`bbb9ae8c1c9406487d02425111630665247b788ccb3fc945f4581b53bf30ddfb`; it differs in exactly one byte of one audit source.

Machine records are `BUILD_1615_dependency_aware.log`,
`verification/run-1615.log`, `verification/final-1615-gate.json` and
`verification/source-1615-scan.txt`, with
```text
89a94acde496f0929c92e9a26ca00561a31b39a6559621242580a0c15551e5e4  BUILD_1615_dependency_aware.log
f460a6550aafccc4390dba45fb93bcf84a721bbedf49fef4eb963c64d7be3a96  verification/run-1615.log
```

These checked conditional mechanisms do not construct the intended E3
realization, prove qcur or changing-cell contraction, instantiate `hw`, or
prove physical small-mass response, normalized bracket limits, QIP or thm:main.
