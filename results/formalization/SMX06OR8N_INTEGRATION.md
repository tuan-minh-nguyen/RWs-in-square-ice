# `smx06or8n`: exact square-axis and unitary transport

## Mathematical status

Four independently replayed packages have been integrated on the existing
`main` line. They establish actual square-axis transport for a supplied
`E : BalancedPlaneLimit`, reversible/nonreversible resolvent transport under
the appropriate generator hypotheses, and conditional two-axis reversible
logarithmic windows. They do **not** construct `BalancedPlaneLimit`, establish
its logarithmic height law, close any pivotal gate, or prove `qip`,
`MainMomentStatement`, or `thm:main`.

The supplied source remains `attachments/autoformalise-the-lean-code-rnuv/main-4.tex`,
SHA-256 `d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
The toolchain is Lean 4.33.1 / compiler `819816b2…`, with Mathlib pinned at
`0df444a360…`. No dependency pin or Git branch changed.

## Exact integrated files

Seven source modules and four registry audits were added:

- `SquareIce/Analysis/AxisInterchange.lean`;
- `SquareIce/Analysis/AxisInterchangeClient.lean`;
- `SquareIce/Analysis/ReversibleTransposeSource.lean`;
- `SquareIce/Analysis/ReversibleTransposeSourceClient.lean`;
- `SquareIce/Analysis/UnitaryResolventTransport.lean`;
- `SquareIce/Analysis/StationaryModelUnitaryTransport.lean`;
- `SquareIce/Analysis/BalancedPlaneReversibleTranspose.lean`;
- `tests/square_ice/AxisInterchangeAudit.lean`;
- `tests/square_ice/ReversibleTransposeSourceAudit.lean`;
- `tests/square_ice/UnitaryTransportAudit.lean`;
- `tests/square_ice/BalancedPlaneReversibleTransposeAudit.lean`.

`SquareIce.lean` imports the two clients and the two non-client consumer-facing
modules (`StationaryModelUnitaryTransport` and
`BalancedPlaneReversibleTranspose`); the other three source modules are reached
through their dependencies. The registry adds the four audits immediately
before its final `IntegratedAudit.lean` entry.

## What the transposition actually says

`transposeEnvironment` exchanges the two oriented arrow coordinates at
`swapPoint x`. The raw drift interchanges axes **without a sign**:

$$D.\mathsf{drift}\,i\circ\mathsf{transposeEnvironment}
 =D.\mathsf{drift}\,(\mathsf{axisSwap}\,i).$$

The normalized height instead obeys

$$h(\mathsf{transposeEnvironment}\;\omega)(x)
 =-h(\omega)(\mathsf{swapPoint}\;x).$$

Height increments and backward height increments therefore carry a minus sign;
squaring erases it and yields the coordinate-swap covariance of the height
second moment. The client explicitly rejects the unsigned increment convention:
it would force any nonzero increment to vanish. A literal diagonal-environment
client checks that the two backward increments become $-1,-1$, whereas the two
raw drift components become $-1,+1$. This is an interface/orientation check,
not an intended full-plane statistical model.

For generic `D : StationaryModel`, the $L^2$ construction requires the explicit
measure-preserving hypothesis

```lean
hT : MeasurePreserving transposeEnvironment D.pi D.pi
```

(where `pi` denotes `D.π` in Lean). `transposeL D hT` is built using
`Lp.compMeasurePreserving`; `transposeUnitary D hT` is an involutive unitary
equivalence. The original drift satisfies
`transposeL D hT (D.phi i) = D.phi (axisSwap i)`. Translations, local rates,
`G`, `symmetricPart` and the positive-mass resolvents preserve their physical
signs and normalizations. For `E`, these are instantiated using the already
present `E.measurePreserving_transpose`, not a newly postulated law.

The generic operator layer deliberately has two distinct inputs:

- a unitary `U` intertwining `P.S` transports `H = lambda I - S`, its inverse,
  `hMinusEnergy`, `dualEnergyAtMass`, and the reversible wrapper;
- a unitary intertwining `P.generator` transports the full nonreversible
  resolvent and fixed-positive-mass `massiveResponse`. Specializing that
  equality to two source vectors requires an explicit `hfg : U f = g`.

Lattice-average covariance and geometric series are also transported termwise.
These proofs do not use a weighted-$R$ norm comparison or identify reversible
and nonreversible energies. A fixed-mass equality is not an asymptotic estimate.

## Balanced-plane consequences and surviving premises

At each `0 < lambda`, the actual two original drift components on one supplied
`E` have equal `hMinusEnergy`, `dualEnergyAtMass`, `reversibleEnergy`, and fixed
positive-mass `massiveResponse`. The height second moment satisfies
`V E.model z = V E.model (swapPoint z)` and the finite/geometric stopped-walk
integrals inherit the corresponding transpose covariance.

The two-axis logarithmic corollaries retain the actual full-plane bounds on
`log (1 + stoppedWalkRadius z)`, `0 < lambda`, `0 < c`, and `0 < C`. The window
version requires `lambda ≤ 1`; the growth version requires `lambda ≤ 1/2` and
`72 / c ≤ Real.log lambda⁻¹`. They give the two-sided component bounds already
stated in `BalancedPlaneReversibleTranspose.lean`; transposition supplies only
the equality converting the sum to either component. It supplies neither
`prop:height.variance`, the torus/DCHLRR statistical inputs, nor the intended
small-mass physical response.

## Independent replay and declaration coverage

The coordinator reran all four member reproduction packages against the
canonical inputs. The retained logs are
`.scratch/review-smx06or8n-m1/replay.log`, `…-m4/replay.log`,
`…-m2/replay.log`, and `…-m3/replay.log`. All source/client/root checks were
freshly successful with no warnings or errors; every new declaration received a
full-`@` signature report with `pp.fullNames`, `pp.universes`, and
`pp.explicit`, followed by an individual axiom report.

Relative to the 1,509-source baseline, the four packages add **120 nonempty
permitted-axiom groups** (42 + 30 + 31 + 17) and **four axiom-free reports**.
The retained package replays separately check 44 source/client declarations for
axis interchange, 32 for the height/path source, 27 new plus four canonical unitary
transport declarations, and 17 new plus three canonical balanced-plane
declarations. These package coverage conventions explain why a package's total
report count need not equal its contribution to the global nonempty-axiom counter.

## Completed global checkpoint

The combined cache-assisted build and serial registry completed without changing
its frozen inputs:

| Measure | Verified value |
|---|---:|
| Local Lean module sources | 1,516 |
| Registered audits | 949 |
| Nonempty permitted-axiom groups | 24,907 |
| Axiom-free reports | 364 |
| Build plus registry time | 2,213 s |
| Frozen input digest | `f7469f0c687e001c01737c460eb7a8db7c5f196dce52a826bd8cc49e4f3f420a` |

Only `propext`, `Classical.choice`, and `Quot.sound` occur in audited
nonempty axiom lists. `IntegratedAudit.lean` remains the last registry entry.
The exact source and registry hashes before and after the gate are identical.
The build and registry are **not from empty**; recorded cache states were reused.
A later post-run snapshot helper had a path-level error; its corrected hash
check agrees with the completed registry, so the entire registry was not
pointlessly rerun.

Selected verification records are:

- `BUILD_1516_dependency_aware.log`, SHA-256
  `33d6ebcb539310a91fa5c63b06d43a142fe41d887f5020e1ca720830aa61d5ac`;
- `verification/run-1516.log`, SHA-256
  `845cb875cc5bad6a8926c05bb930ca704976d379363603372d5dc5f4cf5e9357`;
- `verification/final-1516-gate.json`;
- `verification/source-1516-scan.txt`;
- the four focused audit logs (including their extra canonical cross-checks).

The comment/string-stripped scan checked all 1,516 sources and found no
`sorry`, `admit`, custom axiom, `native_decide`, `unsafe`, `opaque`,
declaration-level `constant`, or `proof_wanted`. Pre-existing local modifications
to `verification/IntegratedAudit.log` and unrelated untracked files are not part
of this integration.

## Open mathematical boundary

All four pivotal gates remain open. In particular, there is no complete common
intended realization satisfying the balanced/both-zero-winding, coherent
component/sign, parent/external-geometry, DKKLM, radius/crossing, phase, offset,
and `hfinite` requirements on one intended law. The torus log-height theorem's
horizontal-period limit and `PositiveLogTorusDCHLRRInput` remain inputs.

Changing-scale `celiso`/`celshort`/`celwide`/`celall`/`celmass2`, complete
glued-residual and omitted-tail statistics, the direct
`dualSkewEnergy ≤ C*a^(3/2)` control, and two-sided physical small-mass response
are not proved. `SmallMassMassiveResponseLogBounds` remains an explicit
hypothesis in the final assembly. Corrected-natural covariation, normalized
bracket convergence, Whitt/FCLT/tightness, bounded-horizon genuine $J_1$
convergence, identity covariance, physical scale comparison, and final QIP/main
moment identification remain open. This integration proves useful exact
symmetry and transport components only.
