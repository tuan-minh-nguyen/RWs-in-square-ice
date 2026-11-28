# `smx01insp`: actual geometric-time reversible height identity

## Mathematical status

This board produced verified geometric-time and reversible-resolvent components
for the **original** `SquareIce.InfiniteVolume.StationaryModel.phi`, with
independent coefficient and probability-layer checks. The board has ended
solved for those bounded directions. It does **not** prove `qip`,
`MainMomentStatement`, `thm:main`, any complete pivotal gate, an intended
full-plane logarithmic height law, a direct skew-source estimate, or the full
physical small-mass response.

The source checked throughout was
`attachments/autoformalise-the-lean-code-rnuv/main-4.tex`, SHA-256
`d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
Every independent replay used Lean 4.33.1/compiler `819816b2…`, pinned
Mathlib `0df444a360…`, and the same canonical `SquareIce.*` interfaces.
No dependency or Git branch was changed.

## Accepted source layers and exact identity

The normalized full-plane height supplies bounded backward increments
$b_j=h(0)-h(-e_j)$, their $L^2$ representatives `b D j`, and the real second
moment $V(z)=E_\pi[(h(z)-h(0))^2]$. `ReversibleHeightSource` proves their
boundedness, $\|b_j\|=1$, $V(0)=0$, $V(z)=V(-z)$ by endpoint reversal and
stationarity, and the exact second-difference identity:

$$2\operatorname{re}\langle b_j,T_zb_j\rangle
 = V(z+\operatorname{step}_j)+V(z-\operatorname{step}_j)-2V(z).$$

The original drift decompositions are not weakened or re-signed:

```lean
D.phi 0 = (2 : ℂ)⁻¹ • (b D 1 + D.translateL (-step 0) (b D 1))
D.phi 1 = -((2 : ℂ)⁻¹ • (b D 0 + D.translateL (-step 1) (b D 0)))
```

`ReversibleHeightResolvent` proves the contraction/Neumann-series
axiomatization for $r=2/(\lambda+2)$, absolute convergence of weighted
covariances and quadratically bounded shifted sequences, translation
invariance, the midpoint parallelogram identity, and the mass balance. It
also proves $[0,1]$ normalization of the two quarter-difference corrections.
The true nonreversible massive response is not equated to a weighted
reversible formula.

`ReversibleExplicitSimpleWalk` uses the uniform finite-path law on
`Fin n → Fin 4` with weight $(1/4)^n$, and proves the exact finite-path
operator-power/translation dictionary. `ReversibleGeometricTime` connects
actual nearest-neighbor paths with the canonical inductive path bound,
establishes $|V(S_n)|\le n^2$ before geometric summation, and telescopes
with $V(0)=0$. For **every supplied `D : StationaryModel` and positive
$\lambda$, with no additional statistical hypothesis**, its main theorem gives

$$\sum_i Q_\lambda(\Phi_i)
 = \mathbb E[V(S_{N_\lambda})]
  -\frac14\bigl[Q_\lambda((I-T_{-e_1})b_2)
               +Q_\lambda((I-T_{-e_2})b_1)\bigr].$$

Here $Q_\lambda$ is the literal `hMinusEnergy`, $r=2/(\lambda+2)$, and
$\Pr(N_\lambda=n)=(1-r)r^n$. The source proves the weight nonnegativity,
$1-r=\lambda/(\lambda+2)$ and total mass one. The public client uses the
actual `reversibleEnergy D i lambda` on the left. The subtracted correction,
including its $\tfrac14$ factor, belongs to $[0,1]$. No negative covariance
has been discarded in these proofs. Arrow-reversal invariance is separately
retained only where the projection off constants is asserted.

The distinct `ReversibleHeightIdentity` layer also proves

$$a_i(\lambda)=2\sum_zG_{2\lambda}(z)
 \operatorname{re}\langle\Phi_i,T_z\Phi_i\rangle$$

with absolute summability without a covariance sign assumption, the exact
two-mass increment formula, the source $F_i=-2\Phi_i$ mass-$2\lambda$ normalization, the elementary physical bound `massiveResponse ≤ 2*a_i`, and the
exact Schur lower comparison. These are still not a direct
`dualSkewEnergy ≤ C*a^(3/2)` theorem or a physical upper log response.

### Module-path integration detail

m1 and m4 independently used the filename `ReversibleSimpleWalk.lean` for
mathematically different interfaces. The m4 additions are canonicalized as
`ReversibleExplicitSimpleWalk.lean`; its namespace and declarations are
unchanged, and the only declaration-file edit is the m4 geometric module's
import path. m1's already accepted path module is preserved. The new m4 full
root audit enumerates only the four genuinely new m4 modules, rather than
recounting the previously audited m1/m3/m6 sources or creating an umbrella
instance collision.

## Independent coefficient and finite-model checks

m5 independently derived the same general identity and its $[0,1]$ correction
in `ReversibleHeightAssemblyAudit`. This second general proof is retained as
review evidence rather than redundantly integrated. The independently replayed
`ReversibleHeightCoefficientAudit` and its client are integrated instead.
On the exact Dirac-on-diagonal stationary model, they verify the literal
canonical `phi 0 = one`, `phi 1 = -one`, sources both `one`, height geometric
expectation $n$, and energies $\lambda^{-1}$ each: their sum is $2/\lambda$
and both correction terms vanish. At mass one the energy sum is two and the
correction is zero. This is a flat finite-orbit coefficient diagnostic, not
intended nonperiodic square-ice evidence.

The accepted `RowBandExactObservables`/`RowBandGeometricTimeClient` work on
the unchanged periodic `rowModel`: horizontal base drift $+1$, direct skew
drift $-1$, mean zero, lag-two vertical covariance $-1$, unit source norms,
$hMinusEnergy=(1+\lambda)^{-1}$, and dual-skew energy $(1+\lambda)^{-3}$.
At $\lambda=1$ the latter is $1/8$; at $\lambda=1,\mu=1/2$, the actual
finite left-increment premise is exactly equivalent to
$K\ge8\sqrt2/3$. These nonzero computations validate the interfaces, not
nonperiodic full-plane square ice, logarithmic response or Gate 2.

## Geometric stopped walk and conditional logarithmic transfer

`ReversibleGeometricLog` constructs the recursive uniform four-step walk on
`Choice = Axis × Bool`, proves support and integrability, and obtains
$E|S_n|^2=n$ and $E|S_n|^4=2n^2-n$. The probability stopped-walk measure
mixes those finite laws by $(1-r)r^n$. It has exact moments

$$E|S_{N_\lambda}|^2=\frac2\lambda,\qquad
 E|S_{N_\lambda}|^4=\frac{16}{\lambda^2}+\frac2\lambda,$$

the latter at most $18/\lambda^2$ for $0<\lambda\le1$. The normalized
second/fourth-moment argument gives probability at least $1/18$ for
$1\le\lambda|S_{N_\lambda}|^2$. All radius integrability and Jensen
prerequisites are proved; the client evaluates second/fourth moments two and
eighteen at mass one.

For the **actual** `TorusLimit.heightSecondMoment D.pi z 0`, the logarithmic
theorem retains explicitly the exact stopped-expectation identity/correction,
$0< \lambda\le1$, $0\le q\le1$, $\lvert V(z)\rvert\le\lVert z\rVert^2$, and
pointwise two-sided bounds by $\log(1+\lVert z\rVert)$. It then proves the
sum window with lower term $c/18\cdot\log(1+\sqrt{\lambda^{-1}})-1$ and upper
term $C\log(1+\sqrt{2/\lambda})$. The component version separately retains
actual square-axis energy equality, $\lambda\le1/2$ and $72/c\le
\log(\lambda^{-1})$, and gives
$c/144\log(\lambda^{-1})\le a_i\le C\log(\lambda^{-1})$ for both axes.
Neither `prop:height.variance`, intended-law square-axis interchange, stopped
walk/finite-path conversion nor their torus-to-plane limits is hidden in this
theorem. Those remain separate obligations.

## Review evidence

The coordinator independently reran all member reproductions and checked the
actual decisive declarations, not just successful board reports:

| Package | Direct/full-root verification already replayed |
|---|---|
| m1 | 3 sources; 71 full-`@` signature/axiom pairs; 70 three-axiom reports, one propext-only |
| m3 | 2 sources; 34 paired reports; exact selected-row diagnostics |
| m6 | 2 sources; 59 paired reports including both constructors of `SimpleWalkPath`; allowed case-specific axiom-free reports |
| m4 | 8-source replay; 279 paired reports with 13 axiom-free reports; zero warning/error lines |
| m5 | General alternative plus coefficient/client replay; 20 + 30 paired reports |
| m2 | Source/client and full-root replay; 64 paired reports; direct source/client diagnostics empty |

Only `propext`, `Classical.choice` and `Quot.sound` were accepted. The replay
packages had no `sorry`, `admit`, custom axiom, `native_decide`, `unsafe`,
`opaque`, `proof_wanted`, declaration-level constant or bare `choice`.
Direct compilation diagnostics were checked separately from axiom lists.

The m6 integration preserves the tested proof-only repair: first two diagonal
client sign proofs use explicit `rw` plus `norm_num`; the last two use the
specified `simp [drift, hω…]`. Its 59-report axiom output is byte-identical
to the original accepted replay. No statement, binder or premise changed.

## Integration and trust boundary

The historical baseline is 1,486 sources and 935 registered audits. The first
new canonical gate checked **1,493 sources and 938 audits**, adding seven
library/client modules and 164 declaration reports. It completed in 2,068
seconds with a single audit worker and identical frozen inputs, including
digest `3bf325ce6aafad55492c52d59ee840231e0265c50d3502856793e652f01ad58b`.

The final coalesced registry checked **1,509 sources and 945 audits**. It adds
23 source files, 10 audits and 415 declaration reports to the historical
baseline. Among them are 16 declaration-file additions after the first gate:
101 geometric/response declarations from m4, 30 coefficient/client declarations
from m5 and 64 stopped-walk declarations from m2 in the second batch, then 24
for the stopped-measure bridge, 11 for path representation, 6 for skew/secant
distinctions and 15 for support transport. The m5 alternative general assembly
is not redundantly integrated.

The successful build and registry used one audit worker, took **2,029 seconds**,
and had **24,787 nonempty permitted-axiom groups**, **360 axiom-free reports**,
no Lean errors or warnings, and only `propext`, `Classical.choice` and
`Quot.sound`. Exact input fingerprints were unchanged, with final digest
`75f2961655a40127c9a94181b20e83e1f938052454775d73628b3168fe39bced`.
The final build log reused 1,507 cached modules and compiled the stopped
transport client and umbrella, completing 1,509 saved module states. Both
runs were cache-assisted, **not from empty**. The final saved module-state
map also has 1,509 entries.

Earlier private preflight failures for module order, incomplete binary overlay,
proof-script helper syntax and process-control timeouts are retained. They are
not presented as mathematical failures or successful from-scratch checks. The
two documented process-control interruptions were explicitly resumed; the
interrupted build log is retained, and the final registry was a complete run of
all 945 registered audits rather than a continuation of a partly completed
registry. The selected final verification files are
`BUILD_1509_dependency_aware.log`, `verification/run-1509.log`,
`verification/final-1509-gate.json`, and
`verification/source-1509-scan.txt`. This is evidence for the declarations and
their surviving hypotheses, never for a hidden statistical input.

## Follow-up `smx02psv3` board

All four follow-up directions were independently replayed and accepted with
bounded scopes. They add:
`ReversibleGeometricBridge{,Client}`, `ReversibleWalkRepresentation{,Client}`,
`DualSkewDirectObstruction{,Client}`, and
`ReversibleStoppedTransport{,Client}`.
The first package proves the full original-drift identity as an actual
integral against `geometricStoppedWalkMeasure` for every supplied `D` and
positive $\lambda$. Its conditional logarithmic version retains only the two
actual logarithmic height bounds: the exact stopped identity, integrability,
correction interval and walk moments are proved. The computable
`Fin 4 ≃ Axis × Bool` interface connects both finite-path libraries exactly.

The direct-skew package gives only the necessary derivative-window constant
$4\sqrt a\le K$ under positive energy, unit vector norm and the window premise.
On `rowModel`, the exact identities $a=(1+\lambda)^{-1}$ and $s=a^3$ give
$s\le a\sqrt a$ at every positive mass with constant one; the same $K=1$
left-increment premise at $\lambda=1,\mu=1/2$ fails with threshold
$8\sqrt2/3\le K$. This is a finite-orbit contrast, **not** the intended
full-plane skew control.

The independent support-bounded interchange also proves $V\le2\\,sqNorm$ and
the exact stopped expansion. The explicit $(1,1)$ client disproves the general
`l1Distance² ≤ sqNorm` shortcut used at one stage (its two sides are four and
two), not any actual theorem. The coordinator checked 161 combined full-`@`
independent audit signatures/reports, of which 15 are the new transport/client
declarations; there is no duplicate second bridge in the root.

## Completed integration boundary

The eight follow-up sources and four audits contain **56 paired
declarations**, with 24 for the stopped-measure bridge, 11 for path
representation, 6 for skew/secant distinctions and 15 for support transport.
All eight sources and all four focused audits elaborated in staging with
zero warnings or Lean errors and only the permitted axioms. Across both
boards, the completed integration is **23 new sources, 10 audits and 415
declaration reports**, for a final count of **1,509 sources and 945 audits**.
The final registry verifies these bounded components; it does not complete
the main theorem or any pivotal gate.

The important intermediate stepwise correction is visible: the general
`l1Distance² ≤ sqNorm` shortcut fails at $(1,1)$ (four versus two). Instead,
the proved `|V| ≤ 2 sqNorm` bound and support-bounded integral interchange
are used. No invalid stronger Euclidean-height premise was silently reinserted.

For scope-independent verification, `smx02psv3/m1` independently audited
161 combined full-`@` signatures/reports in the chosen finite-path/stopped-walk
environment, including its 15 new declarations, without introducing a second
copy of split A's bridge. The canonical integration includes only the two
new transport/client modules from that independent contribution.
