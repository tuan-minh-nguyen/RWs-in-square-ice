# Random walks in square ice

This project formalises parts of Tuan-Minh Nguyen's *Superdiffusive invariance
principle for random walks in square ice*.

## Main result: Superdiffusive quenched invariance principle

For the intended translation-invariant zero-slope square-ice law, the
continuous-time walk starts at the origin and crosses each outgoing arrow at
rate one. With the paper's normalization
$$a_T=\sqrt{T}\,\mathcal V(h_{\le\sqrt{T}})^{1/4},$$
the target is:

For $\pi$-almost every $\omega$, under the quenched law $\mathbf P_\omega$,

$$a_T^{-1}(X_{Tt})_{t\ge0}\ \Longrightarrow\ (B_t)_{t\ge0}\qquad(T\to\infty),$$

where $B$ is standard planar Brownian motion. The convergence is in
$D([0,\infty),\mathbb R^2)$ with the Skorokhod $J_1$ topology. It also holds
under the annealed law, and

$$a_T^{-2}\mathbb E[X_TX_T^{\mathsf t}]\longrightarrow I_2.$$

The exact Lean definition is in
[`QuenchedJ1Statement.lean`](SquareIce/Probability/QuenchedJ1Statement.lean):

```lean
def qip (D : StationaryModel) (sbar : ℝ → ℝ) : Prop :=
  ∃ M : StandardPlanarBrownianModel,
    (∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) ∧
    AnnealedLocalJ1Convergence D sbar M 0 ∧
    NormalizedIdentityCovariance D sbar 0
```

### Mean squared displacement

For a suitable positive constant $C$ and all sufficiently large $t$, the
associated second-moment consequence is

$$C^{-1}t\sqrt{\log t}\le \mathbb E|X_t|^2\le Ct\sqrt{\log t}.$$

The Laplace formulation is only an intermediate step in its proof.

It is a consequence of QIP through the same normalization and the moment and
Tauberian arguments, not an independent replacement for QIP. It also needs
terminal-product uniform integrability or a separate moment argument. The
walk and moment source is [`paper/main.tex`](paper/main.tex), with its compiled
[`paper/main.pdf`](paper/main.pdf). Older attachments are retained for
comparison. Substantive changes in Sections 3 and 5 are tracked in
[`PAPER_SOURCE_MAIN6.md`](results/formalization/PAPER_SOURCE_MAIN6.md).
Every new paper version must update both GitHub files and regenerate the PDF
from the exact tracked source; see [`paper/README.md`](paper/README.md).
The moment interface is [`MainMomentStatement.lean`](SquareIce/MainMomentStatement.lean).

**`qip`, full O1, `MainMomentStatement` and `thm:main` are not proved.**
Conditional QIP is also unproved. The physical cutoff/scale identification,
integral and probability arguments are separate native obligations; defining
the target is not proving it.

## Latest verified checkpoint

The current source checkpoint has:

- **1,660 local Lean modules and 1,046 registered audits**;
- only `propext`, `Classical.choice` and `Quot.sound` in the audited declarations,
  including **27,267 permitted axiom groups** and **385 axiom-free reports**.

The root build is `BUILD_1660_dependency_aware.log`, and the complete registry is
`verification/run-1660.log`, both under `results/formalization/`. The new/changed
production build took about 31 seconds, and the cache-assisted registry took
2,349 seconds, not from empty. The input digest and exact counts are in
[`verification/final-1660-gate.json`](results/formalization/verification/final-1660-gate.json).

This includes Gate A's backward residual/bracket comparison, the ordered
rectangle-crossing geometry, and eight further conditional/geometric bridge
modules, with 259 newly audited declarations. A deterministic counterexample now
makes the fixed-`Complex.arg` arm-tail semantic problem explicit. The uniform
successive-pair decrement, complete quadratic/rectangle laws and main theorem
remain open; see
[`ORDERED_PROBABILITY_INTEGRATION.md`](results/formalization/ORDERED_PROBABILITY_INTEGRATION.md)
and [`ACTUAL_CUT_ARM_OBSTRUCTION.md`](results/formalization/ACTUAL_CUT_ARM_OBSTRUCTION.md).

The new packages prove forward completed-jump compensation, changing-cell quadratic moments, an exact
residual covariance defect, forward completed-jump martingales and terminal hcur decompositions, fixed-mass
skew control, changing-trial omitted convergence, and exact finite-DLR fourth
covariance. The projected/literal bracket defect is discharged from fixed-time
AE equality, while all projected limits remain inputs. The diagonal
reconstruction obstruction and covariance counterexample are bounded diagnostics,
not intended-model impossibility results. See
[`SMX0URJY2_INTEGRATION.md`](results/formalization/SMX0URJY2_INTEGRATION.md).
The conditional common-limit's three sourced mathematical premises and their
scope are separately recorded in
[`SMX0EMYPP_INTEGRATION.md`](results/formalization/SMX0EMYPP_INTEGRATION.md).
These bounded mechanisms do not prove physical response, changing-cell
statistics, actual corrected-process convergence or QIP. The remaining work
is stated in
[`HANDOFF_NEXT_PIVOTAL.md`](results/formalization/HANDOFF_NEXT_PIVOTAL.md).
The mathematical proof blueprint is
[`PROOF_BLUEPRINT.md`](results/formalization/PROOF_BLUEPRINT.md); it separates
cited quantities, native proof arguments and unproved inputs in detail.
Selected verified developments are:

- exact constant-height shear with nonzero anisotropic finite-orbit and dyadic
  clients, adjacent-band Young comparison with strict scale and activity
  disjointness, and a transposed seed-saturated family on an explicitly
  augmented stationary law. Fixed-band fair-phase compatibility is proved from
  saturated reconstructed values, with no hypothesis that arbitrary marked
  bands are isotropic;
- the direct fair-phase centre-response-minus-datum bound, with no orbit
  factor 64, a strictly positive local-energy client, and a conditional $s*d/2$
  corollary whose exact mean-cell evaluation remains an input, not a supplied
  `celiso` theorem;
- finite/coherent physical-sign transport and restricted flat-family flip laws
  through real zero-winding weak clusters;
- strict finite parent ordering and a nonempty three-layer source-simple
  nested geometry with oriented raw and normalized potentials;
- square-cell hU4, scalar hN2/hN4 under their geometric/dictionary inputs, and
  phase-augmented N2/N4 coefficients with explicit transport constants;
- a four-block mean-cell matrix under shared symmetry and coarse-integrability
  hypotheses; the strong all-environment band carrier is separately proved to
  force an empty index and zero stream;
- joint-natural projected Hermitian compensation and exact finite-grid laws,
  without mixed-occupation adaptedness; a diagonal continuous/local-BV version
  conditional on reconstruction and null visibility;
- finite-cell duality/Poincare machinery, Fejér/cutoff calculations,
  strong-path measurability, stopped-moment/UI results, and conditional Whitt
  application interfaces.

Each statement has to be used with its object and hypotheses. These are not
proofs of the intended E1 law, full four-block changing-field `celiso`, a
physical response logarithm, a common normalized bracket, or a QIP.

## Main remaining work

Start with the current bottleneck handout:
[`HANDOFF_BOTTLENECK_MAIN5.md`](results/formalization/HANDOFF_BOTTLENECK_MAIN5.md).
It prioritizes the actual finite-volume crossing/arm probability law and
contains the latest source-fidelity updates, remaining inputs, verification
contract and GitHub synchronization rules.

Before the arm-tail route, also read
[`ACTUAL_CUT_ARM_OBSTRUCTION.md`](results/formalization/ACTUAL_CUT_ARM_OBSTRUCTION.md):
the repository's fixed-`Complex.arg` dyadic arm comparison has a deterministic
counterexample. Repair its angular convention before using DKKLM's cyclic
reduction; this does not refute DKKLM itself.

For the next probabilistic milestone, see the focused
[`HANDOFF_PIVOTAL_GATES.md`](results/formalization/HANDOFF_PIVOTAL_GATES.md):
four exact gate targets, canonical reuse points, explicit completion tests and
rejected shortcuts, rather than further conditional corollaries.

The detailed, checked work order is
[`REMAINING_OBLIGATIONS.md`](results/formalization/REMAINING_OBLIGATIONS.md).
The largest gaps are:

1. the sourced rectangular-limit, maximal-entropy-uniqueness and positive-log
   DCHLRR inputs themselves, and simultaneous corrected coherent-sign,
   radius/circuit and changing-field laws on the conditional common-limit model;
2. a genuine AE/local mean-cell carrier and full changing-cell
   `celshort/celwide/celall/celiso` statistics;
3. the covariance/dual-residual dictionary that lets the phase N2/N4
   coefficients control the actual physical cell/residual response;
4. the two-sided physical small-mass `sqrt(log(1/λ))` response;
5. a common predictable local-BV covariation for every coordinate/scale and its
   deterministic normalized limit, including all unfinished-current residue;
6. singular nonperiodic multiplier and augmented-action transference in the
   correct raw/phase norms;
7. qerr/qjump/bracket series estimates, the augmented path-dependent Whitt
   interface and its internal tightness argument, growing-corrector
   localization, and direct terminal-$L^2$ covariance (with terminal-product UI
   only as an alternative);
8. quenched and annealed FCLT, exact covariance, and the separate moment
   assembly.

Strong path measurability is already available and is not a remaining premise.
No approximate completion percentage is assigned.

## Repository guide

- `SquareIce/`, `Carleson/` and `PicksTheorem/`: Lean source trees.
- `scripts/`: deterministic build and audit drivers.
- `tests/square_ice/`: registered signature and axiom audits.
- `results/formalization/`: current proof-scope records and verification logs.
- `results/formalization/QIP_STRATEGY.md`: native critical path.
- `results/formalization/SMWYNA2VV_INTEGRATION.md`: direct moment bounds,
  two-cell fair-phase residual gluing and finite-grid bracket evaluations;
- `results/formalization/PROOF_BLUEPRINT.md`: full mathematical argument and
  its unresolved inputs, with formulas, scale conventions and current code anchors.

Temporary member workspaces are not part of the root build. Higher-level Lean
clauses labelled E1/E3/E4/E5 or cited result names remain hypotheses until
their intended applications are formally established.

## Build and verification

Use the pinned **Lean 4.33.1** toolchain and Mathlib commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Do not upgrade either as part of a proof change or import foreign compiled
artifacts.

With the matching dependencies supplied on `LEAN_PATH`, run from the repository
root:

```sh
mkdir -p .scratch/tmp
export TMPDIR="$PWD/.scratch/tmp"
python3 scripts/build_square_ice.py --incremental
python3 scripts/verify_square_ice_additions.py --jobs 2
```

The driver checks import dependencies, elaborates the root, runs every
registered audit, and scans local Lean sources for prohibited declarations.
Use `--jobs 1` for serial audits under memory pressure. Read the actual output
and exit status; an empty or truncated log is not a successful gate.

For reused public Lean code, retain the immutable revision, source paths,
licence and toolchain evidence, then re-elaborate under the pinned environment.

## Continuous integration and manuscript

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml/badge.svg)](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml)

Every push and pull request runs the pinned Lean build and registered audits,
plus an exact-source manuscript compilation and SHA-256 verification. The
workflow definition is [`.github/workflows/checks.yml`](.github/workflows/checks.yml).
The current manuscript is [main-6](paper/main.tex), with the compiled
[PDF](paper/main.pdf) and its [proof/source review](results/formalization/PAPER_SOURCE_MAIN6.md).

## Licences

Project code is covered by [`LICENSE`](LICENSE), subject to per-file notices.
Third-party attribution is consolidated in
[`SquareIce/THIRD_PARTY_NOTICES.md`](SquareIce/THIRD_PARTY_NOTICES.md).
The separately vendored libraries retain
[`Carleson/LICENSE`](Carleson/LICENSE) and
[`PicksTheorem/JORDAN_PICK_NOTICE`](PicksTheorem/JORDAN_PICK_NOTICE), with the
licence itself at [`PicksTheorem/JORDAN_PICK_LICENSE`](PicksTheorem/JORDAN_PICK_LICENSE).


The newest canonical proof establishes restricted native bounded-component flip invariance on the common law and its coherent E3 input. It uses raw finite torus pattern exchanges and clopen bounded-box exhaustion, with no vanishing escape or winding premise. Remaining crossing-tail/radius, backward bracket and QIP gates are listed in `results/formalization/HANDOFF_CHATGPT_NEXT.md`.
