# Random walks in square ice — Lean formalisation

This project formalises parts of Tuan-Minh Nguyen's *Superdiffusive invariance
principle for random walks in square ice*. The main theorem is `qip`; `thm:main` is its second-moment consequence
through the moment and Tauberian arguments.

## Main theorem: quenched invariance principle (`qip`)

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

### Its second-moment consequence: `thm:main`

For suitable positive constants, sufficiently small positive $\lambda$ and all
sufficiently large $t$, the associated moment target is
$$C^{-1}\sqrt{\log(\lambda^{-1})}\le \lambda^2D(\lambda)
  \le C\sqrt{\log(\lambda^{-1})},$$
and
$$C^{-1}t\sqrt{\log t}\le \mathbb E|X_t|^2\le Ct\sqrt{\log t}.$$

It is a consequence of QIP through the same normalization and the moment and
Tauberian arguments, not an independent replacement for QIP. It also needs
terminal-product uniform integrability or a separate moment argument. The
walk and moment source is [`main.tex`](attachments/autoformalise-the-lean-code-rnuv/main.tex).
The moment interface is [`MainMomentStatement.lean`](SquareIce/MainMomentStatement.lean).

**`qip`, full O1, `MainMomentStatement` and `thm:main` are not proved.**
Conditional QIP is also unproved. The physical cutoff/scale identification,
integral and probability arguments are separate native obligations; defining
the target is not proving it.

## Latest verified checkpoint

The current source checkpoint has:

- **1,299 local Lean modules and 848 registered audits**;
- only `propext`, `Classical.choice` and `Quot.sound` in the audited
  declarations, including **21,890 permitted axiom groups** and **348
  axiom-free declarations**.

The root build is `BUILD_1299_dependency_aware.log`, and the complete audit log
is `verification/run-1299.log`, both under `results/formalization/`. These are
cache-assisted full checks, not from-empty rebuilds. Passing them does not
prove the intended plane model or any theorem retained as a hypothesis.

The detailed scope record is
[`SMWYISXFI_INTEGRATION.md`](results/formalization/SMWYISXFI_INTEGRATION.md).
Selected verified developments are:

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

The detailed, checked work order is
[`REMAINING_OBLIGATIONS.md`](results/formalization/REMAINING_OBLIGATIONS.md).
The largest gaps are:

1. the intended full-sequence E1 model and simultaneous DLR sign, positive-
   sector, radius/circuit and changing-field laws on that model;
2. a genuine AE/local mean-cell carrier and full changing-cell
   `celshort/celwide/celall/celiso` statistics;
3. the covariance/dual-residual dictionary that lets the phase N2/N4
   coefficients control the actual physical cell/residual response;
4. the two-sided physical small-mass `sqrt(log(1/λ))` response;
5. a common predictable local-BV covariation for every coordinate/scale and its
   deterministic normalized limit, including all unfinished-current residue;
6. singular nonperiodic multiplier and augmented-action transference in the
   correct raw/phase norms;
7. qerr/qjump/bracket series estimates, terminal UI, normalized Aldous bounds,
   growing-corrector localization and J1 tightness;
8. quenched and annealed FCLT, exact covariance, and the separate moment
   assembly.

Strong path measurability is already available and is not a remaining premise.
No approximate completion percentage is assigned.

## Repository guide

- `SquareIce/`, `Carleson/` and `JordanPick/`: Lean source trees.
- `scripts/`: deterministic build and audit drivers.
- `tests/square_ice/`: registered signature and axiom audits.
- `results/formalization/`: current proof-scope records and verification logs.
- `results/formalization/QIP_STRATEGY.md`: native critical path.
- `results/formalization/SMWYISXFI_INTEGRATION.md`: native cumulative-phase
  obstruction, four-torus sign sectors, changing-cell covariance transport and
  conditional common predictable covariation; exact limits and open inputs.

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

## Licences

Project code is covered by [`LICENSE`](LICENSE), subject to per-file notices.
Third-party attribution is consolidated in
[`SquareIce/THIRD_PARTY_NOTICES.md`](SquareIce/THIRD_PARTY_NOTICES.md).
The separately vendored libraries retain
[`Carleson/LICENSE`](Carleson/LICENSE) and
[`Vendor/JORDAN_PICK_NOTICE`](Vendor/JORDAN_PICK_NOTICE).
