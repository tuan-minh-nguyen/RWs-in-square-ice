# Random walks in square ice — quenched invariance principle

This is a Lean 4 formalisation supporting Tuan-Minh Nguyen's *Superdiffusive
invariance principle for random walks in square ice*. The principal
mathematical target is the **quenched invariance principle `qip`**.
The paper's second-moment theorem **`thm:main` is its corollary**; it is not a
replacement target for the QIP.

## Statement of the quenched invariance principle

Let $\omega\sim\pi$ be an arrow environment sampled from the square-ice
translation-invariant zero-slope Gibbs law. Conditionally on $\omega$, let
$X=(X_t)_{t\ge0}$ be the continuous-time nearest-neighbour walk which crosses
each outgoing edge at rate one, started at the origin.

Set the deterministic normalization
$$a_T=\sqrt{T}\,\mathcal V(h_{\le\sqrt{T}})^{1/4}$$
as in the paper's equation `(qtime)`. Here $h_{\le r}$ is the component-radius
cutoff and $\mathcal V$ is its transverse energy. The principal goal is

- **Quenched:** for $\pi$-almost every $\omega$, under the quenched law
  $\mathbf P_\omega$,
$$\bigl(a_T^{-1}X_{Tt}\bigr)_{t\ge0}\ \Longrightarrow\ (B_t)_{t\ge0}
  \qquad(T\to\infty),$$
where $B$ is standard planar Brownian motion and convergence is in
$D([0,\infty),\mathbb{R}^2)$ with the Skorokhod $J_1$ topology.
- **Annealed:** the same path-convergence statement holds after sampling the
  environment from $\pi$.
- **Covariance:** additionally,
$$a_T^{-2}\mathbb E(X_TX_T^{\mathsf t})\longrightarrow I_2.$$

This is the paper's `qip`, lines 335–343 of the supplied
[`main.tex`](attachments/autoformalise-the-lean-code-rnuv/main.tex).

The exact Lean proposition is in
[`SquareIce/Probability/QuenchedJ1Statement.lean`](SquareIce/Probability/QuenchedJ1Statement.lean):

```lean
def qip (D : StationaryModel) (sbar : ℝ → ℝ) : Prop :=
  ∃ M : StandardPlanarBrownianModel,
    (∀ᵐ ω ∂D.π, QuenchedLocalJ1Convergence D sbar M ω 0) ∧
    AnnealedLocalJ1Convergence D sbar M 0 ∧
    NormalizedIdentityCovariance D sbar 0
```

`QuenchedLocalJ1Convergence` requires bounded-horizon $J_1$ convergence on
the original independent quenched law; `AnnealedLocalJ1Convergence` is the
corresponding full-path statement under the independent annealed law;
`NormalizedIdentityCovariance` gives entrywise limiting identity covariance.
The same Brownian model $M$ is used in all three parts. The implementation
uses `paperSpatialScale sbar`, which has the intended
$\sqrt T\,\mathcal V(h_{\le\sqrt T})^{1/4}$ form. The physical `sbar`
identification itself is still an open model-specific obligation.

### The corollary `thm:main`

The second-moment theorem asserts, for suitable constants,
$$C^{-1}\sqrt{\log(\lambda^{-1})}\le\lambda^2D(\lambda)
  \le C\sqrt{\log(\lambda^{-1})}$$
and eventually
$$C^{-1}t\sqrt{\log t}\le \mathbb E|X_t|^2\le Ct\sqrt{\log t}.$$
It is a **corollary of the QIP**, through the normalization/second-moment and
Tauberian arguments. Its interface is
[`SquareIce/MainMomentStatement.lean`](SquareIce/MainMomentStatement.lean).
No automatic `qip ⇒ thm:main` proof is currently claimed: product-UI or
alternative moment control and the remaining physical normalization still
have to be discharged.

## Current formalisation status

**The literal `qip` is not proved. Conditional QIP is not proved either, and
`thm:main` / `MainMomentStatement` is not proved.** The definition above is a
faithful target, not an asserted theorem. Compiling many supporting fragments
does not change that status.

### Verified integrated checkpoint: Wave 94

The full integrated Wave 94 root has passed the complete build and axiom audit:

- **960 local modules / 683 registered audits / 889 aggregate imports**;
- **1,152 artifacts** (960 ordinary OLEans plus 192 retained Carleson sidecars);
- **2,260 unique integrated probes / 13,093 permitted axiom groups**;
- **45 unique axiom-free declarations** (no new axiom-free declaration);
- only `propext`, `Classical.choice`, and `Quot.sound`, with no scanned
  placeholders or `sorryAx`.

The authoritative outputs are
[`BUILD_960.log`](results/formalization/BUILD_960.log) and
[`verification/run-960.log`](results/formalization/verification/run-960.log),
with a complete machine checkpoint in
[`verification/wave94-targeted-pass.json`](results/formalization/verification/wave94-targeted-pass.json).
The gate is incremental against verified baseline caches, not from empty.
Wave 94 integrates six accepted bounded directions and two independently
reviewed late artifacts, with the latter's coordinator mechanical source repair
and a regenerated aggregate-format wrapper explicitly recorded. Full scope is
in [`WAVE94.md`](results/formalization/WAVE94.md).

Among the verified pieces are height/arrow and six-vertex dictionaries,
finite torus laws and balanced weak clusters, finite cell operators,
cell/residual energy estimates, bounded Fourier and coarse-response
computations, component/conditional moment laws, predictable finite-grid
covariation, path-law interfaces, and bounded optional-sampling/maximum
results. Every remaining model hypothesis and statistical premise stays
explicit. A finite client, a conditional theorem or an accepted wave fragment
is not the full QIP.

Wave 94 is fully integrated at this checkpoint. The preceding rough native-
effort estimate remains approximately 40%, with a broad 30–50% range
**excluding** cited external results: it is a subjective work-package estimate,
not a measured fraction of the formal proof. Signed cancellation of the current
and unfinished correction advances diagonal covariation, but it does not put the
actual residual path, changing-cell statistics, small-mass response or
normalized QIP to zero. The later directional B/C artifacts are independently
reviewed, not retroactive accepted board solutions.

### Main outstanding native work

The decisive outstanding work includes actual changing-cell statistics;
two-sided physical small-mass logarithmic response; a continuous normalized
natural covariation, including the remaining projected-current residue;
conditional Gibbs/sign/radius packages consistent on one model; corrector
maxima and escape bounds; Aldous/maximal-path tightness and corrector removal;
and the final Whitt/FCLT and moment assembly.

The coordinated conditional target is `CitedExternalInputs → qip` from
**precisely scoped and source-audited** external mathematical results. These
cited inputs are not silently imported as Lean axioms. Their native
specializations and every paper-specific interface must still be proved.
`NguyenQ` and the physical response/bracket/statistics are internal native
work, not black-box citations. See
[`REMAINING_OBLIGATIONS.md`](results/formalization/REMAINING_OBLIGATIONS.md),
[`QIP_CONDITIONAL_TARGET.md`](results/formalization/QIP_CONDITIONAL_TARGET.md),
[`QIP_EXTERNAL_REMAINING.md`](results/formalization/QIP_EXTERNAL_REMAINING.md)
and [`DEPENDENCIES.md`](results/formalization/DEPENDENCIES.md).

## Source reuse and workflow

Before every wave, inspect the existing immutable receipts and search narrowly
for applicable public Lean proof code. Compare exact statements, hypotheses,
carriers, licences and toolchains; then adapt the smallest compatible mechanism
and re-elaborate it under this project's pinned environment. Do not import
foreign compiled artifacts or treat repository titles as proof evidence.
Negative or inapplicability findings are recorded rather than repeatedly
restarted.

Wave integration and five-wave GitHub synchronization are governed by
[`FIVE_WAVE_CADENCE.md`](results/formalization/FIVE_WAVE_CADENCE.md).
The current source reuse guide is
[`ACCELERATION_PLAYBOOK.md`](results/formalization/ACCELERATION_PLAYBOOK.md),
supported by [`PUBLIC_REUSE_RECEIPTS.md`](results/formalization/PUBLIC_REUSE_RECEIPTS.md).
Actual member-local proof workspaces are not part of the compiled root.

## Dependencies, build and audit

The toolchain is pinned to **Lean 4.33.1** (`lean-toolchain`) and Mathlib
**v4.33.1**, commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474).
Python 3 is used for the deterministic drivers.

```sh
lake update
lake exe cache get
lake build
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/verify_square_ice_additions.py
```

`lake update` resolves the pinned dependencies on a fresh checkout and
`lake exe cache get` retrieves compatible Mathlib artifacts when available.
The project scripts can also be used directly when a matching Mathlib is
already supplied on `LEAN_PATH`.

`build_square_ice.py` builds all three local source trees with import-cycle
checks. `verify_square_ice_additions.py` runs every registered axiom audit
and scans every local source for `sorry`, `admit`, `axiom`, and prohibited
unsafe declarations. Use `--jobs 1` for serial audit mode under memory
pressure. These scripts validate mathematical fragments and their assumptions;
they do not prove the QIP or its corollary.

## Licences and third-party code

Project code is covered by [`LICENSE`](LICENSE) unless a source header says
otherwise. All third-party attribution and full licence texts for recycled
code under `SquareIce/` are consolidated in the **single file**
[`SquareIce/THIRD_PARTY_NOTICES.md`](SquareIce/THIRD_PARTY_NOTICES.md).
That file also preserves the special Atlas ML-use notice and MarkovProcess
copyright footer, and carries the upstream Lattice-Probability notice.
Required copyright belongs to listed upstream authors.

New recycled code in `SquareIce/` must be recorded in that one notice file,
with exact source repository and revision, licence, toolchain, paths and
adapted scope. Do not add a new per-source licence file for each package.
Per-file source/copyright headers are retained where appropriate. Nothing
there imports a foreign OLean or licenses an unproved target.

The separately vendored geometry libraries retain their own notices at
[`Carleson/LICENSE`](Carleson/LICENSE) and
[`Vendor/JORDAN_PICK_NOTICE`](Vendor/JORDAN_PICK_NOTICE). Mathlib and its Lake
dependencies are external packages, not vendored build products.
Temporary swarm workspaces, superseded logs and generated OLean artifacts
are not required for this source release.
