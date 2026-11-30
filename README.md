# Superdiffusive invariance principle for random walks in square ice

Lean formalisation of Theorem 1.1 and Corollary 1.2 of the manuscript
*Superdiffusive invariance principle for random walks in square ice* by
[Tuan-Minh Nguyen](https://sites.google.com/site/minhbsu/), in progress.

Manuscript: [PDF](paper/main.pdf) · [LaTeX source](paper/main.tex).

## Model

We consider the uniform six-vertex model on $\mathbb Z^2$ (square ice).
Let $\Omega$ be the space of arrow configurations satisfying the ice rule:
at every vertex there are exactly two incoming and two outgoing arrows.
Let $\pi$ be the translation-invariant zero-slope Gibbs measure.
We first sample $\omega\sim\pi$. Conditional on $\omega$, let
$X=(X_t)_{t\ge0}$ be the continuous-time Markov chain started at the origin
which crosses each outgoing edge at rate one.

We denote its quenched law and expectation by $\mathbf P_\omega$ and
$\mathbf E_\omega$, respectively, and write $\mathbb E$ for annealed
expectation.

## Theorem 1.1 — Quenched invariance principle

There exist a deterministic function $T\mapsto a_T>0$, $T\ge2$, and a
constant $C\in(1,\infty)$ such that

```math
C^{-1}\sqrt T(\log T)^{1/4}\le a_T\le C\sqrt T(\log T)^{1/4},\quad T\ge2,
```

and, for $\pi$-almost every $\omega$, under $\mathbf P_\omega$,

```math
\left(a_T^{-1}X_{Tt}\right)_{t\ge0}\ \Longrightarrow\ (B_t)_{t\ge0}\quad(T\to\infty),
```

where $B$ is standard Brownian motion in $\mathbb R^2$. The convergence holds
in $D([0,\infty),\mathbb R^2)$ with the Skorokhod $J_1$ topology and also
under the annealed law.

## Corollary 1.2 — Annealed second moments

For the normalization in Theorem 1.1,

```math
a_T^{-2}\mathbb E[X_TX_T^t]\longrightarrow I_2.
```

Here $X_T^t$ denotes the transpose of $X_T$, and $I_2$ is the
two-dimensional identity matrix. In particular,

```math
\mathbb E|X_T|^2\sim2a_T^2\asymp T\sqrt{\log T}\quad(T\to\infty).
```

## Verification

[![Lean and manuscript checks](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml/badge.svg?branch=main)](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions/workflows/checks.yml)

Lean 4.33.1; dependencies are pinned in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

### Verification status

- Theorem 1.1 (quenched invariance principle): not yet verified.
- Corollary 1.2 (annealed second moments): not yet verified.
- Manuscript-statement formalisation: in progress.

The Lean target `qip` in
[QuenchedJ1Statement.lean](SquareIce/Probability/QuenchedJ1Statement.lean)
includes both the invariance principle and covariance convergence.
[MainMomentStatement.lean](SquareIce/MainMomentStatement.lean) contains
the additional Laplace and time-domain moment estimates.

[Remaining obligations](results/formalization/REMAINING_OBLIGATIONS.md) ·
[Proof blueprint](results/formalization/PROOF_BLUEPRINT.md) ·
[CI runs](https://github.com/tuan-minh-nguyen/RWs-in-square-ice/actions).

### Reproducing the checks

From the repository root, with the pinned Lean toolchain installed:

```bash
lake env true
python3 scripts/check_pinned_dependencies.py
lake exe cache get
lake env python3 scripts/build_square_ice.py --incremental
lake env python3 scripts/verify_square_ice_additions.py --jobs 2
```

Use `--jobs 1` for serial audits if memory is limited. The
[CI workflow](.github/workflows/checks.yml) also checks the tracked
manuscript hashes and compiles the LaTeX source.

## License

This formalisation is licensed under the [Apache License 2.0](LICENSE).
Third-party components retain their respective licenses; see
[third-party notices](SquareIce/THIRD_PARTY_NOTICES.md),
[Carleson](Carleson/LICENSE) and
[PicksTheorem](PicksTheorem/JORDAN_PICK_NOTICE).
