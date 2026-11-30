# Main-6 synchronization and proof review

## Source and build

The supplied `attachments/autoformalise-the-lean-code-rnuv/main-6.tex` replaces
`main-5.tex` as the canonical tracked manuscript. It is copied byte-for-byte to
`paper/main.tex`. The PDF is generated from that exact source by `latexmk -pdf
-interaction=nonstopmode -halt-on-error`.

- Source: 292,865 bytes, SHA-256
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
- PDF: 735,357 bytes, **75 pages**, SHA-256
  `e1d64963bae12b641472e4c8f27515cf70fc4d05b1260642b26afcff2d25b6e9`.
- No undefined references, duplicate labels, errors or emergency stops;
  one 1.82 pt overfull paragraph at source lines 1397--1399.
- Previous PDF: 62 pages. New PDF: 75 pages.

## Section 4: massive response and multiplier estimates

Main-6 replaces the earlier high-level resolvent sketch with an explicit
Lax--Milgram formulation on $\mathcal L_m=mI+\mathbf D^*\mathbf D$. Truncated
streams have uniformly bounded skew operators before the height grows with the
cutoff. The full stream is obtained from `stationary.skew.local.form` by
dominated convergence and preserves skew adjointness and the corrector energy.

`prop:exact.massive.resolvent.bridge` now gives
$\Delta_{2\lambda}(h;\xi)=2\langle\Phi_\xi,(\lambda-\mathcal G)^{-1}
\Phi_\xi\rangle$, hence $\lambda^2D(\lambda)=2+\sum_i\Delta_{2\lambda}(h;e_i)$.
This is an exact operator identification whose only geometric input is the
stationary stream. `prop:massive.resp` uses the symmetric form
$\mathcal L_m+\mathscr B_\psi^*\mathcal L_m^{-1}\mathscr B_\psi$ for
$0\le\Delta_m\le\|\mathcal L_m^{-1/2}F_{\psi,\xi}\|_2^2$ and a variational
supremum. Rather than relying on a blanket `weighted Lagrange` norm comparison,
`lem:2flx` and `lem:mult` supply explicit $L^4$ skew bounds and uniform $L^p$
multiplier bounds. The discrete Mikhlin step, transference, heat-kernel term
and derivative commutation are stated explicitly; those analytic inputs remain
external to Lean and are not discharged by the paper.

## Section 6: comparison of cutoffs

The text now gives detailed proofs for `celshort`, `celwide`, `celall`,
`celmass2`, `qheight`, `qrate`, `qanalytic`, the local-energy fields and
occupation estimates. The long-radius argument separates
`lem:celwide.variance`, `lem:celwide.scalar`, and `lem:celwide.correctors`,
with an explicitly normalized matrix-valued mean cell matrix. The comparison
then identifies transverse energy and height variance, and uses complex
analytic dependence of the symmetric coefficient to return to the original
rate.

This is substantially more specific than `main-5`: matrix normalization and
Schur-corrector defects must remain explicit. No constant scalar $A_{qq}$,
isotropic child matrix or exact per-cell gauge fixing should be inferred for
the Lean model. Current formalisation documents should recheck the new labels
rather than treating `main-5` as the current specification.

## Formalisation implications and limits

The supplied revision genuinely gives more detailed mathematical steps for the
remaining response/cell work; it does not by itself kernel-check them. Useful
new targets include the exact massive resolvent bridge, bounded skew operator,
uniform multiplier estimates, transverse-energy comparison, matrix inverse
duality and analytic continuation. Existing finite-cell, corrector, bracket,
clock and J1 infrastructure still needs assembly and statement audits against
these formulas. `qip`, `thm:main`, RSW-type DKKLM estimates and the actual
physical/circuit/protective bounds remain outside this source update.

## CI and provenance

The GitHub workflow `.github/workflows/checks.yml` independently builds with
Lean 4.33.1, runs the registered batched audits, checks the committed
source/PDF hashes above, then compiles the exact `paper/main.tex` into a scratch
directory and verifies its page count. Recompilation changes the PDF trailer
date, so a freshly generated PDF is not expected to be byte-identical to the
tracked artifact. Older `main-5` documents remain provenance, not the latest
manuscript. Supporting generation/logs are retained in `.scratch/paper-main6/`.
