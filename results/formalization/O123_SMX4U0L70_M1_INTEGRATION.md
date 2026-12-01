# O3CellMixingAverage repair (smx4u0l70/m1)

## Scoped result

Accepted and integrated three files:

- `SquareIce/Analysis/O3CellMixingAverage.lean`;
- `tests/square_ice/O3CellMixingAverageAudit.lean`, replacing but reusing the
  existing registered audit entry;
- `SquareIce/Analysis/O3CellMixingAverageSignatureClient.lean`, imported by
  the umbrella and pinning all four original theorem statements.

This is a bounded finite-grid proof repair, not a solution of the physical
square-ice covariance problem, changing-cell estimate, or O3 as a whole.

## Mathematical checks

All four theorem statements and `nearbyCells` are preserved. The finite grid
embedding now reduces explicitly to interval inequalities and retains truncated
boundary effects. The cell-count bound remains `(2*d+1)^2`.

The pair-integrable square expansion uses the current finite-sum integration
lemmas. Its local pointwise covariance estimate still adds a nonnegative `B`,
even when a covariance is negative. Per row, with `K = N²`,
`∑l Ckl ≤ A*(2*d+1)^2+B*K`; the outer sum of these row bounds uses an explicitly
parenthesized body, and the nonnegative `(K⁻¹)^2` multiplier gives the exact
original `A*((2*d+1)/N)^2+B` conclusion. No `B*N`/`B/N` normalization error or
lost cardinal factor was allowed through.

The scale lemma proves the nonnegative squaring and inverse transformations
explicitly. Its far term uses positive `d` and real powers to obtain
`(T/d)^p ≤ (T/N)^(p/2)`; the original final constant `26` remains intact.
No independent-sample, Gaussian/free-fermion or conditional-sign-independence
substitute was used.

## Verification

Coordinator reran `reproduce.sh coordinator-review-1`, exit 0, on exact base
d7622cd. Source, strengthened registered audit and all four literal examples
passed warning-fatal checks, with no canonical-input/status modification.
The installed three files were then freshly compiled too.

The audit checks exactly 20 declarations, including five source declarations
and fifteen generated proof/simp/equation declarations, with empty canonical
private inventory. All have individual axiom checks using only `propext`,
`Classical.choice` and `Quot.sound`. Compiler-index-only `nearbyCells._lam_0`
and its boxed index are separately reported without being counted as
axiom-free declarations. Stripped scans reject proof placeholders, added
axioms, native shortcuts and warning-suppression options.

Full HLFET/registry and physical instantiation remain outstanding. There is no
physical covariance bound, checkerboard phase average/celav realization,
changing-cell recurrence, `qip`, `MainMomentStatement` or `thm:main` conclusion
asserted by this repair. The unrelated dirty root and O4–O6 were untouched.
Coordinator fetched main before integration:
`40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
