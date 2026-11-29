# Paper source update: `main-5.tex`

## Authoritative source and provenance

The current tracked paper source is `paper/main.tex`, byte-identical to the
newly supplied `attachments/autoformalise-the-lean-code-rnuv/main-5.tex`.
Its title is *Superdiffusive invariance principle for random walks in square
ice*, and its compiled form is `paper/main.pdf`.

- Bytes: **251,715**; lines: **3,490**.
- SHA-256: `d463d5e3069da3b3218beb8cafdcd28d926fff2da280b761100ccfc85117b7b1`.
- Previous latest source: `main-4.tex`, SHA-256
  `d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
- The older `main.tex` is also retained, because historical formalisation
  notes cite that particular version.

The versioned attachments were **not** copied over one another.
`attachments/` is VM-local and git-ignored. The latest attachment is copied
byte-for-byte to the tracked canonical `paper/main.tex`, and `paper/main.pdf`
was regenerated from that exact file. `paper/README.md` records the standing
requirement to synchronize both files to GitHub at every later paper update.
The manuscript is the version supplied on 2026-11-29, not a claim about a
later external publication.

## Exact delta checked

A line-level comparison of `main-4.tex` with `main-5.tex` reports 444 added
and 229 deleted lines overall. Both main target labels `thm:main` and `qip`
remain, as do `cor:second.moment`, `subsec:deterministic.normalization` and
`subsec:quenched.convergence`. There are **248 common distinct labels**, nine
new labels and **no removed labels**.

After the abstract, only Sections 3 and 5 differ. Section-by-section line
comparison using exact equal-line matching gives:

| section | old/new lines | added-or-replaced | removed-or-replaced | unchanged |
|---|---:|---:|---:|---:|
| 3, Square-ice scale decomposition | 852 / 951 | 159 | 60 | 792 |
| 5, Finite-cell estimates | 321 / 437 | 299 | 183 | 138 |

These are source-difference statistics, not percentages of either proof
formalised.

### Section 3: consequences for the formalisation ledger

1. **Unchanged base geometry.** The spin/component representation, external
   circuits, K/Z crossing and quadratic arm-tail statements, radius tail,
   cutoff construction and local-reconstruction proposition are unchanged.
   Thus the current crossing-tail work still has the same literal target;
   m5/m6-style finite-volume support or first-pair reductions do not become
   tail laws under the new source.
2. **Expanded transverse-energy construction.** The augmented phase action,
   component/potential/radius equivariance, relative-spin sigma-algebra,
   `relcomm`, and the two-phase derivation of the conditional sign-moment
   identity are now written out explicitly. The definitions retain
   `h(0)=0`, the relative selected-spin products, and the distinction between
   the two checkerboard phases. Existing deterministic phase/equivariance
   modules can be reused, but their inputs and the actual coherent sign law
   must be compared with this expanded argument rather than inferred from
   label names.
3. **Local-mixing argument added.** The new text identifies the joint arrow /
   origin-colour law through Ray--Spinka ergodicity, colour-permutation
   invariance and DKKLM flip-invariant Gibbs uniqueness, with the explicit
   conclusion
   `L(omega,c(0)) = pi tensor Unif{0,1,2}`. It then develops the finite-domain
   exterior independence, scale decrement, two-iteration termination,
   exponential scale-exit estimate, finite agreement probability,
   second-colouring product law and weak-limit transfer. This is a substantive
   theorem-identification and coupling route to audit, not merely a citation
   change and not a conclusion supplied by compiling the existing abstract
   coupling framework.

The new Section 3 labels are `eq:mixing.finite.exterior`,
`eq:mixing.decrement`, `eq:mixing.two.iterations`,
`eq:mixing.scale.exit`, `eq:mixing.finite.agreement`, and
`eq:mixing.product.law`. The presence of these proofs in the manuscript does
not discharge the corresponding Ray--Spinka/DKKLM inputs or finite/infinite
volume identifications in Lean.

Immediate source-fidelity items:

- compare the native coherent relative-spin law and odd-translation transport
  with the new two-phase proof;
- recheck any old note calling the arrow/origin-colour identification an
  unjustified assertion: the new manuscript now supplies an argument, whose
  external hypotheses still need faithful finite/infinite-volume formalisation;
- instantiate neither `celmix` nor `celcoupl` from an abstract coupling or a
  deterministic client alone; retain all exploration, exterior-law,
  quantitative decrement, weak-limit and conditional-Hölder inputs.

### Section 5: consequences for the formalisation ledger

1. **Core variational statements retained.** The displayed `celk`, `celmin`,
   `celfree` and `celj` formulations are not accompanied by a new target
   matrix or a different boundary-weight convention. The rewritten `celk`
   is the expanded form of the old half-averages. The revised `celj`
   `= 1/2 P.A(U)P - p.q = nu/2 ||F-R_U||^2` agrees with the old residual
   expression and with the residual-energy route used by the finite-cell
   modules. No wholesale replacement of `CellGrid`, `FiniteCellDuality` or
   `CellVariational` is justified by this update.
2. **New explicit intermediate obligations.** `eq:cell.euler` makes the primal
   and adjoint Euler equations visible. `eq:cell.restriction.harmonicity`
   records zero-extension of Dirichlet tests and the absence of extra
   exterior-plaquette terms. `eq:cell.gradient.comparison` combines
   stationarity, `celj` and subadditivity to compare global/local corrector
   gradients with `2(g_j-g_n)`. These require meaningful finite-cell and
   stationarity proofs, not renamed hypotheses.
3. **More explicit `celdec` mechanism and constants.** The contraction theorem
   retains its main `celdecay` shape and its finite `H_n`, `M_n` premises.
   The exposition now specifies the `8*C_0*(g_j-g_n) + 4*epsilon^2*|p|^2`
   `celfm` bound, detailed cutoff/product-rule calculations, the boundary
   error coefficients, the level telescoping, and the localization/absorption
   step. These are additional algebra and analysis inputs to check, not a
   proof that `celdec` or any changing-cutoff theorem has been formalised.
4. **Sharper perturbation exposition.** In the constant-height / small-height
   comparison the operator estimate is now explicitly `2*delta`, with the
   perturbation factor `1+2*delta/nu`. This is compatible with the concrete
   grid perturbation development; any source-specific statement should record
   that constant rather than hide it behind a new assumption.

The new Section 5 labels are `eq:cell.euler`,
`eq:cell.restriction.harmonicity`, and `eq:cell.gradient.comparison`.
Existing verified finite-cell fragments stay verified under their own
hypotheses. They are not promoted to the newly detailed contraction argument,
to `celshort/celwide/celall/celiso`, to a small-mass response, or to QIP.

## Current source-affecting work order

Reconcile the coherent relative-sign/phase package and local-mixing gap ledger
against Section 3, and compare the finite-cell Euler/restriction/gluing
interfaces against Section 5 before extending them. The literal quadratic
arm-tail and `celdecay` targets are unchanged. `qip`, `thm:main`,
`MainMomentStatement`, the common crossing/radius realization, actual local
mixing on the intended law, changing-cell statistics and the physical
small-mass response remain unproved in the Lean development.

## Checks performed

The new and old attachments were hashed, complete section boundaries and
labels were compared, and the changed Section 3/5 bodies were read against
the existing finite-cell and mixing/native-geometry notes. This is a source
update and targeted fidelity audit, not a re-proof of every cited external
theorem or a root Lean verification run. The Gate A verification underway in
parallel concerns backward residual/bracket comparison, not the new paper
inputs.

The exact new source was compiled independently with `latexmk -pdf
-interaction=nonstopmode -halt-on-error`. For the GitHub synchronization,
`attachments/.../main-5.tex` was copied byte-for-byte to `paper/main.tex` and
verified with `cmp`; the PDF was then rebuilt from the tracked file. It is
`paper/main.pdf`, **62 pages** and 667,591 bytes, SHA-256
`f6f56926d43b9ec0dbf605b8197b91124ecdae5724cc26e4663cf78ded3808df`.
The tracked source hash after compilation is unchanged and the LaTeX log
contains no LaTeX/package warning or fatal-error line. Compilation is a
syntax/reference sanity check, not a validation of the mathematics.
