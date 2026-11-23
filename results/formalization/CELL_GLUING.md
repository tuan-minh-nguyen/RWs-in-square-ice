# Exact discrete cell gluing (direction 3)

`CellGluing.lean` is a standalone Mathlib-only Lean 4.33.1 module. It
contains no `sorry`, `admit`, or custom axioms.

Build/check from this directory:

```bash
lean CellGluing.lean
lean -o CellGluing.olean CellGluing.lean
LEAN_PATH=".:$LEAN_PATH" lean Audit.lean
```

The last command prints the axiom dependencies of the main results; the
recorded output is in `audit.out`. All eight audited declarations use only
`propext`, `Classical.choice`, and `Quot.sound`.

## What is proved

- `EdgePartition` packages positive finite cell/global weights, cell volumes,
  `∑Q |Q| = |U|`, and the exact cover `∑Q w_Q(e) = w_U(e)`.
- `coeff Q e = w_Q(e)/w_U(e)` and `mass Q = |Q|/|U|`. In particular, the
  area factor is **not** in the pointwise glue coefficient.
- `localDot`, `globalDot`, `localSq`, and `globalSq` are explicit normalized
  finite weighted sums. `globalDot_glue` proves the restriction identity with
  every normalization factor; `gluing_variance` is the exact shared-edge
  variance identity.
- `localOrth` and `globalOrth` are real submodules defined by these finite
  weighted pairings. `glue_mem_globalOrth` proves solenoidality of the glued
  flux. The weighted zero-mean consequence is proved separately from an affine
  constant test.
- `discreteGradient` is the finite oriented vertex difference. The
  zero-extended potential is the sum of the local zero extensions.
  `glue_zeroBoundaryGradient` and `glue_potentialField` establish exact
  potential gluing. The vertex-support version derives the needed conditions
  from interior predicates, including zero at both endpoints of shared edges.
- `gluedCompetitor` proves global variational admissibility of the explicitly
  constructed potential and flux.
- `glue_residual_of_pairing` and `glue_residual_of_faces` prove residual
  averaging. The face version includes the exact `-2/|U|`, `-2/|Q|`, and
  `mass * localDot` cancellation. `face_decompose_of_unique` handles the
  common case in which each plaquette has one owner.
- `globalEuler_of_line_min` derives the Euler pairing from the global cell
  minimum along the line to the glued competitor.
- `celstr_of_cellMin`, `globalEnergy_le_local_of_cellMin`, and the integrated
  `celstr_discrete` prove the exact residual energy gap and coarse/fine energy
  order. Local minimality is not needed for the algebraic gap; it is needed
  only later to identify local energies with the coarse matrices.

## Exact remaining geometric interface

This is not a claim that every aligned rectangular-grid theorem in the paper
has been formalized. `celstr_discrete` requires the local/global face-pairing
identity `hpair`, the concrete endpoint conditions (or their equivalent
vertex-support formulation), and the restriction of global potential tests to
local potential tests. These are explicit hypotheses, not assertions proved
by this module.

An adapter from the rectangular `(celk)` implementation must discharge the
face-pairing identity, and the partition construction must establish the
weight-cover and volume-cover fields. Direction (1)'s `CellGrid.lean` works on
separate finite edge types per rectangle, so integration also needs the usual
embeddings of local fields into the containing global edge type.

The energy order gives `A(U) ≤ ∑Q (|Q|/|U|) A(Q)` only after the local/global
energies are identified with the `(celmin)` minimizers and their coarse
matrices. That minimizer/matrix identification belongs to the duality layer;
it is not silently assumed here. No `celpert`, probabilistic contraction,
homogenization, or `thm:main` conclusion is claimed.
