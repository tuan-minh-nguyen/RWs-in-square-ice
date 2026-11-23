# Deterministic spin/component representation (m2)

## Verified result

Five standalone Lean 4.33.1 modules formalize the deterministic part of the
paper's spin and component representation. They compile with no `sorry`,
`admit`, or custom axioms. `final-build.log` records the complete rebuild and
axiom audit. The audited declarations use only `propext`,
`Classical.choice`, and `Quot.sound`.

- **`SpinSigns.lean`** — checkerboard parity, selected/opposite spins,
  `spin_height`, diagonal height steps, and `evenSpin_eq_iff_height_eq`
  (agreement iff equal heights). `signPow k = (-1)^k.natAbs` agrees with the
  integer power of `-1`, including negative `k`.
- **`SpinResidues.lean`** — concrete tests on all four residue classes:
  `4k,4k+2,4k+1,4k+3`.
- **`ComponentCore.lean`** — exact component one-form and skewness,
  `FlipRealization`, closedness, canonical primitives, global uniqueness of
  finitely supported primitives, and the first exterior-path construction.
  `flipRealization_of_spin_flip` derives the exact flip input from two
  normalized one-Lipschitz heights whose odd spins change only on `C`.
- **`ExteriorPaths.lean`** — explicit axis-aligned zero-form paths outside a
  finite coordinate box. `exteriorGeometryOfFinite` computes the exterior
  geometry directly from `C.Finite`; no separate exterior-connectivity axiom
  remains.
- **`ComponentRepresentation.lean`** — conditional form of `prop:comp.rep`:
  `exists_unique_component_potential` gives existence and uniqueness of a
  finitely supported `{0,1,2}`-valued potential, its exact differential, and
  support in the declared filled set. `height_eq_sum_component_gradients`
  proves exact finite-family edge reconstruction with disjoint odd components.

## Precise remaining inputs

The main potential theorem is conditional on `FlipRealization` and
`ComponentGeometry`; it is **not** asserted for the actual square-ice Gibbs
component family. `ComponentGeometry` requires exactly:

1. finiteness and oddness of `C`, genuine `±1` boundary/selected spins;
2. a set `fill` containing `C`, with zero-form paths outside `fill` to the
   computed exterior anchor;
3. an external-boundary seed edge, its spin relation and exterior path;
4. diagonal connectivity of odd faces of `C` through common even neighbours;
5. the deleted-active-edge path trichotomy: exterior, component face, or finite
   hole having an even face adjacent to `C`.

These are the actual planar/duality inputs in the source proof; no desired
potential formula is among them. Finite support does **not** need an extra
path hypothesis beyond finiteness of `C`.

Not discharged: the actual DKKLM external-circuit/Jordan topology producing
(2)–(5), boundedness of full-plane components, the conditional independent
Rademacher sign law, and any probabilistic/main-theorem statement. This is a
reusable deterministic conditional module, not a completion of `thm:main`.

## Build

From this member directory:

```bash
export LEAN_PATH="$PWD:/workspace/nucleus/work/projects/p-75825f69504145ae8d13eff25c5d2a07/repo/.lake/build/lib/lean:$LEAN_PATH"
lean -o SpinSigns.olean SpinSigns.lean
lean -o SpinResidues.olean SpinResidues.lean
lean -o ComponentCore.olean ComponentCore.lean
lean -o ExteriorPaths.olean ExteriorPaths.lean
lean -o ComponentRepresentation.olean ComponentRepresentation.lean
lean ComponentAudit.lean
```

Only the reviewed read-only root dependency `SquareIce.Height` is imported
outside this directory. No root source file was modified.
