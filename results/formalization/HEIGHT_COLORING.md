# Track D audit and height/coloring formalization

## Upstream source obstruction

Audit object: public `openai/math` commit
`4eaee87548250b2682affda7d05d947c05554bae`.

The requested balanced-six-vertex/GFF preprint directory is
`preprints/The-Gaussian-free-field-limit-of-the-balanced-six-vertex-model-with-variance-multiplier-1-over-arcsin-c-over-2-September-23-2026/`.
Its complete tracked tree has **15 files: 12 TeX, 1 BibTeX, 1 Markdown, 1 PDF,
and 0 Lean files**. The entire `preprints/` tree has 0 `.lean` files.
`lean/OAI.lean` and `lean/formalization.yaml` contain no balanced-six-vertex,
six-vertex, square-ice, or Gaussian-free-field entry. Searching those terms in
local Lean sources finds only an unrelated Ramsey-theory comment in
`OAI/Combinatorics/Ramsey/CycleClique/Construction/TriangleFacts.lean:8` and no
relevant source path or declaration.

Consequently, at this commit there is no executable upstream formalization of
the named theorem whose declarations, compilation, proofs, or `sorry`s could be
certified. Its TeX/PDF proof is not treated as a Lean proof or as a logical
hypothesis in the code here. Run `./audit_upstream.sh` to reproduce the audit;
`upstream-audit.txt` records its output. No upstream code was ported, so there
is no ported-license notice to retain.

## Independent proved replacement

`HeightColoring.lean` independently formalizes the deterministic height /
proper-3-coloring correspondence stated in the square-ice paper, on the full
infinite lattice `ℤ × ℤ`. It contains no external analytic or probabilistic
hypotheses.

Principal results, all in namespace `SquareIce`:

- `isHeight_iff_adjacent`: east/north unit increments are equivalent to unit
  absolute increments over every undirected nearest-neighbor edge.
- `isProperColoring_iff_adjacent`: the analogous equivalence for proper colors.
- `colorIncrement_plaquette`: signed representatives in `{-1,1}` close around
  every properly colored square (a finite kernel-checked calculation).
- `lift_east_coord`, `lift_north_coord`: exact increments of the explicit
  two-axis integral. The east identity is proved in both coordinate directions
  from the plaquette identity; this is the path-consistency argument.
- `lift_isHeight`, `lift_color`: the explicit lift is a height and reduces to
  the given coloring modulo 3.
- `height_isProperColoring`: every height reduces to a proper coloring modulo 3.
- `height_ext_of_mod_three`: two heights with equal color at every vertex and
  equal value at the origin are equal.
- `existsUnique_height_of_properColoring`: for every proper coloring `c`, base
  integer `h₀`, and proof `(h₀ : ZMod 3) = c 0`, there is a unique height equal
  to `h₀` at the origin and reducing to `c`.
- `existsUnique_zero_height_of_properColoring`: the exact zero-based version
  used in the paper when `c 0 = 0`.

The construction uses no choice operation. It defines an integer primitive,
integrates horizontally on the axis and then vertically, and proves invariance
under interchange of the two increments using only the four-edge plaquette
calculation.

## Verification and axiom ledger

Tested with `Lean 4.33.1` and the installed Mathlib:

```bash
lean HeightColoring.lean
lean -o HeightColoring.olean HeightColoring.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean Verification.lean
./audit_upstream.sh
```

The clean source build produces no diagnostics. `Verification.lean` imports
the compiled module and checks a concrete diagonal-height example,
`lift_standardColor`. It also prints axioms for the principal declarations.
Every printed declaration, including the final existence-uniqueness theorems,
depends only on:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `sorryAx`, or
project-specific axiom in the deliverable. No unproved analytic interface is
used.

## Remaining gaps

This does **not** formalize the balanced-six-vertex/GFF theorem, the square-ice
component spin representation, circuit or arm estimates, height variance,
resolvent analysis, or `thm:main`. It does not supply the probabilistic inputs
cited from Duminil-Copin–Kozlowski–Lammers–Manolescu or Ray–Spinka. It proves
only the deterministic infinite-grid height/proper-coloring correspondence,
with a route to the arrow/ice-rule model still to be written. The upstream
repository supplies no Lean implementation that closes those gaps.
