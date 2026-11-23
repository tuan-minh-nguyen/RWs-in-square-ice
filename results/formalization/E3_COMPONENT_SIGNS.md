# E3: actual agreement components, local flips, and finite conditional sign laws

## Status and scope

This package proves the deterministic and finite-probability part of track E3
for the **actual normalized square-ice height and arrow configuration**. It does
not prove `thm:main`, the full-plane boundedness assertion, or the full-plane
zero-slope measure. No theorem below is conditional on a `StationaryModel` with
an arbitrary measure, and no desired sign law is a structure field.

The source has no `sorry`, `admit`, or custom axiom. `verification.out` records
`#print axioms` for the main declarations: only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound` occur.

## What is proved

### 1. Actual agreement geometry (`AgreementComponents.lean`)

* `Xi h` is the agreement-edge set determined by `evenSpin h` on diagonal
  selected faces. It is symmetric and is exactly the local height predicate in
  the paper through the existing `evenSpin_eq_iff_height_eq`.
* `OddOpenStep h` is the dual diagonal step between odd faces across a square
  whose selected spins differ. `complementComponent h seed` is its
  equivalence-connected component, not an arbitrary set `C`.
* `oddSpin_eq_of_openSquare` and
  `oddSpin_eq_on_complementComponent` show, using the actual `spin_height`
  identity, that opposite spins are constant on each such component.
* `closed_complementComponentForm` proves closedness of the actual component
  one-form. At each unit square its curl vanishes because unequal selected
  spins force equal membership in a complementary component. No
  `FlipRealization` is assumed.

No claim is made that the Lean development formalizes the Euclidean topology
of `R² \\ Xi`; the complementary components are the dual odd-face graph used by
the spin construction.

### 2. Bounded component potentials and exact flips (`ComponentFlip.lean`)

For a **finite actual component** `C = complementComponent h seed`, the code
constructs the finitely supported primitive `componentPotential h seed hC`
using the repository's explicit exterior paths. It then proves the new parity
identity

```
(componentPotential h seed hC z : ZMod 2) = if z ∈ C then 1 else 0.
```

The proof needs no assumed component values: crossing an edge toggles the sum
of potential parity and the component marker exactly on `C`; connectivity of
the face lattice and the exterior anchor fix the constant.

With `τ = oddSpin h seed`, the normalized flip is literally

```
componentFlip h seed hC z
  = h z - 2 * τ * (componentPotential h seed hC z - componentPotential h seed hC 0).
```

The main deterministic theorems state that it:

* is normalized and one-Lipschitz (`componentFlip_zero`,
  `componentFlip_oneLipschitz`);
* preserves every selected spin (`evenSpin_componentFlip`);
* reverses every opposite spin on `C` and fixes every opposite spin outside
  `C` (`oddSpin_componentFlip_of_mem`, `..._of_not_mem`);
* preserves `Xi` and the selected component and its potential, and is involutive
  (`Xi_componentFlip`, `complementComponent_componentFlip`,
  `componentPotential_componentFlip`, `componentFlip_componentFlip`);
* gives the repository's existing `FlipRealization` by proof
  (`flipRealization_complementComponent`), instead of supplying that realization
  as a hypothesis.

Finiteness `hC` is the genuine boundedness input; it is never proved by
assumption elsewhere in the package.

### 3. Actual arrow environments (`EnvironmentFlip.lean`)

`environmentComponentFlip` transports the flip through the existing exact
height/environment equivalence, so it returns an `Environment` satisfying the
ice rule. The code proves its normalized-height formula and involutivity.
`environmentComponentFlip_eq_of_outside` proves that both arrow coordinates
are unchanged at every arrow vertex whose three defining height faces lie
outside the explicit potential box.

### 4. Finite conditional independent Rademacher law

`FiniteSignAction.lean` is a counting lemma, not a probability assumption.
Given permutations which flip exactly their corresponding Boolean coordinate,
the explicit `flipBetween` permutation identifies any two complete sign fibers.
Consequently, for every sign vector `s`,

```
card Ω = 2^card ι * card {h : Ω // sign h = s},
```

and, for nonempty finite `Ω`, the uniform probability of each complete sign
vector is `2^(-card ι)`. Every target vector is explicitly reached by a finite
list of coordinate flips.

`ComponentSignLaw.lean` instantiates those permutations with the actual
`componentFlip`. A `HeightEnsemble` contains only the finite normalized heights,
odd marked seeds, boundedness of the chosen components, separation of the
marked components, and closure under the constructed flips. It contains **no
independence, symmetry, centering, or moment field**. Conditioning filters the
ensemble by the complete selected-spin field, a condition preserved by the
proved flips. The resulting theorems are
`conditional_sign_fiber_card`, `conditional_sign_realization`, and
`conditional_expect_sign_fiber`.

This is the exact finite DLO/uniform-counting mechanism. It does not assert
that a generic torus arrow space satisfies that mechanism.

### 5. A nonempty exact model instance (`ZeroEvenModel.lean`)

The model has zero height on even faces and `±1` on odd faces. All selected
spins are plus, so every complementary component is a singleton. The file
proves that geometry and identifies the singleton potential explicitly. It then
checks that the actual `componentFlip` toggles the Boolean odd sign. The result
`zeroEvenEnsemble` is a nonempty, nontrivial, two-state instance of all ensemble
obligations; `zeroEven_conditional_sign_law` computes conditional probability
`1/2` for either sign. This is a model validation of the construction, not a
replacement for full-plane square ice.

## Precise remaining full-plane subproblems

The following are not hidden in structures and are not proved here.

1. **Full-plane component boundedness.** Existing `hC` hypotheses require the
   same assertion whose almost-sure version comes from DKKLM. This is a
   percolation/circuit theorem, not a local algebraic consequence.
2. **The actual finite-volume spin measures and their flip-closed fibers.**
   One must construct the DKKLM spin measures, identify their arrow law with the
   required square-ice boundary conditions, and prove that the appropriate
   bounded-component fibers are flip-closed. A generic finite `HeightEnsemble`
   does not by itself provide that identification.
3. **Torus winding and the honest infinite-volume transfer.** In particular,
   the conditional flip property cannot simply be asserted on the existing
   uniform torus arrow space; the source explicitly notes winding conditions
   and recovers the property on the cylinder limit. The full-plane result also
   requires finite-dimensional convergence and the arrow-marginal
   identification, followed by reanchoring and multiplication by the selected
   external-boundary sign.
4. **Continuous planar/topological inputs and later E4 work.** External
   circuits, fills, nesting, and the relation between the dual graph used here
   and components of `R² \\ Xi` remain separate from the local flip/counting
   proof.

### Primary-source basis and version/license details

H. Duminil-Copin, K. K. Kozlowski, P. Lammers and I. Manolescu,
*Gaussian free field convergence of the six-vertex model with
`-1 ≤ Δ ≤ -1/2`*, [arXiv:2603.06268v1](https://arxiv.org/abs/2603.06268v1),
submitted 6 March 2026, 132 pages. The abstract page labels the license
“arXiv.org non-exclusive license to distribute”. No code was copied; the source
was used only to check the mathematical statements.

The checked source statements are:

* [Lemma 14.7 (Flip symmetry)](https://arxiv.org/html/2603.06268v1#S14.counterEnvDefault7):
  conditional fair flips on bounded finite-domain components;
* [Theorem 17.1 (Full-plane limit)](https://arxiv.org/html/2603.06268v1#S17.counterEnvDefault1):
  finite-dimensional full-plane convergence, property (i) no unbounded
  components, and property (ii) conditional spin flips;
* [Definition 18.1 and Remark 18.3](https://arxiv.org/html/2603.06268v1#S18.SS1):
  the torus winding restriction `E₈` and its effect on the square-ice law;
* [Lemma 18.7 (Torus limits)](https://arxiv.org/html/2603.06268v1#S18.counterEnvDefault7):
  torus/cylinder/full-plane limits and arrow identification, with the explicit
  observation that conditional spin flip fails on the torus due to `E₈` and is
  recovered in the cylinder limit.

These citations explain what remains; they are not invoked as Lean theorems.

## Files and verification

Dependency order:

```
AgreementComponents.lean
ComponentFlip.lean
EnvironmentFlip.lean
FiniteSignAction.lean
ComponentSignLaw.lean
ZeroEvenModel.lean
E3Audit.lean
```

Run `./verify.sh` from this directory. The script rebuilds every module in
order and runs `#print axioms` on the principal results. It uses the repository's
existing built `SquareIce` modules read-only, writes only within this member
directory, and fails on a missing build or `sorryAx` in the audit output.
`verification.out` is the successful audit transcript.
