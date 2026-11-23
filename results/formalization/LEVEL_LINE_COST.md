# DKKLM finite level-line cost identity

## Result

`LevelLineCost.lean` is original Lean 4.33.1 code for this task (member `m2`, using
`moonshotai/kimi-k3.1-pro`).  It proves a bounded, deterministic consequence of
the local recurrence in DKKLM Definition 20.1/Lemma 20.4(iv), its finite
independent-sign second moments, and a full-plane square-ice realization of the
repeated first cost.

The primary source consulted was Duminil-Copin--Kozlowski--Lammers--Manolescu,
*Gaussian free field convergence of the six-vertex model with
$-1\le\Delta\le-1/2$*, arXiv:2603.06268v1, Section 20,
<https://arxiv.org/abs/2603.06268>.  In Lemma 20.4(iv), an odd-vertex height
increment is fair `±1`, and the increment to the following even vertex repeats
it.  Nguyen's use of this statement is in
`attachments/autoformalise-the-lean-code-rnuv/main.tex`, the proof of
`lem:nested.external.circuits` (source lines 1071--1086).  No arm estimate or
infinite-volume assertion from the paper is used as a Lean hypothesis.

## Exact formal input and conclusions

A `SquareIce.LevelLine.LevelLineCostPath` consists of integer functions `height`
and `spin` on `ℕ`, with exactly the hypotheses
`height 0 = 0`,
`height (2*k+1) - height (2*k) = spin k`,
`height (2*k+2) - height (2*k+1) = spin k`, and
`spin k = 1 ∨ spin k = -1`.  Nothing else about the level-line tree is assumed.

The principal proved identities are

- `height_even`: `height (2*k) = 2 * ∑ i in range k, spin i`;
- `height_odd`: `height (2*k+1) = 2 * ∑ i in range k, spin i + spin k`;
- `height_even_sub_height_even` and its shifted-range form: the increment after
  depth `2*j` is twice the sum over `Ico j k`;
- `height_even_sub_eq_of_eq_on_prefix`: if two paths have the same costs before
  `j`, their depth-`2*k` height difference is twice the sum of their cost
  differences over `Ico j k`;
- the exact parity of both kinds of height and `spin k ^ 2 = 1`.

`ofSpin` constructs a path from every `±1` sequence, so the recurrence interface
is not inhabited only by the explicit example.  On the already accepted uniform
Boolean product space `Fin k → Bool`, the exact independent-sign identities are

- `expect_boolCostPath_height_even_sq`: `𝔼 height(2*k)^2 = 4*k`;
- `expect_boolCostPath_height_odd_sq`: for `Fin (k+1) → Bool`,
  `𝔼 height(2*k+1)^2 = 4*k+1`.

These are consequences of the existing `ComponentSigns.expect_band_sq`.  In
particular, the odd-height coefficients are exactly `(2,...,2,1)`, whose energy
is `4*k+1`; no inequality replaces the equality.

For the actual square-ice check, `scaledDiagonalHeight s (x,y) = s*(x+y)` with
`s=±1` is proved `OneLipschitz` and normalized, reusing the repository's
`diagonalHeight_oneLipschitz`.  Its east path has height `s*n`.  The first cost
is proved equal to the actual `oddSpin` at `(1,0)`, and
`actual_depth_one_and_two` proves the successive actual heights `s` and `2*s`.

## Build and audit

Run from `.ultramath/smwq2pgcv/m2/`:

```bash
export LEAN_PATH="$(cd ../../.. && pwd)/.lake/build/lib/lean:$LEAN_PATH"
lean --version | tee LeanVersion.log
lean -o LevelLineCost.olean LevelLineCost.lean 2>&1 | tee LevelLineCost.compile.log
export LEAN_PATH=".:$LEAN_PATH"
lean LevelLineCostAudit.lean 2>&1 | tee LevelLineCostAudit.log
rg -n '\bsorry\b|\badmit\b|^\s*axiom\b' LevelLineCost.lean LevelLineCostAudit.lean
```

The recorded compiler is Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`).
The build exited 0 with an empty `LevelLineCost.compile.log`.  The audit exited
0.  All twenty `#print axioms` commands report only members of
`{propext, Classical.choice, Quot.sound}`; there are no custom axioms.  The
source scan reports no `sorry`, `admit`, or `axiom`.  The `.olean` is included
only as a build artifact; the source command above regenerates it.

## Limitations and genuine next dependencies

This is **not** a formal proof of DKKLM Theorem 19/20, of the construction of the
level-line tree from an actual square-ice measure, or of conditional
independence of its odd spins.  The moment results use the explicit uniform
Boolean product: they do not identify that product with the conditional law of
a geometric square-ice tree.  The notation `𝔼` here is a finite uniform average,
not a newly constructed measure-theoretic conditional expectation.

The diagonal example verifies the recurrence and its spin interpretation on one
actual normalized height, not the nested-external-circuit geometry.  No
conditional-circuit probability, Section 19 arm tail, component-radius bound,
full-limit uniqueness, transport estimate, or `thm:main` step is claimed.
Likewise, the shared-prefix identity is algebra for paths already satisfying the
recurrences; it does not prove that a lowest common ancestor has those paths.

A meaningful continuation must construct/assume only the geometric DKKLM parent
facts, then supply the actual finite conditional flip law and link its spins to
`boolCostPath`.  Nguyen's nested-circuit and global DKKLM limit statements remain
separate work.

## Authorship and licensing

The new `.lean` files and this note were generated for this task by member `m2`.
No third-party Lean code was copied.  DKKLM was used only as a mathematical
reference; its arXiv page labels the article license as arXiv nonexclusive
distribution, not a software license.  The imports are the coordinator's
existing `SquareIce` modules and installed Mathlib.  No tracked top-level
`LICENSE`/`COPYING` file was present in this checkout, so this note does not
invent or broaden repository licensing; integration must follow the
coordinator's project licensing decision.
