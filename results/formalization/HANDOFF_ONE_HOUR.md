# One-hour Gate 2 continuation for ChatGPT

## Repository, exact baseline, manuscript and tools

Repository: https://github.com/tuan-minh-nguyen/RWs-in-square-ice.git
Branch: `main`.
Start from the GitHub branch **`main`**, at its exact tip communicated at the
end of this handoff. This is an explicitly marked progress checkpoint, not the
final full-registry release. Check `git rev-parse HEAD` first.

The last completed full-root registry before the two newest packages reports
**1,482 local Lean sources and 933 registered audits**. The new consolidated
root has 1,486 sources and 935 registered audits in its current candidate
snapshot, and its complete registry is also being run. All 62 new declarations
were independently replayed with only permitted axioms. Do not relabel the
whole consolidated registry as completed yet. That verification concerns
fragments, not the square-ice paper.
There are no remaining latent agents to restart and no new campaign to use as
a substitute for doing the mathematics.

The newest supplied paper is at
`attachments/autoformalise-the-lean-code-rnuv/main-4.tex` in the project's
shared working directory, SHA-256
`d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
The `attachments/` folder is git-ignored: this is a VM-local path, not a
fabricated GitHub path or citation. The older project source was
`attachments/autoformalise-the-lean-code-rnuv/main.tex`. Don't silently replace
the new manuscript by it. In particular, the new source has
`prop:local.mixing`, `eq:augmented.component.sign.moments`,
`eq:normalization.regular.variation`, `cor:second.moment`,
`subsec:deterministic.normalization` and `subsec:quenched.convergence`.
A generic reference to an absent `qresp` label from the older text would be a
mistake.

Read these before editing:
`results/formalization/PIVOTAL_GATES.md`, `REMAINING_OBLIGATIONS.md`,
`SMWZP5SRS_INTEGRATION.md`, `SMWZRQHOG_FIRST_INTEGRATION.md`,
`SMWZRQHOG_INTEGRATION.md`, and this prompt. Keep an explicit ledger of what
you accomplished versus what remains conditional.

Toolchain (do not upgrade, clean, or migrate): Lean 4.33.1, compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`, from `lean-toolchain` and
`lake-manifest.json`.

## Time-boxed task: show meaningful progress on Gate 2 in roughly one hour

Do **one** high-value, checkable formal piece of the still-open physical
small-mass response route. **Do not promise to finish Gate 2 or `thm:main`
within the hour.** The goal is a useful new Lean result, or a precise computed
obstruction that prevents carrying the wrong assumption into later work.

Work on the real centered physical current or its square-ice projection toward
the projected reversible/derivative window. Start from these already verified
interfaces, which do **not** establish your target:

- `NonperiodicGreenLowerWindow`: unconditional
  `(exp(-3)/π²)*log(μ⁻¹) ≤ massiveWalkKernel μ 0` for `0<μ≤1`, covariance-
  conditional reversible lower energy, and a conditional physical response
  lower window. Its distinct `a≥1`, nonnegative base covariance and
  dual-skew hypotheses are not discharged.
- `ReversibleZeroModeWindow`: computes exactly the symmetric-kernel
  `a=λ⁻¹‖V‖²`, `-a'=λ⁻²‖V‖²`, shows why the sufficient unprojected window
  fails for any fixed positive constant in small mass, and projects off a
  unit joint kernel without changing dual-skew energy or reducing
  reversible energy. Its native client is the constant mode, not `D.phi`.
- `ReversibleResolventConvexity.four_mul_neg_deriv_le_of_left_increment`:
  a way to obtain the derivative premise from a **finite left-mass
  increment**, so that you need not differentiate a nonperiodic full space
  trace whose derivative is unavailable. `dualSkewEnergy_le_of_derivative_window`
  additionally needs the explicit `‖Av‖² ≤ 4*hEnergy λ v` premise.
- `NativeAbsoluteBandKhintchineRate`: on the literal physical component
  cumulative field, obtains cumulative fourth moments `≤ Cp*(N+1)^2` and
  complete old/new absolute response `A_N≤C(N+1)`, hence inverse-third-log
  weighted summability on the true augmented/offset carrier. Band statistics
  are still conditional on the named E3/radius/crossing/hfinite interfaces; it
  is not a uniform-smallness or response proof.

Suggested order of attack (adjust after inspecting actual statements):

1. Inspect `D.phi`, `hMinusEnergy`, `dualEnergyAtMass`, `dualSkewEnergy`, the
   actual physical `massiveResponse`, the standard real unit vector, and the
   native `ReversibleZeroModeWindow` projection. Physical `Phi` is centered by
   arrow reversal; check exact normalization rather than assuming it. If its
   projection off `D.one` is definitionally the same object, document that
   reduction instead of redoing it.

2. Make an honest finite-mass/mass-ratio attempt for the centered current's
   projected derivative-window estimate. It must not simply repeat the
   symmetric-kernel `D.one` computation or make `a≥1`, nonnegative
   covariance, or `K*a*sqrt(a)` into an arbitrary hypothesis. First compute
   the exact resolvent/covariance formula for the actual chosen vector. Try a
   finite comparison in mass using existing native cumulative and even-lift
   Green identities. Determine whether the mass ratio or factor K can be
   fixed, or has to vary with the band. Retain the physical `2λ` scaling,
   `F_i=-2*Phi_i`, `F_bound`, hfinite, raw/normalized multiplicity, unscaled
   residual, and current signs exactly.

3. Supply a nonempty measured client on an actual native object with a
   persistent or identified deficit. A meaningful candidate is: an explicit
   formula for the projected current, and a finite left-increment estimate
   with the exact constants; alternatively a counterexample showing why a
   proposed uniform-in-band choice cannot work. Do not accept another
   constant-only zero client as satisfaction of the main aim. Do not falsely
   identify `D.phi` with `cumulativeOriginalNormalizedValue` or replace the
   requested `massiveResponse` by a weighted or alternate resolvent norm.

4. If this fails for a reason intrinsic to a proposed candidate, state which
   exact formula or inequality fails. A conditional reduction with the truly
   missing hypothesis named is useful progress but is not mission complete.
   Do not present it as removing the hypothesis from the final response.

## Acceptance and source-fidelity requirements

- Do not use `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`,
  `opaque`, `proof_wanted` or declaration-level `constant`. Ordinary
  `decide` is allowed for genuinely small finite checks; giant enumeration
  is not this task. No declaration named `choice` unqualified in printouts.
  `#print axioms` each new public/private/local declaration and only
  `propext`, `Classical.choice`, and `Quot.sound` are allowed.
- Preserve all premises, quantifiers, carriers, AE quantification, datum
  components, signs, source constants, raw multiplicity and normalized one
  copy conventions. In particular, never promote legacy unrestricted
  `E3PhysicalComponentSignInput` to the coherent selected-component input.
  One coherent statement of the current project audit is that the legacy
  interface is not a substitute for the intended selected-field sign law.
  Any relation requiring it must be retained as such and read explicitly.
- Don't assume independent component geometries, Gaussian/Wick identities,
  free-fermion replacements, square/rectangle plane-law identification,
  cylinder mixing, arbitrary optional stopping, correct-filtration
  covariation, deterministic normalized bracket convergence, tightness or FCLT.
- Don't use a new wrapper to declare an accepted part of your proposed
  hypothesis as proved. A theorem A→Step→B is not A→B unless Step is
  discharged for the intended actual input.

## Integration and report

Place only new focused modules and their audits in a clearly named branch or
workspace; do not overwrite or revert historical diagnostics or the unrelated
modified `results/formalization/verification/IntegratedAudit.log`. Do not
rewrite the theorem statements to make it easier. Use canonical
`SquareIce.*` imports in library/client files and keep `import SquareIce`
only in a private full-root audit.

Within this time-box, prioritize direct sequential Lean elaboration of the
new source, client, and complete per-declaration audit, then a focused plugin-free
full-root compatibility audit. At the end verify exact hashes and attached
statements/nonclaims. Unless everything really finished, do **not** call the
full root build/registry passed. A global full registry takes tens of minutes
here, so if you could not complete one, include the exact commands and
duration still left for the next agent. Do not delete a failed compilation
log, claim a complete global gate from local elaboration, or report a theorem
as a pivotal gate if it is conditional.

Output: an exact link to any new module/final commit if created, what you
proved, what assumptions remain, diagnostics/hashes, and the smallest genuine
next statement to attack. Mark **Gate 1 complete? NO; Gate 2 complete? NO;
Gate 3 complete? NO; Gate 4 complete? NO unless the actual complete
contract—not merely a wrapper—is discharged** as applicable. Explicitly stop
when the hour is reached and hand over findings; only commit/push if the work
compiles and you validated its source fidelity.
