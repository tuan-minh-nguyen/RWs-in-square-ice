# `smwyylh49`: proved fixed-band fair-phase compatibility

## Outcome and proof boundary

The previously retained fixed-band `hfair` compatibility is now proved for
seed-saturated actual all-odd bands whose law is transpose-invariant. Three
independent constructions were read, replayed and accepted. The shortest
coherent package is integrated; the other two serve as independent checks and
are not duplicated in the library.

This establishes a generalized fair-phase equality and the associated residual
comparison. It does **not** evaluate the centre response, prove full `celiso`,
construct full E1, establish scale-uniform smallness, prove a physical response
or a quenched invariance principle, or prove `MainMomentStatement`/`thm:main`.
The conditional scalar corollary still needs its exact mean-cell evaluation.
Augmented finite-orbit clients are not identified with the intended balanced
plane model.

## The off-diagonal phase argument

Write
$$C_\sigma := \texttt{transposedSaturatedData}\;B\;hs\;htrans\;\sigma.$$
A fixed external phase $\sigma$ chooses an affine reindexing, but the
independent fair-phase law still integrates over another phase $\tau$.

`AEChangingCellResidualTranslatedFairPhase.lean` proves all of the following:

1. Affine reindexing preserves the literal zero-on-infinite component value.
   The reconstructed seed-saturated value is invariant under the relevant even
   phase displacement. Transposition gives the oriented negative sign, hence
   $$C_\sigma.\mathrm{value}(x,\omega)
     =-B.\mathrm{value}(\operatorname{swap}x,\operatorname{transpose}(\omega)),$$
   whose right side is independent of $\sigma$.
2. Consequently, at *every* auxiliary phase $\tau$,
   `phaseValue_transposedSaturatedData_offDiagonal` proves
   $$C_\sigma.\mathrm{phaseValue}(\tau,x,\omega)
      =C_\tau.\mathrm{phaseValue}(\tau,x,\omega),$$
   and similarly for the complete `phaseObservable`. This is a genuine
   cross-family equality, not $\sigma=\tau$ substitution and not a replacement
   of a fair integral by a diagonal integral.
3. The existing exact centre-response conversion applies at each such $\tau$,
   so `integral_congr_ae` now proves the formerly retained fair equality
   $$
   \int_\tau \operatorname{centreResponse}(C_\sigma,\tau,T P,T P)
    =\int_\tau \operatorname{centreResponse}(B,\tau,P,P).
   $$
   Only the actual $D.\pi$, square, weight, datum and checkerboard law are
   used; there is no new symmetry record, coherence axiom, renamed hfair
   assumption, Wick identity or independent-geometry assumption.
4. `augmentedResidualZ_sq_le_originalPhaseCentreResponse` feeds that proved
   equality into the previously conditional direct-defect theorem. It retains
   only the original `hs`, `htrans`, positive `N`, positive `ν`, datum, axis and
   anchor on the left. The right side is the original band's fair-phase centre
   response with the unchanged exact `-2*<p,q>` pairing.

This does not assert that every marked band is isotropic or that two arbitrary
bands have equal fair-phase response. The conclusion is particular to exact
seed saturation and the actual transpose-reanchored family. The all-odd AE
finiteness field and oriented coefficient multiplicity stay with the band;
there is no all-environment `ActualBandData` upgrade.

## Genuine compatible client

`AEChangingCellResidualTranslatedFairPhaseClient.lean` carries this out on the
**explicitly named dihedral-and-reversal augmentation** of the finite orbit. It
uses `symmetricBand 0`, whose actual all-odd finite-component field and native
seed saturation are available, and the transposition invariance of that
explicitly augmented law. It does not ascribe transpose invariance to the
original anisotropic orbit.

For a nonzero `e0/e0` datum, square of size $2$, unit cell weight, arbitrary
fixed phase $\sigma$ and either residual axis, the client proves positive
integrated local gradient-plus-residual energy and the exact fixed-$C_\sigma$
fair identity. It also gives the direct transposed residual bound with the
original band's fair-phase right-hand side. Positivity is coercivity of the
actual local energy, not nonzero physical response, and there is no evaluation
of the residual at a single sample disguised as fair-phase integration.

## Independent reproduction and verification

The coordinator reran three different original proof packages, all with Lean
exit 0. Their public declarations establish the same conclusion from the same
underlying translated reconstruction. Each reproduction included full
`@`-signatures, permitted-axiom audits, forbidden-construct scans and
root/no-overwrite checks; separate complete-root aggregate probes with the new
client also passed. The integrated package adds two modules and one audit,
with seven public declarations.

The dependency-aware root build reports
`Built 1327 local SquareIce/Carleson/PicksTheorem modules`. It re-elaborated
only the two new modules and the umbrella, leaving the other 1,324 cached. This
is not a from-empty build.

A redundant `open Classical` in the integrated source caused an early focused
# print output to print `choice` instead of `Classical.choice`. It was removed
without changing the statement or proof. The restored reviewed source was then
re-elaborated and the focused audit printed only the permitted names. The
invalid intermediate output is retained only as coordinator scratch evidence,
not as a passing registry artifact. The final global gate used this corrected
state.

The subsequent complete registry executed **860 fresh audit invocations on
1,327 local sources in 1,166 seconds**. It reports **22,172 permitted axiom
groups** and **348 axiom-free declarations**, with only
`propext`, `Classical.choice`, and `Quot.sound`. The independently widened root
scan found no forbidden constructs. The unchanged corrected-source/config/
audit fingerprint is
`bc441aa66dfaa70035ca5bc12c4b553a28384a45d557924ac47a8c4c38551c65`.
The unrelated tracked `IntegratedAudit.log` remains unstaged, while its
legitimately generated current-root output is retained without rollback.

See [the final gate record](verification/final-1327-gate.json),
[source scan](verification/source-1327-scan.txt) and
[the 13-entry integration manifest](SMWYYLH49_INTEGRATION.sha256).

## Remaining work

This closes only the fixed-band `hfair` obligation for the new transposed
construction. The scalar mean-cell evaluation, actual full-block `celiso`,
coherent short-comparison recurrence, cutoff-smallness, analytic multiplier
transfer, physical response, and the remaining QIP machinery still need proof.
A normal embedding into the conditional residual corollary must not be mistaken
for any of those model or scale-uniform results.
