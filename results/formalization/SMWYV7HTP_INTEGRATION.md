# `smwyv7htp`: direct fair-phase residual defect

## Result and scope

Three independently organized packages were reviewed and replayed successfully.
The direct two-axis package adds the two-axis residual-defect theorem, its
normalized identity and a genuinely seed-saturated dyadic client. A second
package adds the conditional scalar `$s*d/2` consequence with exactly its
unit-datum and mean-cell premises. A third package independently reproduces the
direct theorem using a private probability-integral lemma; its equivalent
public declarations are verification evidence rather than duplicate library
modules.

This is real progress on the residual-defect interface. It is **not** a proof of
`celiso`, `celshort`, `celwide`, `celall`, a physical small-mass response,
tightness, `qip`, `O1`, `MainMomentStatement`, or `thm:main`. In particular a
conditional `$s*d/2` corollary does not construct the scalar mean-cell
evaluation it requires.

## Direct theorem and normalization

`SquareIce/Components/AEChangingCellResidualDirectDefect.lean` proves
`AreaGluing.augmentedResidualZ_sq_le_phaseCentreResponse`:

$$\nu\int z_i^2 \le \int_\sigma
 \operatorname{centreResponse}_{D.\pi}
  (\operatorname{phaseObservable}(B,\sigma),P,P)
 -2\langle \operatorname{fst}P,\operatorname{snd}P\rangle,$$
for every axis `i`, every positive square size and positive `ν`, every datum
and lattice anchor. The actual band is required to be seed-saturated. There is
no auxiliary comparison measure `η`, no orbit factor 64 and no `celiso`
premise. The proof multiplies the unscaled area-gluing bound by `hν.le`,
applies `integral_augmentedLocalDifference_eq_phase_integral`, uses
`localDifference_moment_eq` phase by phase, and identifies the quadratic by
`phaseCentreResponse_eq_jointCellQuadratic`. It subtracts the datum exactly
once after integration over `phaseLaw`.

The accompanying public identity
`nu_mul_integral_augmentedLocalDifference_eq_phaseCentreResponse_sub_datum`
makes the ν-normalization and the single subtraction inspectable without
referring to the residual domination. It needs no saturation premise.

The client
`DirectClient.dyadicBand_unitDatum_twoByTwo_localEnergy_pos_and_directResidualDefect`
uses `AEActualBandData.dyadicBand D hfinite n`, its proved saturation,
`squareRect 2`, the nonzero datum `(e0,e0)`, an arbitrary axis and the zero
anchor. It retains the all-odd-component finite hypothesis `hfinite`. It also
proves strict positivity of the original local gradient-plus-residual energy;
it does not infer strict positivity of the glued residual itself.

## Conditional scalar corollary

`SquareIce/Components/AEChangingCellResidualDirectDefectScalar.lean` contains
`integral_augmentedResidualZ_sq_le_s_mul_d_div_two_of_phaseCentreResponse_eq`.
The imported direct theorem is used rather than copying its proof. For a
potential datum `p` with `‖p‖²=1`, it separately assumes the exact evaluation

$$\int_\sigma \operatorname{centreResponse}_{D.\pi}
 (\operatorname{phaseObservable}(B,\sigma),(p,s\cdot p),(p,s\cdot p))
 =2s+\frac{s d}{2}.$$

It then computes the residual defect to be at most `s*d/2` on each axis.
The given scalar evaluation is not `celiso` in disguise: it is an explicit
remaining input, while the direct centre-response bound holds unconditionally
under its seed-saturation and positivity premises.

Factoring the scalar corollary into its own module adds three source/client
modules in total: direct, scalar, and actual client. One new audit checks all
four public declarations. The expected source and audit registry totals are
**1,318 modules and 856 audits**.

## Independent review and verification already performed

The coordinator reran all three members' original reproduction scripts at the
published c4b172c root. Each exited 0, with source/client compilation,
complete-root aggregate imports, full `@` signatures and permitted-axiom
reports, and root no-overwrite/source-copy checks. The root integration then
passed `scripts/build_square_ice.py --incremental`, reporting
`Built 1318 local SquareIce/Carleson/PicksTheorem modules`. The focused audit
verified four full-signature declarations with only
`propext`, `Classical.choice`, and `Quot.sound`.

The new source avoids duplicate public direct theorems from the alternative
packages. It does not claim nonempty physical changing-cell statistics or a
physical response, and no open hypothesis was replaced by a custom axiom.

The complete 856-audit registry sweep passed in 1,091 seconds. It checked all
1,318 local sources and reports 22,120 permitted axiom groups and 348 axiom-
free declarations, with only `propext`, `Classical.choice`, and `Quot.sound`.
An independently widened root scan found no prohibited proof constructs. The
frozen source/configuration/audit snapshot has digest
`5c3efa28b1b5ade4fa4a4951816caccc49ba9e8a8fe58d538de3a2dc05e45640` and is
unchanged across the gate. The root build compiled only the three new
source/client modules and the root aggregate; the others used valid caches.
This is not a from-empty rebuild. The unrelated tracked `IntegratedAudit.log`
is not publication-staged, and its generated current-root output is not
rolled back. See [the final gate record](verification/final-1318-gate.json),
[source scan](verification/source-1318-scan.txt) and
[integration hash manifest](SMWYV7HTP_INTEGRATION.sha256). The successfully
completed gate does not increase the scope of the mathematical conclusions.

## Remaining mathematical work

Use the direct defect expression only with concrete compatible cell data. Next
is an actual changing-cell instantiation and the necessary phase-averaged
mean-cell symmetry/evaluation. That is still separate from the coarse
fourfold cap, the later `celdec/celshort/celwide/celall` statistics, omitted
currents and resolvent response. A positive finite unit-cell client and a
conditional scalar computation do not establish those scale-uniform gaps.
