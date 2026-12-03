# SMX79JSQ9 m5/m8 integration — canonical mean and fair initial comparison

Parent: public `main` `10899fb06f14ffe739b2837050a4a1e90868a32c`.
The active members' pinned base remains that revision in
`.scratch/main-o123-next6-integration`; this package is integrated separately
in `.scratch/main-o123-next7-integration`.

## Accepted mathematical scope

Both member reproducers were independently rerun by the coordinator before
integration.

### m5 / B1: canonical mean and actual phase imbalance

`Analysis/O3CanonicalMeanEvaluation` proves that at `t²=s⁻¹`, with `s>0` and
`d≥0`, the two-scalar `normalizedMeanCellErrorBound` is exactly `d/2`. The
pressure error is `d/2` and the inverse-flux error is zero. It evaluates this
for the actual fair cumulative matrix after
`cumulativeNormalized_fairMeanCellMatrix_celiso`.

On the actual odd finite field, the final contiguous-grid scalar client has,
for every unit datum,
`|gridMean−1| ≤ meanCellDefect(fairM)/2 + K*s/N²`, where
`K=√(√(648+32768*C*L^4))` and `C>0` comes from the existing coherent fourth
moment theorem. The proof uses Cauchy for `|E X|≤(E X⁴)^(1/4)`, takes the
maximum of the two phase constants and divides by `2*N²`; it never identifies
the two fixed-phase means and adds no `hmean`, covariance or coupling premise.
This discharges the canonical-defect evaluation and supplies the stated scalar
imbalance estimate for later assembly. It does **not** prove separated-cell
covariance, matrix polarization, `celnewl2`, `celnewgd` or `celdec`.

### m8 / C1 initial fair comparison

`Components/O3FairCelstartManuscriptScale` converts the protected source band
to `O(log s/(νs))` and the actual exceptional rough response to `O(s⁻²)` from
`r/R≤Cρ*s^(-a)` and `6≤aβ`. Its selected dyadic band has
`M<N`, `2^(N−M)<s^κ≤2*2^(N−M)` and yields
`∫dualCellEnergy_new ≤ meanCellDefect_old/2+C(log s/(νs)+s⁻²)` for the actual
fair cumulative field and normalized datum.

The cutoff proof uses the fixed enlarged parameter `L+κ/log 2`; it does not
hide an `N+1` factor in the moment constant. It reuses the established
protected/protective estimates with their literal geometry, coherent sign,
source and radius/crossing inputs. The literal client specializes `Cρ=10` and
`a=6/β`. This supplies the `celstart` input at main.tex 2493–2514 only, not a
fixed-cutoff contraction or a completed `celshort`.

## Independent reproduction and integrated checks

The coordinator replays are preserved as
`SMX79JSQ9_M5_COORDINATOR_REPLAY.log` and
`SMX79JSQ9_M8_COORDINATOR_REPLAY.log`.

* m5: exit 0 in 11.71 s; fresh warning-fatal source/audit, full 1,992-import
  baseline-plus-candidate aggregate, byte-identical direct/aggregate audits,
  nine full signatures and unchanged baseline hashes.
* m8: exit 0 in 24.10 s; fresh warning-fatal source, new literal client and
  existing base client; 14 public/generated and zero private attributed
  declarations with full signatures and axiom collection.

`BUILD_SMX79JSQ9_M5_M8_TARGETED.log` freshly elaborates the three new modules
and the umbrella with warnings fatal. It reports **2,208 modules**, four fresh
elaborations, exit 0 in 18.67 s, with dependency-aware caches and 7,532,528 KiB
peak RSS.

`verification/run-SMX79JSQ9-m5-m8-targeted.log` selects **2 of 1,361 unique
registered audits**, scans all **2,208 sources**, and uses two Lean invocations
(one bundled safe audit and one independent dynamic audit). Only `propext`,
`Classical.choice` and `Quot.sound` occur in audited declarations. This is a
cache-assisted targeted checkpoint, not a cold build, a new full 1,361-audit
registry, or hosted CI.

The source and audit copies are byte-identical to the accepted submissions.
All principal coupling, separated-cell statistics, fixed-cutoff contraction,
short/wide recursion, QIP and main-theorem targets remain open. O4 was not
resumed.
