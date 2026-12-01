# O2 finite budgets and the manuscript-log occupation bridge

## Result

The additive private module `SquareIce.Analysis.O2ActualManuscriptBudget` proves four public theorems. It changes no accepted declaration, definition, hypothesis or statement.

1. `norm_toLp_pow_eight` is the real identity
   $$\|f\|_{L^8}^8=\int f^8\,d\mu,\qquad f\in L^8(\mu;\mathbb R).$$
   This uses `MemLp.eLpNorm_eq_integral_rpow_norm`, positivity of the eighth moment, and `Real.rpow_inv_natCast_pow`; evenness identifies the norm power with the raw power.

2. `integral_phaseScalarRep_pow_eight_le` proves, for every stationary model `D` and `w : Lp ℂ 8 (law D)`,
   $$\int \mathrm{phaseScalarRep}(D,w)^8\,d(\mathrm{law}\ D)\leq \|w\|^8.$$
   The representative is the fixed accepted `potentialRep`; no second representative is selected. Almost everywhere `w = potentialRep D w`, and real-part contraction gives the norm comparison before taking eighth powers.

3. `integral_phaseCurrentBudget_pow_eight_le` proves
   $$\int \mathrm{phaseCurrentBudget}(D,w)^8\,d(\mathrm{law}\ D)
   \leq (2\cdot4^7)\sum_{i:\mathrm{Axis}}
   \|\mathrm{translateLp}\ D\ 8\ (\mathrm{step}\ i)w-w\|^8.$$
   Write $\rho=\mathrm{potentialRep}(D,w)$ and
   $F_i(x)=(\rho(\tau_i x)-\rho(x)).\mathrm{re}$. The private `realIncrement` is definitionally the current in the accepted `phaseCurrentBudget`. Almost everywhere
   $F_i=(\mathrm{translateLp}\ D\ 8\ (\mathrm{step}\ i)w-w).\mathrm{re}$; hence the real-part argument above gives
   $$\int F_i^8\leq \|\mathrm{translateLp}\ D\ 8\ (\mathrm{step}\ i)w-w\|^8.$$
   Measure preservation of `augTranslate (-step i)` gives the exact backward identity
   $$\int F_i(\tau_{-i}x)^8\,dx=\int F_i(x)^8\,dx.$$
   For the two axes, the pointwise finite-sum inequalities are
   $$\Big(\sum_i(|F_i|+|F_i\circ\tau_{-i}|)\Big)^8
   \leq2^7\sum_i(|F_i|+|F_i\circ\tau_{-i}|)^8
   \leq4^7\sum_i(F_i^8+(F_i\circ\tau_{-i})^8).$$
   Integrability of the explicit majorant comes from the same `MemLp` proofs, so `integral_mono_of_nonneg` is used without an integrality loophole. Backward transport and the forward real-part bound yield the stated coefficient `2 * 4^7`.

4. `exists_actual_summed_lowFrequency_manuscript_joint_occupation_bounds` applies these estimates inside the accepted existential returned by `exists_actual_summed_lowFrequency_joint_occupation_bounds`. Its source is literally
   ```lean
   f k = nativeForcing D i (regularizedNativeBandLp D hfinite a (N+k) 8)
   v = ∑' k, f k
   w = (2 : ℂ) • walkResolvent D 8 (2 / T) v
   ```
   and it retains `Summable f`, the exact identity
   `((T⁻¹ : ℝ) : ℂ) • w + (1 / 2 : ℂ) • phaseDirichlet D 8 w = v`, both accepted `manuscriptEll` norm bounds, the a.e. real-source identity, the same start/horizon/scale hypotheses, and the same quenched whole-horizon supremum. The new right side is literally
   ```lean
   ENNReal.ofReal (C' * (T ^ 4 * manuscriptEll N T ^ 8))
   ```
   for a uniform nonnegative `C'`.

Let $L=\mathrm{manuscriptEll}(N,T)$. The accepted norm bounds and the two-axis sum give
$$\int\mathrm{phaseCurrentBudget}^8
 \leq(2\cdot4^7)\cdot2(KL)^8=4^8K^8L^8,$$
while
$$\int\mathrm{phaseScalarRep}^8
 \leq(K\sqrt T L)^8=K^8T^4L^8,$$
using $(\sqrt T)^8=T^4$ for $T\geq1$. If `C` is the constant in the accepted joint explicit-budget estimate, the returned constant is therefore the explicit, possibly non-sharp
$$C' = C\,(4^8+1)\,K^8.$$
No desired budget comparison is an assumption of any of these theorems.

## Literal client and audit

- `audit/O2ActualManuscriptBudgetClient.lean` repeats the scalar/current inequalities and the full actual low-frequency existential, discharging each by the corresponding new theorem. It is not an abstract replacement field or a hypothetical budget comparison.
- `audit/O2ActualManuscriptBudgetAudit.lean` dynamically enumerates every declaration indexed to the new source module, including generated and canonical-private declarations. For each it prints a full-@ type and individually collects axioms. It also issues explicit `#print axioms` commands for all four public theorems.
- The successful audit covers 19 module-index entries: 5 public/generated signatures and 14 canonical-private signatures. There are no module-index-only entries. All 19 axiom reports and all four explicit public reports contain only `propext`, `Classical.choice` and `Quot.sound`.

## Remaining hypotheses and scope

The scalar/current budget inequalities add no hypotheses beyond `D` and `w`. The final existential intentionally retains all premises of the accepted consumer: reversal invariance `hrev`, `S : CoherentE3Input D`, the crossing-tail data `E`, `hcross : ActualSameScaleCrossingInterface D E`, almost-everywhere finiteness `hfinite`, the exponent `a`, `N ≥ N₀`, `T ≥ 1`, the polynomial/logarithmic scale threshold, and arbitrary `start`. These inputs are not proved or weakened here.

No declaration literally named `qlow8` was found in the accepted source declaration search. This submission consequently proves the literal manuscript-log estimate but does not add or claim an additional pre-existing `qlow8` consumer. It does not prove the relation to `qtnorm`, the actual `qcur` estimate, changing-cell statistics, full O1/O2/O3, physical response, `qip`, `MainMomentStatement` or `thm:main`. No covariance/cell result is touched. Explicit constants here are not asserted sharp.

This is a targeted additive O2 bridge, not a full-tree build or global registry pass. The coordinator must install the source/client/audit, umbrella import and registry entry if accepted, then run the complete gates.

## Accepted base, imports and external material

- Accepted source/worktree: commit `38596d60cf234508a4e43326224d78d5bfe2d4c0` on `o3-formalisation-repairs`, read-only throughout.
- Launch-supplied remote evidence: GitHub `main` `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`. This session has no `github_fetch`; board finding `f2` requests the coordinator freshness checks, including before integration. Local HEAD is not claimed as fresh remote evidence.
- Toolchain: Lean `4.33.1`, executable commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474` from the accepted manifest.
- Manuscript SHA-256: `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
- The new source and client import only `SquareIce.Analysis.O2ActualManuscriptBudget` (the source itself imports only `SquareIce.Analysis.O2ActualJointOccupation`); the audit additionally imports `Lean`.
- All proof material was developed against the local accepted Lean/Mathlib sources. No external proof/code was downloaded or pasted and no dependency was installed. No additional external commit/license applies. The accepted repository and Mathlib are Apache-2.0; repository `LICENSE` remains unchanged.

## Reproduction and preservation

From this directory run, with a fresh label:

```bash
./reproduce.sh coordinator-review
```

The default label is `member`; labels are deliberately non-overwriting. The successful run here was `./reproduce.sh member-long`. An earlier `member` attempt timed out while waiting for the shared lock; its incomplete artifacts/logs are retained and are not used as evidence. The unchanged `member-long` rerun completed successfully in about 34 seconds.

`reproduce.sh` pins `38596d`, checks 18 protected source/config hashes and their exact protected status before and after, checks all 2,069 files in the accepted partial OLEan cache before and after, records full worktree status snapshots without reverting unrelated content, copies that cache to a fresh private regular-file overlay, and performs only three fresh direct-Lean warning-fatal builds under the shared empty lock. It verifies fresh non-symlink OLEans, the stripped forbidden-token/linter scan, the full dynamic audit counts and permitted axioms, and unchanged private input hashes.

Successful summary: `logs/member-long/summary.txt`; full signatures and axioms: `logs/member-long/O2ActualManuscriptBudgetAudit.log`; client signatures: `logs/member-long/O2ActualManuscriptBudgetClient.log`. The shared `compile.lock` remained zero bytes. No canonical/root file, `.scratch/o123-current`, Git state, registry, other member or other swarm was edited.
