# Next handout: the geometric-time reversible height identity

## Start point and completion boundary

Use **single-repository continuity**: https://github.com/tuan-minh-nguyen/RWs-in-square-ice.git,
branch `main`. Fetch it before editing. Do not reset hard, stash, drop or
silently overwrite intervening work. There was an existing tracker modification at
`results/formalization/verification/IntegratedAudit.log` when this was written;
leave untouched material outside the task's commit. Do not create a second branch; work on existing `main` only.

At the time this task was prepared, GitHub `main` is
`3eaace993d4bc4b635e84ee26039116f7956773e`.
A later handout commit may simply add this document. Use the **current
`main` that contains this handout** rather than discarding anything newer.
The completed baseline gate records 1,486 local sources and 935 registered
audits, 24,375 permitted-axiom groups, 357 axiom-free declarations and zero
warnings in that run. This is evidence of fragments, **not** of `thm:main`,
QIP, or any of the four pivotal gates.

Read first:
- `results/formalization/HANDOFF_ONE_HOUR.md`, `PIVOTAL_GATES.md`,
  `REMAINING_OBLIGATIONS.md`, `SMWZRQHOG_INTEGRATION.md`;
- `attachments/autoformalise-the-lean-code-rnuv/Open_Math_OS_Square_Ice_Prompt.md`,
  especially **Appendix B**;
- the latest manuscript at VM-local
  `attachments/autoformalise-the-lean-code-rnuv/main-4.tex`. If another copy
  is named `main(2).tex`, identify which actual file you used. The supplied
  `main-4.tex` has SHA-256
  `d2bc8369cc79eceb068fb108d4c1b4f0bb8fbd113805d92e4ed8792ba9bfe9cc`.
  `attachments/` is git-ignored, so don't pretend that this is a committed
  GitHub file or substitute the older `main.tex` silently.

Use existing toolchain and caches: Lean **4.33.1**, compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
Do not upgrade libraries, clean them, or revoke the registered source cache.
The earlier incomplete-cache Mathlib report is not a licence to alter the
dependency pins.

## Exact one-hour target

Formalize a bounded, genuine **height-based resolvent identity** for the actual
original drift `SquareIce.InfiniteVolume.StationaryModel.phi i` at strictly
positive mass. The goal is a quantitatively useful identity used by the
small-mass argument, not a claim that one of the pivotal gates is completed.
Prioritize the identity itself rather than another secant-only demonstration.

For each direction `j ∈ {1,2}`, let

```text
b_j := h(0) - h(-e_j),                   V(z) := E_π[(h(z) - h(0))²].
```

Here `h` is the canonical normalized full-plane square-ice height, already
provided by `Height.normalizedHeight` with `normalizedHeight_zero`,
`normalizedHeight_rep`, `normalizedHeight_translate` and the uniqueness lemma.
Each fixed `b_j` is a bounded arrow observable with second moment one. Do not
replace it by a raw infinite-component stream, a cut-off surrogate, a new field
lacking the original signs, or original raw cumulative bands with unproved
normalization.

With the physical symmetric part `S`, reversible energy
$a_i(\lambda) := \langle \Phi_i,(\lambda I-S)^{-1}\Phi_i\rangle$ and
`r = 2/(λ+2)`, aim to prove, for every positive λ,

$$
\sum_{i=1}^2 a_i(\lambda)
 = \mathbb E[V(S_{N_\lambda})]
 - \frac14\bigl[Q_\lambda((I-T_{-e_1})b_2)
                + Q_\lambda((I-T_{-e_2})b_1)\bigr].
$$

`S_n` is the genuine simple symmetric walk on the integer lattice started at
zero, and independently `N_λ` has law
$\mathbb P(N_\lambda=n) = (\lambda/(\lambda+2))r^n = (1-r)r^n$ for all
natural n. The geometric series is
$R^\mathcal S_\lambda = (\lambda+2)^{-1}\sum_{n\ge0}r^nP^n$.
The correction is expected to lie in `[0,1]`, uniformly in lambda: within a
general formal proof, retain its precise two difference terms rather than
re-parameterizing the correction away.

Also prove the arrow-reversal statement
$\Phi_i-\langle 1,\Phi_i\rangle_{\mathcal L^2(\pi)}\mathbf 1 = \Phi_i$,
using the real expectation computation already linked to
`LocalOperators.phi`/`expectation_phi`, not by inserting the result as a
hypothesis. Physically, the projection off constants therefore removes no
nonzero current in this case; the arbitrary-unit-kernel formula from
`ReversibleZeroModeWindow` is only an auxiliary reduction.

## Derivation to formalize (same signs as Appendix B)

1. **Exact source translation.**
   Check `LocalOperators.phi`, the drift formulas in the current manuscript,
   and the current arrow/height conventions. Derive the precisely signed
   identities
   $\Phi_1 = \tfrac12(b_2+T_{-e_1}b_2)$ and
   $\Phi_2 = -\tfrac12(b_1+T_{-e_2}b_1)$.
   If the existing normalized-height redirect/translation formulation differs,
   identify its equivalence without changing $\Phi_i$ or its real flip sign.
   Preserve the distinction between `StationaryModel.S`,
   `symmetricPart`, and the `DissipativeSkewPair.S` exposed by
   `dissipativeSkewPair` in client-native statements.

2. **Bounded covariance.** With unitary translations,
   $$2\langle b_j,T_zb_j\rangle
    = V(z+e_j)+V(z-e_j)-2V(z).$$
   The input is unique height translation, bounded finite arrow differences,
   stationarity and reflection invariance of `V`, not independence of
   component geometries. A sum over j then gives
   $\sum_j\langle b_j,T_zb_j\rangle = 2(P_{\mathrm{lat}}-I)V(z)$.
   Define the corresponding stationary invariant and preserve the actual
   probability measure/action in every term.

3. **Parallelogram and resolvent correction.** For a normal resolvent
   `R` that commutes with the unitary action, use
   $$Q_\lambda\bigl(\tfrac12(f+T_zf)\bigr)
      =Q_\lambda(f)-\tfrac14Q_\lambda((I-T_z)f).$$
   Invoke the exact dissipative/skew resolvent interfaces where convenient:
   `NonperiodicWalkEnergy`, `NonperiodicEvenLiftResponse`,
   `NonperiodicGreenLowerWindow`, `DissipativeSkewOperator`, and
   `ReversibleFiniteMassDefect`.
   Prove the norm/energy identity which bounds each subtracted normalized
   contribution (as written in Appendix B) and hence the common correction
   lies in `[0,1]`. There must be no discarded negative covariance terms.

4. **Absolute summability before interchanging sums.** Using unique
   nearest-neighbor unit height increments, obtain the actual pointwise
   estimation $|V(S_n)|\le n^2$, not an assumed independence or a logarithmic
   model variance law. Thus the second-moment (finite backbone) series is
   absolutely convergent under geometric weights. `Summable.of_norm_bounded`
   or a matching real/complex formulation can be reused here. Only then apply
   `map_tsum`, continuity, or a direct limit interchange on
   `Q_λ` and expectation.

5. **Telescope off a geometric clock.** Use the resolvent operator-norm
   convergent form
   $R_\lambda = (\lambda+2)^{-1}\sum_n r^nP^n$.
   As in Appendix B, derive
   $\sum_j Q_\lambda(b_j)
      = r\sum_n r^n(\mathbb E[V(S_{n+1})]-\mathbb E[V(S_n)])
      =(1-r)\sum_n r^n\mathbb E[V(S_n)]
      =\mathbb E[V(S_{N_\lambda})]$.
   Retain `V(0)=0` and both the proof of geometric summability and the
   relevant `Sigma`/rewrite histories in the source. Finishing the sum of
  r-drifts by applying the signed parallelogram identity must preserve the two
  coordinates exactly. Adding only one raw height square is not sufficient.

6. **Physical bridge.** Also state the direct majorized covariance variant at
   the augmented band mass:
   $a_i(\lambda)=2\sum_z G_{2\lambda}(z)C_i(z)$ and the subtracted mass window
   identity from Appendix B for positive μ<λ. Use all-current covariance's
   actual symbol, with independent bounded statistics, to justify convergence
   on both sides. Ledger that this is still a **reversible**, energy interface,
   not the full nonreversible small-mass bound.

   Keep explicitly that
   $\langle F_i,(mI-2\mathcal S_i)^{-1}F_i\rangle=2a_i(\lambda)$,
   and the nonreversible version
   $\langle F_i,(mI-2\mathcal G_i)^{-1}F_i\rangle
    =2\langle\Phi_i,(\lambda-\mathcal G)^{-1}\Phi_i\rangle$
   with $m=2\lambda$ and $F_i=-2\Phi_i$ in the actual root definitions.

## Required validating client

Use the existing `RowBandPhysicalResponse`/`RowBandSmallMassSpectrum`
periodic-row law and `rowModel`, not a new arbitrary stationary model with a
better-looking covariance. For the horizontal drift prove or recover the
following checks (find root's actual indexed drift component first):
- its mean is zero;
- the covariance at displacement `$2e_2$` is `$-1$`;
- the reversible energy is `$(1+\lambda)^{-1}$`;
- the squared dual norm of skew source is `$(1+\lambda)^{-3}$`.
At `λ=1`, `μ=1/2`, check the sufficient left-increment estimate
requires `$K \ge 8\sqrt 2/3$`, and that squared dual norm is `$1/8$`.
You do not need an independent fresh global numeric model for this client if
that existing row-law package already supplies these facts; quote its exact
proved values. Do not turn a constant-kernel, finite-orbit, or periodic-row
validation into evidence for the intended nonperiodic plane covariance.

## If time permits: logarithmic consequence and its named hypothesis

Keep `prop:height.variance` as an explicit input unless actual full-plane
transfers are proved. With
$c\log(1+|z|)\le V(z)\le C\log(1+|z|)$, show the required geometric-time
moment inequalities and the lower-height probability window. The intended
upper form is
$\sum_i a_i(\lambda)\le C\log(1+\sqrt{2/\lambda})$, using Jensen and
$\mathbb E|S_{N_\lambda}|\le\sqrt{2/\lambda}$. The lower expected form carries
geometric fourth-moment control and the explicit event
$E=|S_{N_\lambda}|^2\ge\lambda^{-1}$ with probability ≥ `1/18`.
The functional form in Appendix B may constrain the desired constants; do not
silently modify it if precise proofs differ.

For `a_1=a_2`, require square-axis interchange of the actual intended law,
not some earlier anisotropic finite orbit. Distinguish DCHLRR periodic,
both-zero-winding height estimates from their limit identification with the
full-plane intended probability. If you prove no intended transfer in this
hour, make that hypothesis explicit in the log-growth theorem, not hidden.

Do not mistake the fixed-constant secant obstruction for failure of the target
response/skew-energy inequality. If you reach only the reversible identity,
report precisely the remaining direct control
$\|\mathcal A R_\lambda^\mathcal S\Phi_i\|_{-1,\lambda}^2\le C a_i(\lambda)^{3/2}$
for at least one current and small mass, and the separate response upper bound
and changing-cell statistics. Those are **not** discharged by this work item.

## Verification contract, deliverables and stopping rule

Use one centered module such as `Analysis/ReversibleGeometricTime.lean` plus a
separate genuine client; no large enumeration and no new stationary-field
substitute. Root canonical imports (`SquareIce.*`) and a private full-root
audit under `tests/square_ice/` must all coexist correctly. For **every**
public, private and local declaration, including probability instances,
provide exactly the actual full-`@` signatures and a corresponding
`#print axioms` report. `set_option pp.fullNames true`, `pp.universes true`
and `pp.explicit true` are recommended for meaningful reports, without
removing decidability infrastructure merely to change printing.

Only `propext`, `Classical.choice`, `Quot.sound` are acceptable. No `sorry`,
`admit`, extra axioms, `native_decide`, `unsafe`, `opaque`, `proof_wanted` or
declaration-level `constant`; no bare unqualified `choice`. Ordinary `decide`
is allowed on a small finite example. No fabricated `qresp` label from the old
paper. Do not weaken mass quantification, triangle sign, `V(0)=0`, source
vectors, or AE conditioning merely to fit the template. Do not hide a named
new lemma requirement in a proof structure.

Run source, client, signature and axiom elaboration afresh in sequence. Validate
the source's hash, then the current root import's constants. Only when time
allows should you run the entire global registry from root (serial jobs if a
4 CPU/small-memory VM is shared); this can take tens of minutes. The meaning of
"finished" requires separately reporting direct elaboration, the registered
proof/axiom audit, and all full-root checks actually completed. No terminology
substitution from “two declarations elaborate” to “Gate 2 complete”.

At the end of the hour, report:

1. exact start/final GitHub commits and branch (no new branch is requested);
2. the precise physical identity compiled with each declaration's axiom set;
3. numerical row-law client values and what they verify;
4. full warnings/errors and forbidden-construct scan separately from those
   axiom checks;
5. any unproved algebraic/integrability/height/statistical assumptions, plus
   exact hashes and command results/registry exit codes;
6. the next small remaining proof—not another vague restatement—among the
   projected skew energy, upper physical response, changing-cell estimates,
   or the latest paper's corrector-bracket/FCLT chain.

Prefer a correct bounded theorem with all remaining inputs explicit over an
uncompilable promised Gate 2 closure. If Appendix B's right hypothesis cannot
be formally verified in the hour, save its invalid approach and state the
precise blocked lemma rather than silently lowering the statement. Once
everything declared complete really compiles and is understood, commit and
fast-forward the existing `main`, checking for intervening commits, then fetch
its exact head again. If a full registry cannot fit the hour, don't invent its
completion timestamp, but submit the focused verified changes with the exact
next registry command still owed.
