# O3 actual-cell near/far covariance client

## Result and scope

This is an additive, conditional O3 fragment on accepted commit
`38596d60cf234508a4e43326224d78d5bfe2d4c0`. It specializes the accepted generic
near/far summation theorem to the literal cumulative square-ice cell on the
same `D.π`, and transports the accepted finite-arrow locality theorem to that
same observable. It does **not** prove the statistical covariance bounds, a
covariance decay rate, `celav`, changing-cell asymptotics, O3 as a whole,
`qip`, `MainMomentStatement`, or `thm:main`.

No canonical/root file, accepted worktree file, registry, Git state, other
member directory, or O4–O6 source was changed. No coordinator installation is
claimed.

## New declarations

### `O3ActualCellMixingAverage.lean`

Namespace: `SquareIce.ComponentBandBridge.O3ActualCellMixingAverage`.

For fixed `D`, `hfinite`, cumulative cutoff `Ncut`, phase `σ`, cell `U`, grid
offset `θ`, scalar cell functional `F`, arbitrary grid anchors `c`, and
arbitrary deterministic per-cell values `m q`, put

```text
Y q ω = cumulativeCellObservable D hfinite Ncut σ U θ F (c q) ω - m q.
```

1. `integral_cumulativeCellObservable_centered_gridAverage_sq_eq` proves the
   exact identity

   ```text
   ∫ ω, (((N:ℝ)^2)⁻¹ * ∑ q, Y q ω)^2 ∂D.π
     = (((N:ℝ)^2)⁻¹)^2 *
       ∑ q, ∑ q', ∫ ω, Y q ω * Y q' ω ∂D.π.
   ```

   Thus the average has exact `N⁻²` normalization and the double covariance
   sum has exact `N⁻⁴` normalization. Every signed off-diagonal term remains.

2. `integral_cumulativeCellObservable_centered_gridAverage_sq_le_of_covariance`
   assumes `0 < N`, `0 ≤ A`, `0 ≤ B`, and only the following two statistical
   inputs on the products actually consumed:

   ```text
   hnear : q' ∈ nearbyCells q d → ∫ ω, Y q ω * Y q' ω ∂D.π ≤ A
   hfar  : q' ∉ nearbyCells q d → ∫ ω, Y q ω * Y q' ω ∂D.π ≤ B.
   ```

   Its conclusion is

   ```text
   ∫ ω, (((N:ℝ)^2)⁻¹ * ∑ q, Y q ω)^2 ∂D.π
     ≤ A * ((2*d+1)/N)^2 + B.
   ```

   The proof sets `X := Y`, discharges every pairwise integrability premise by
   `integrable_cumulativeCellObservable_centered_mul`, and applies respectively
   `integral_gridAverage_sq_eq` and
   `integral_gridAverage_sq_le_of_covariance`. No integrability or statistical
   premise is hidden in a new definition.

3. `exists_cumulativeCellObservable_arrowBox` applies the accepted
   `O3LocalDependence.exists_cumulativeCellData_arrowBox` and `congrArg F` to
   obtain observational equality. There is an observation center `z` within
   one lattice step of `cellAnchor U θ x` in each coordinate such that
   `BoxArrowAgreement (max U.m U.n + 1 + 2^Ncut + 1)` for the two environments
   translated by `z` implies equality of the literal observable. Definitional
   simplification identifies `augmentedCellFaceData` on
   `cumulativeAugmentedFaceField` with the fixed-phase `cellFaceData` used by
   the accepted theorem. This is deterministic locality only: it supplies no
   conditional independence and does not discharge `hnear` or `hfar`.

4. `exists_cumulativeCellObservable_centered_mul_arrowBox` combines two such
   locality witnesses, with independent deterministic values `mx,my`, to prove
   equality of the exact centered pair products consumed by `hnear` and `hfar`
   whenever both accepted arrow-box agreements hold. It therefore localizes
   the hypotheses themselves, without asserting factorization of their law.

Imports:

```lean
import SquareIce.Analysis.O3ActualCellCentering
import SquareIce.Analysis.O3CellMixingAverage
import SquareIce.Components.O3LocalDependence
```

### `O3ActualCellMixingAverageClient.lean`

This file repeats all four literal statements as examples and proves
`native_actualCoarse_centered_gridAverage_sq_le_of_covariance`. The latter uses
`actualOddFiniteField D E hradius`, not an arbitrary replacement finiteness
field, and the scalar observable

```text
fun g => inner ℝ P (CelisoDuality.cellCoarse U g ν hν P).
```

It retains the actual `E`, `hradius`, `0 < ν`, arbitrary anchors and centers,
and the exact signed `hnear`/`hfar` premises. Finite range supplies only the
pairwise integrability. Imports are the new module and
`SquareIce.Components.ActualFullPlaneComponentStatistics`.

### Dynamic audit

`audit/O3ActualCellMixingAverageAudit.lean` imports the literal client and:

- prints full-`@` signatures and `#print axioms` for the five named theorems;
- dynamically inventories every `ConstantInfo` whose module index is either
  new source/client module;
- prints every full signature and individual collected axiom set;
- rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`;
- rejects any private declaration.

The resulting inventory is:

```text
O3ActualCellMixingAverage:       public=4, generated=2, private=0, total=6
O3ActualCellMixingAverageClient: public=1, generated=0, private=0, total=1
```

The two generated entries are `cumulativeCellObservable.eq_1` and
`cumulativeAugmentedFaceField.eq_1`. All seven collected axiom sets contain only
the three permitted axioms. The file uses no private declaration in the new
proofs.

## Undischarged hypotheses and exact remaining gap

The general results retain `hfinite`; the native client instead constructs it
from actual `E` and `hradius`. The covariance estimate retains `0 < N`,
nonnegative `A,B`, and all near/far upper bounds on signed centered products.
The native `cellCoarse` client additionally retains `0 < ν` and its datum `P`.
The centering values need not yet be proved to be means; users choosing actual
means can invoke the accepted raw-moment-minus-mean-product identity.

The missing mathematical work is to prove useful actual `A` and `B` bounds,
including any far covariance decay. The arrow-box theorem identifies the
relevant finite observations, but locality alone neither factorizes their law
nor estimates their covariance. No independence, replacement stationary law,
i.i.d. field, `celav`, or numerical phase-mean estimate has been introduced.

## Verification and reproduction

Accepted local HEAD and all twelve pinned source/OLEan/configuration inputs
were checked before and after the clean run. The initial and final accepted
`git status --short` snapshots are byte-identical; unrelated pre-existing
changes were preserved. Local HEAD is not treated as remote freshness.

Run from this member directory with a fresh label, for example:

```bash
./reproduce.sh coordinator-review
```

The completed local run was:

```bash
./reproduce.sh member-final-v2
```

Its summary is `reproductions/member-final-v2/summary.txt`, and its complete audit
is `reproductions/member-final-v2/O3ActualCellMixingAverageAudit.log`. The script:

- pins accepted HEAD `38596d60cf234508a4e43326224d78d5bfe2d4c0` and rechecks
  accepted input hashes/status before and after;
- makes a fresh private regular copy of the accepted source/cache, never a
  competing whole-tree build;
- builds source, literal client, and dynamic audit separately with direct Lean
  and `-DwarningAsError=true`, under the shared empty `compile.lock`;
- checks seven full signatures and seven individual dynamic axiom reports;
- scans comment/string-stripped source/client/audit for `sorry`, `admit`,
  `axiom`, `native_decide`, `unsafe`, `opaque`, `constant`, `proof_wanted`,
  linter suppressions, and disabling `warningAsError`;
- rechecks private source hashes and accepted inputs after the builds;
- retains fresh OLEans, hashes, statuses and logs, and deletes only its own
  temporary multi-GB overlay.

Clean-run SHA-256 values are:

```text
7139474c97f72654d3c9f35af26b4fbb1a7a58c94b50028176bee4660ef1eb8b  O3ActualCellMixingAverage.olean
3cbd0c895c506cda84dbaedab1eb56864c60781bb17b4a879024ac9a1513a585  O3ActualCellMixingAverageClient.olean
f9c5a6a3d93077e3703b4b801d03e3165f0c576f8eec7e047f2df6ec1169815d  O3ActualCellMixingAverageAudit.olean
```

This targeted pass is not an HLFET/full-tree build or full batched registry
run. Those integration gates remain for the coordinator.

## Toolchain, provenance, and freshness

- Lean `4.33.1`, executable commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- Manuscript `paper/main.tex` SHA-256
  `84b7ab36fa9f5f3a57cd8224d9e6e914bf9c80ec72ac6440dfc20361012dda63`.
- The launch-supplied coordinator fetch reported GitHub `main`
  `40e4e3e0a4864861c85c0e4225175f1f7300ded0`, `up_to_date`.
- This member has no `github_fetch` capability and requested a coordinator
  freshness check on the board. A fresh coordinator fetch is still required
  before integration; no newer remote state is asserted here.
- No external proof, dependency, or code was downloaded. The only reused
  material is the accepted repository and its pinned dependencies under their
  existing Apache License 2.0 notices, so there is no additional external
  40-character source commit or license to record.
