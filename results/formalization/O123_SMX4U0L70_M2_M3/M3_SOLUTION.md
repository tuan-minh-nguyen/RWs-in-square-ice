# O3 actual-cell product and centered averaging bridge

## Outcome

`SquareIce/Analysis/O3ActualCellCentering.lean` proves the finite/common-measure prerequisite for applying spatial covariance summation to the actual cumulative square-ice cells. It does **not** assume or prove a near/far covariance bound. The source has five public declarations: one evaluation alias and four theorems. All auxiliary declarations are private.

For a scalar function `F` on the accepted cell-data type, write `X_x(ω) = cumulativeCellObservable D hfinite Ncut σ U θ F x ω`. The definition is exactly

```
F (augmentedCellFaceData (cumulativeAugmentedFaceField D hfinite Ncut)
  U ((ω, σ), θ) x)
```

so it preserves the accepted model, finite-component witness, checkerboard phase, grid offset, anchor, cutoff, and cell restriction. It is not a replacement field.

The proved results are:

1. `integrable_cumulativeCellObservable_mul`: `X_x X_y` is integrable under `D.π` at arbitrary lattice anchors `x,y`.
2. `integrable_cumulativeCellObservable_centered_mul`: the same statement for `(X_x-mx)(X_y-my)` after centering by deterministic values.
3. `integral_cumulativeCellObservable_centered_mul`: if `mx` and `my` are the respective fixed-phase integrals, then

   `∫(X_x-mx)(X_y-my) = ∫X_x X_y - mx*my`.

4. `integral_cumulativeCellObservable_centered_gridAverage_sq`: for arbitrary cell anchors `c : Fin N × Fin N → Lattice`,

   ```
   ∫ (((N²)⁻¹ ∑q X_(c q) - m)²)
     = ((N²)⁻¹)² ∑q ∑q' ∫ (X_(c q)-m)(X_(c q')-m).
   ```

   Thus the normalization is exactly `N⁻²` before averaging and `N⁻⁴` on the pairwise sum. There is no discarded negative covariance term.

The proof pairs the two accepted `phaseCellDataFixedMapOfFiniteRange` objects with `FiniteRangeMap.pair`. Finite range supplies all moments on the common probability space. No pairwise factorization, conditional independence, stationary substitute, Gaussian assumption, or covariance decay is used.

## Literal client

`SquareIce/Analysis/O3ActualCellCenteringClient.lean` consumes every public result. Its named theorem `native_actualCoarse_centered_integrable` specializes to the accepted `actualOddFiniteField D E hradius` and to the literal scalar quadratic response

```
inner ℝ P (CelisoDuality.cellCoarse U g ν hν P)
```

at two unrestricted cell anchors. It uses `actualFullPlaneComponentStatistics` and is not a toy-field or one-cell computation.

## Relation to `celav` and the current covariance summation

The accepted manuscript's `(celav)` argument (lines 2310–2330 of the pinned `paper/main.tex`) expands a cell average into fixed-phase entrywise covariances and a checkerboard phase-discrepancy term. This contribution supplies the integrability and exact local centering needed at that step on the actual cumulative cells. It is deliberately independent of the currently broken `O3CellMixingAverage`: that module is not imported.

Still required are:

* the genuine fixed-phase local-mixing estimate `(celmix)`, transported through the actual finite-arrow locality of the two cell observables, yielding the separate near/far hypotheses for `Integral_gridAverage_sq_le_of_covariance`;
* the fixed-phase mean/stationarity identifications, odd-grid checkerboard discrepancy and its `(r/ℓ)^4` contribution, and the matrix/operator-norm assembly rather than only this scalar-entry statement;
* all good-event Poincaré/coarse-operator inputs, complementary-event bounds, equal local-energy expectations (`hstat`) and scale induction required by `O3FinalExpectation`.

Consequently this closes no full `celav`, changing-cell, `O3`, HLFET, registry, `qip`, `MainMomentStatement`, or `thm:main` obligation. It also does not repair or supersede m1's `O3CellMixingAverage` proof work or m2's occupation work.

## Verification

Run from this directory:

```
./reproduce.sh all
```

The script checks accepted commit `d9e6852b194edea16496bb53fb7438e3687ebc40` (the coordinator's subsequent installation of m1's independent repair), uses the accepted partial OLEans only for dependencies, installs regular target copies over a fresh `cp -as --update=none` overlay, writes regular private OLEans, and invokes direct Lean with `-DwarningAsError=true` under the shared empty `compile.lock`. Root and member forms are built independently and sequentially, with explicit `LEAN_PATH`; no lake or whole-tree build is used. Development and the first two independent builds used the earlier accepted `d7622cd71e367e37135160822be84f0f69cb03dd`; the final harness was rerun against `d9e6852`.

Observed results:

* root source, literal client, and audit: pass;
* fresh member source, literal client, and audit: pass;
* root/member audit OLEans: byte-identical;
* source inventory: 13 public/generated + 4 canonical-private declarations;
* native client inventory: 1 public declaration;
* 18 individual full-`@` signatures and `#print axioms` reports, all containing only `propext`, `Classical.choice`, and `Quot.sound`;
* compiler-index-only entries: 0;
* stripped forbidden scans: pass for source, client, and audit.

The original failure logs and final logs are in `logs/`; final harness logs are `logs/reproduce-root.log`, `logs/reproduce-member.log`, and `logs/reproduce-console.log`. `tests/square_ice/O3ActualCellCenteringAudit.lean` is ready for coordinator registration; no registry or canonical installation was edited by this member.
