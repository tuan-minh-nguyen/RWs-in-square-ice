# Finite-range tiled potential and physical cell flux

Source files integrated in the global umbrella:

- `SquareIce/InfiniteVolume/StationaryCellTrial.lean`
- `SquareIce/InfiniteVolume/StationaryCellFlux.lean`

The first is reused from the unfinished `smwqrqb3i/m3` direction. The second
was repaired and submitted in `smwqsekxl/m1`, then independently rebuilt and
accepted after checking all four previous elaboration failures.

## Verified construction

`FiniteRangeMap` provides measurable arbitrary maps on finite-range data and
bounded `Lp` representatives over finite measures. `FiniteRangeFaceField` is a
bounded finite-range face field with exact environment translation covariance;
it is deliberately not the unanchored full height.

The code constructs the independent uniform `ZMod` grid offset, proves its
product with the stationary environment is translation invariant, chooses the
literal cell primal minimizer, and builds its physical potential and physical
flux. It proves the physical cell mean, the celflux/corrector-flux mean in the
separate existing normalization, and their integral versions.

The tiled potential uses the actual zero-boundary potential in the cell
containing a lattice vertex. It proves its local restriction, vanishing on
every grid boundary, exact translation covariance, and real/complex `Lp`
representatives.

The physical flux uses the actual minimizing `localFlux`, not
`localCorrectorFlux`. Every interior tangential edge contributes coefficient
one; a seam consists of exactly two incident cell contributions, each with
coefficient `1/2`. The source proves both cases, exact joint `L²` covariance,
and the physical per-cell expectation

```text
∫ datumMean (localFlux (fieldCellFaceData G U a x) P) = P.snd
```

over the actual independent environment/offset law.

## Explicit boundaries

This per-cell mean is not an assertion that each individual glued bond has
scalar expectation `P.snd i`. No divergence-free gluing theorem, offset energy
identity, stationary Poincaré moment, omitted-stream control, `celres`,
small-mass response, or `thm:main` is claimed.

The verifier at `.ultramath/smwqsekxl/m1/verify.sh` rebuilt both modules and
reported 25 standard-axiom-only results. No placeholder or extra axiom was
accepted.
