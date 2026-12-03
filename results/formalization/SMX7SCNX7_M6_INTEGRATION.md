# SMX7SCNX7 m6 — literal `lem:celwide.variance`

Base: `fb1e2a710cc38194c127fc9738c44f14a71ed569` on `main`.
Lean 4.33.1 and the pinned dependencies are unchanged. O4 is untouched.

## Index and factor conventions repaired

The native dyadic band `k` is `(2^k/2,2^k]`, and the manuscript defines
`psi_j=psi_{2^j,2^(j+1)}`. Thus its native band is `j+1`, but its averaging
radius is still `rho_j`, not `rho_(j+1)`. Also, `2^j=dyadicScale(j+1)`, so the
manuscript endpoints use `dyadicScale(n+1)` and `dyadicScale(m+1)`. Identifying
the previous unshifted cutoff with `psi^0` would therefore be mathematically
invalid.

`Analysis/O2CelwideVariance.manuscriptCore` explicitly sums
`eta_{rho_j} * dyadicObservable(j+1)` for `j∈Ico n m`. The identity
`manuscriptCore_eq_shiftedCutoff` reindexes it exactly through
`manuscriptIndices(Ico n m)=Ico(n+1,m+1)` and supports/radii indexed by the
predecessor of each native band. The lower-shell proof is likewise applied at
native level `n+1`; its core logarithm remains `(m-n)*log2`, exactly the
manuscript's `log(rho/R)`.

## Literal variance conclusion

`actual_celwide_variance_real_client` constructs uniform positive constants
`K>0`, `(2K/log2)>0`, `(4*P.mass.toReal²)/(4log128)>0`, thresholds `N₀` and
`M₀>0`. For all endpoints in its quantifier scope satisfying the actual
real-ratio/core/width conditions, the theorem returns a finite zero-atom
nonperiodic measure whose signed real Fourier coefficients represent exactly
the covariance of `manuscriptCore`. Its finite Fourier density is real and
nonnegative from the established Gram representation, not from discarding
negative covariance.

The projected-current trace is equal to the integral of the exact transverse
multiplier. With `celwideDeterministicV ν` defined as half that integral,
positive `c₀` and `C₀` satisfy `c₀*h ≤ V ≤ C₀*h`. This is precisely the
manuscript's `V=(1/2)*mathcalV(psi^0)`. The regularization and Dirichlet
budgets are proved for the corrected manuscript radii, and the large-window
absorption is computed rather than reintroduced as a premise.
`actual_celwide_variance_angular_client` gives the same covariance and bound
entirely through angular characters and the angular multiplier, with no
projection in its conclusion.

## Retained inputs and boundary

The theorem retains `D`, `E`, `hradius`, `hcross`, `S`, `P`, natural `a,s,d`,
`10<E.beta` and every displayed endpoint hypothesis. `P` is the existing
represented full-plane DKKLM input; this package does not construct it or
identify the native-interface constant dependence with the manuscript's
`c1,C1`. It proves the literal `lem:celwide.variance` client, not
`celwide.scalar`, `celwide.correctors`, Proposition `celwide`, `celall`, `qrate`,
QIP, `MainMomentStatement` or `thm:main`.

## Independent and integrated checks

`SMX7SCNX7_M6_COORDINATOR_REPLAY.log` records a fresh independent run: exit 0 in
32.59 s, 701 byte-identical transitive dependency sources and warning-fatal
source/client/audit. The module-index audit covers 57 entries and all
`collectAxioms` results use only `propext`, `Classical.choice`, `Quot.sound`.
Six compiler-artifact entries are limited to the `Finset.image` definition's
specializations/boxed metadata and have no constant signature; this is recorded,
not hidden as a zero-metadata claim. No private declaration occurs.

`BUILD_SMX7SCNX7_M6_TARGETED.log` passes **2,252 local modules**, including the
umbrella. `verification/run-SMX7SCNX7-m6-targeted.log` freshly elaborates the
new audit, selects **1 of 1,384 registered audits**, and scans every one of the
2,252 sources with only the permitted axioms. The explicit imports and unique
registry registration require no umbrella rewrite.

This is a cache-assisted targeted increment, not a new complete registry or
cold build. Hosted CI was not run.
