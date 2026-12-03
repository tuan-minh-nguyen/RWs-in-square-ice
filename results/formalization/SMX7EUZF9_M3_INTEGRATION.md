# SMX7EUZF9 m3 integration — regularization and Dirichlet budgets

Parent: `9a4b3292ecd773f93c6375889529e10a157881b2`. O4 is untouched.

## Exact bounded mathematics

`Analysis/O2NativeCelwideRegularizationBudget` proves both analytic inputs to
the existing native logarithmic client rather than assuming them.

* The unaveraged minus regularized field is expanded as a signed weighted sum
  of translation differences. `10 < E.beta` gives a geometric residual norm
  bound and cutoff-uniform squared defect
  `δ=((2√F)/(1-√ρ))²`, valid for arbitrary nonnegative weights with unit sum.
  No residual cross term is dropped or declared nonnegative.
* The actual spectral Dirichlet term is derived from finite-translation
  covariance as the two axes' squared negative-step translation masses.
  Explicit averaging kernels, the floor-radius comparison and summable dyadic
  amplitudes then give `∫λ ≤ 2B²`, with
  `B=3200*sqrt K₀*dyadicRateSum(a)` and the native band second-moment uniform
  cap `K₀`. No separate Dirichlet smallness is assumed.
* The same actual spectral measure carries the covariance trace and original
  transverse inequalities. The client proves
  `2δ+(∫λ)/4 ≤ combinedErrorConstant E.beta K₀ a` and the literal squared
  approximation defect, not merely a named replacement assumption.

`Analysis/O2NativeCelwideRegularizationBudgetClient` supplies direct and
eventual-radius consumers of `exists_native_fixedRatio_transverse_linear_client`.
They retain the actual model/coherence interfaces, `10<E.beta`, explicit weight
normalization, positive shell constant, original unaveraged fixed-ratio shell
moments and the last large-window inequality. No `hclose` or `herrors` premise
remains. This is still not `celwide.variance`, `celwide`, QIP or main theorem:
localization and its unaveraged shell moment remain unproved.

## Independent reproduction and integrated checks

`SMX7EUZF9_M3_COORDINATOR_REPLAY.log` exits 0 in 16.47 s, with warning-fatal
source/client/fullSquareIce client/audit and forbidden scans clean. All
**42+9=51 public/generated** signatures and axiom collections pass; no private
or metadata-only entries were omitted.

Only the client's bare import and audit module identifiers were rewritten to
full `SquareIce.Analysis.*` names. Mathematical declarations are unchanged.
`BUILD_SMX7EUZF9_M3_TARGETED.log` freshly elaborates source, client and
umbrella: **2,230 modules**, three fresh elaborations, exit 0 in 11.73 s and
7,538,644 KiB peak RSS with dependency-aware caches.

`verification/run-SMX7EUZF9-m3-targeted.log` passes **1 of 1,372 unique
registered audits**, scans all **2,230 sources**, and confirms only
`propext`, `Classical.choice` and `Quot.sound`. This is targeted cache-assisted
checking, not a new complete registry or hosted CI.
