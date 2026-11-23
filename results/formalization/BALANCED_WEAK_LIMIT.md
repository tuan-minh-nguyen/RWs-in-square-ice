# Balanced weak clusters and exact winding conditioning

`SquareIce/TorusLimit/BalancedWeakLimit.lean` extends the actual one-sided
DKKLM-balanced torus laws defined in `BalancedConditioning.lean`. It proves
translation and global-reversal invariance, existence of stationary
reversal-invariant weak cluster points, centering of fixed normalized-height
differences, and convergence of their second moments along the defining
subsequence.

The exact finite-volume comparison is

```lean
zeroWindingProbability_eq_cond_balancedProbability (k : ℕ) :
  (zeroWindingProbability k : Measure Environment) =
    (balancedProbability k : Measure Environment)[|
      horizontalPeriodZero (2 * (k + 1))]
```

Here `horizontalPeriodZero n` is the literal full-plane cylinder event that
normalized height vanishes across one horizontal period. On the `n`-periodic
lift it is exactly the remaining `ZeroHorizontalWinding` condition. The proof
uses the existing finite conditional tower and a general
pushforward/conditioning-on-a-preimage identity.

## Scope

These are balanced-sector weak **clusters**, not a uniqueness or full-limit
result and not an identification with the DKKLM Gibbs measure. No Gibbs/DLR
property, isometry invariance, conditioning-limit interchange, or transfer of
DCHLRR bounds between the balanced and both-zero-winding sectors is asserted.
The moment-limit helper transfers eventual bounds only when those bounds are
supplied for the balanced moments themselves. No consequence for `thm:main`
follows by itself.

## Verification

An independent Lean 4.33.1 check of the submitted file succeeded. The
integrated audit `tests/square_ice/BalancedWeakLimitAudit.lean` checks ten
central declarations; the complete project build and audit runner record the
current integration. Only `propext`, `Classical.choice`, and `Quot.sound` occur
in those declarations. There is no `sorry`, `admit`, or custom axiom.
