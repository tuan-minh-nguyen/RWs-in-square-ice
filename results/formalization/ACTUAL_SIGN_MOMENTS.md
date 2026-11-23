# Actual flip-conditioned sign and level-line moments

## What is proved

`ActualSignMoments.lean` closes the law-identification gap between the actual
finite component-flip ensembles in `Components/SignLaw.lean` and the Boolean
Rademacher calculations in `Components/LevelLineCost.lean`.

The main lemma is

```lean
FiniteSignAction.expect_comp_sign (D : Data ι Ω) (f : (ι → Bool) → ℝ) :
  (𝔼 h : Ω, f (D.sign h)) = (𝔼 s : ι → Bool, f s)
```

under `[Fintype ι] [Fintype Ω] [Nonempty Ω] [DecidableEq ι]`.
Thus the uniform pushforward of the actual sign map is the uniform Boolean
product law for **every** real observable, not just for complete sign-fiber
indicators.

The proof fixes a reference sign vector `s₀`.  The flip-between construction
makes every sign fiber equinumerous with the `s₀` fiber.  If its cardinality
is `q`, summing `f` over sign fibers gives

`∑ h, f (D.sign h) = q * ∑ s, f s`.

The independently proved cardinality identity gives
`card Ω = 2^card ι * q`.  Nonemptiness and `exists_sign` imply `q > 0`, so the
two denominators cancel exactly after normalization.

This immediately gives `expect_sign_band_zero`, `expect_sign_band_sq`, and
`expect_sign_band_mul`.  In particular, a signed band has exact second moment
`ComponentSigns.energy`, and cross moments retain only shared indices.

For an actual `HeightEnsemble E`, `cast_sign_eq_componentSpin` proves that the
Boolean sign used by the action is literally the odd spin of the normalized
square-ice height at its marked seed.  The real statistic
`actualSpinBand s a h = ∑ i ∈ s, a i * E.sign h i` therefore has, after
conditioning on the complete selected-spin field `g`,

* mean zero;
* second moment `∑ i ∈ s, (a i)^2`;
* cross moment with another band `t,b` equal to
  `∑ i ∈ s ∩ t, a i * b i`.

These are the theorems `conditional_actualSpinBand_zero`,
`conditional_actualSpinBand_sq`, and `conditional_actualSpinBand_mul`.

`conditional_even_levelLineSignCost_sq` specializes to `k` marked components:

`𝔼 h, (2 * ∑ i : Fin k, sign(h,i))^2 = 4*k`.

Finally, `conditional_levelLineCostPath_height_even_sq` transports this to
the actual height of a supplied `LevelLineCostPath`.  Its hypothesis `hcost`
says only that the path's first `k` costs are the actual marked odd spins.
From the proved recurrence `height_even`, the path height at depth `2k` is
exactly twice that sum; no moment or independence is assumed for the path.

## Exact residual hypotheses

* The observable ensembles are the existing finite `HeightEnsemble` values:
  actual normalized heights, finite marked complementary components,
  separation, and closure under deterministic flips are fields of that
  structure, not new probability hypotheses here.
* Each conditioned moment theorem requires a finite decidable index type and
  `[Nonempty (E.condition g).Config]` for its selected-spin conditioning `g`.
  No nonemptiness is claimed for an arbitrary `g`.
* The height-form theorem additionally takes a path `P h` for each conditioned
  configuration and the identification `hcost` of its first `k` costs with
  the actual marked odd spins.  The path's local recurrences and `±1` costs are
  supplied by the existing `LevelLineCostPath` structure.
* Classical finite types are used; the proof does not add measurability or a
  measure-theoretic stationarity assumption.

Nothing beyond those inputs is hidden as a conclusion-shaped hypothesis.

## Deliberate omissions

This is not a proof of the DCHLRR full-plane sign representation, nested
external-boundary geometry, general torus realization of a `HeightEnsemble`,
Bsym `|h|`-FKG, RSW/quadratic-arm bounds, rectangle crossing tails, DKKLM
limit uniqueness, or logarithmic/full-plane height variance.  It does not
claim that an arbitrary supplied path is a geometric root path of the square
ice height: that identification remains in `hcost` and is stated explicitly.
It also does not assert odd-depth or higher moments; the general pushforward
lemma is the tool for deriving them from any subsequently proved Boolean
moment identity.

## Verification

From this directory (`<swarm>/<member>` is `smwq5xng9/m7`):

```bash
export LEAN_PATH="$PWD:$PWD/../../../.lake/build/lib/lean:$LEAN_PATH"
lean -o ActualSignMoments.olean ActualSignMoments.lean
lean ActualSignMomentsAudit.lean | tee ActualSignMomentsAudit.log
rg -n '^\s*(sorry|admit|axiom)\b' ActualSignMoments.lean ActualSignMomentsAudit.lean
```

Both Lean commands pass.  The `rg` placeholder scan has no matches.  The audit
prints only `propext`, `Classical.choice`, and `Quot.sound` for every exported
key theorem; there are no custom axioms, `sorry`, or `admit`.
