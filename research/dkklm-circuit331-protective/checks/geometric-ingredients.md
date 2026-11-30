# Checked bounded geometric ingredients

Scope: deterministic intermediate/radial/highest-envelope geometry and its
actual reference clients. No probability estimate or QIP claim is made.

Read the exact exported statements before accepting:

- `IsRadialArm.exists_easyCrossingWithin`: an arbitrary continuous arm from an
  inner square to a twice-radius boundary has a subsegment in one of four
  rotated cells with exact easy-side contacts, retaining configuration support.
  No RSW probability is claimed.
- `IntermediateLevelCircuitFamily.nested_of_outer_vertex` and its supporting
  level/disjointness theorems: nesting follows from genuine disjoint traces,
  a common interior point and one outer vertex incidence. The construction of
  the entire 44-circuit family from low/high input is still missing.
- `globalUpper` and `exists_greatest_monotoneSignedTrace`: geometric maximum
  only over actual progress-monotone trace paths. `no_positive_monotone_trace_normalized`
  proves monotonicity is not universally removable, so it is not renamed as a
  general highest path. Shared-splice freshness is retained explicitly.
- `smallScaleCircuit_*`: uniform diamond shape, annulus support, budget and
  actual winding, including odd centres. Its literal negativeCircuitPreimage
  membership still uses explicit polar-interior and actual configuration-open
  evidence, which is distinct from a probability bound.
- `AdaptiveGeometry` exterior scar/fibre containment and positive conditioning
  geometry: support conditions are preserved; maximal exterior prescriptions
  are not claimed to be nonvacuous or highest-adaptive.

Verification: focused warning-fatal source elaboration and full module audits.
Counts 50, 50+9, 180, 281 and 23 respectively. The exact arm enumeration
(115712 arms), monotone envelope maximum pairs (1398100), and diamond/center
checks were rerun independently. The final serial root registry passed 1733
sources and 1104 audits with only the permitted standard axioms.
