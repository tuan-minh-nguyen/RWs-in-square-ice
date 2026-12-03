# SMX79JSQ9 m3 integration — adaptive absolute ordered kernel

Parent: public `main` `c7220f08527f42daf6e41acf74e3e1685237baca`, which
already contains the targeted m5/m8 canonical-mean and fair-celstart package.
The active members' pinned base in `.scratch/main-o123-next6-integration` is
unchanged.

## Exact bounded mathematics

`Probability/RaySpinkaAdaptiveAbsoluteOrderedKernel` constructs a genuine
conditional ordered joint law after a Step-1 revelation. It keeps one
correlated pair from `planarAbsoluteOrderedPMF`, reordered as dominant first
and dominated second, and then samples both signed heights uniformly on the
literal signed fibres over that same absolute pair.

The proved absolute marginal weights are `card fibre/card SignedHom`, and
`bind_uniformFiberPMF` reconstructs the uniform signed laws. Consequently
`planarSignedAbsoluteOrderedPMF_map_fst` and `_map_snd` are the exact uniform
`SignedHom` current laws, while support satisfies `|h'|≤|h|` pointwise. This is
not an independent product and does not use the old universal domination over
all surviving first heights.

The Step-1 mixture `stepOneAbsoluteOrderedLaw` retains the revelation, has the
exact mixtures of current first and second signed laws, and preserves order on
each supported charged sample. Its boundary families are explicitly already
shifted current data, so no false absolute-shift invariance is asserted.

`Client.exists_commonZeroHeightPair_of_mem_support` applies the construction
to one supported ordered sample and a genuine zero outermost circuit. It
returns the common-zero splice and height and mod-three agreement throughout
the requested current interior. The remaining A1 task is to identify the
`low`/`high` boundary families with the actual selected current laws and carry
them through the recursion. A2's stopped-law return and protected scale gate,
A4–A6, the second resample, all cell targets, QIP and the main theorem remain
open.

## Independent reproduction

The coordinator replay is `SMX79JSQ9_M3_COORDINATOR_REPLAY.log`. It exits 0 in
17.77 s after fresh warning-fatal source and client elaboration, replaying the
full 1,992-import BASE+2 aggregate, comparing direct and aggregate audit logs
byte-for-byte, and checking all **55** full signatures and axiom reports.
There are 54 source declarations plus the downstream client. Only `propext`,
`Classical.choice` and `Quot.sound` occur. Baseline source hashes are unchanged.

The three integrated files are byte-identical to the accepted submission:
source `ad07f4d4…`, client `becdceb9…`, audit `bcf2c40c…` (full hashes in
`SMX79JSQ9_M3_INTEGRATION.sha256`).

## Integrated targeted checks

`BUILD_SMX79JSQ9_M3_TARGETED.log` freshly elaborates the two new modules and
the umbrella with warnings fatal. It reports **2,210 modules**, three fresh
elaborations, exit 0 in 13.84 s and 7,519,136 KiB peak RSS using the
cache-assisted dependency-aware builder.

`verification/run-SMX79JSQ9-m3-targeted.log` passes **1 of 1,362 unique
registered audits**, scans all **2,210 sources**, and confirms only the three
permitted axioms. The simple #check/#print-axioms audit was bundled once; no
bundle replay was needed. This is a targeted cache-assisted checkpoint, not a
cold build, new complete 1,362-audit registry, or hosted CI result.

The obligation register now distinguishes the constructed support-aware
ordered law from the still-open adaptive law identification and probability.
O4 was not resumed.
