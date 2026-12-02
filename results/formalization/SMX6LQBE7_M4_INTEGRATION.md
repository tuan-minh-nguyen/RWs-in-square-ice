# SMX6LQBE7 m4 integration — intermediate-family scale obstruction

Parent: `21199e106667e11f16e7d598e4a3bc02d859c15c`.
The third accepted package adds two canonical torus-limit modules and one
dynamic registered audit. It proves exact necessary radius conditions for the
literal intermediate circuit family and a matching threshold on one radial
model. **It does not prove the missing positive count or refute DKKLM.**

## Geometric obstruction

`exists_mem_snd_eq_of_mem_boundedComplementInterior` shows that every signed
agreement circuit surrounding its seed has a vertex at the seed's horizontal
coordinate. Nonzero winding supplies an edge with nonzero winding summand.
Its diagonal-unit trajectory forces an endpoint at that coordinate. The
existing planar polygon bridge returns an original list vertex, so this is
not a box-only or approximate-axis statement.

At such an axis witness, one-Lipschitz height difference is exactly bounded
by horizontal lattice distance. Hence any surrounding exact-level circuit
has a witness with `|k - h seed| ≤ latticeRadius`; inclusion in the native
outer centred face box gives the same bound with outer radius `R`. Applying
it to each member of the literal intermediate family yields

$$|12+2i-h(\mathrm{seed})|\le R.$$

At index 43 the level is 98. With `h seed=0`, a family therefore requires
$98\le R$. The axis contact is essential to avoid a spurious extra factor of
two; arbitrary vertices would prove only a weaker displacement bound.

## Count and native instances

If every member of a planar fibre has $R<|98-f(\mathrm{seed})|$, then the
literal `intermediateLevelFamilyEvent` is empty and its `Nat.card` is zero.
With the established finite and nonempty planar fibre premise, imposing
`δ*card(fibre) ≤ card(event)` consequently forces `δ=0`. No positive sector
probability or uniform counting constant is hidden in this argument.
Specialization computes the exact origin gauge values: `R<98` in the false
origin gauge and `R<96` in the true two-unit gauge.

The existing radial family is enlarged only in its outer box, preserving all
44 original circuits, levels, inner radii and Jordan witnesses. It gives every
$R\ge98$, while the general obstruction gives the converse. Therefore

$$\operatorname{Nonempty}(\mathrm{IntermediateLevelCircuitFamily}
  \operatorname{radialHeight}\;0\;6\;R)\iff 98\le R.$$

This equivalence is specifically about `radialHeight` at seed zero and inner
radius six; it is not a necessary-and-sufficient criterion for other heights,
gauges or domains. The actual negative radial circuit also has an explicit
horizontal-axis vertex. Independently, on the real period-32 flat false-gauge
fibre with outer radius 97, the literal normalized count premise collapses
to `δ=0`.

These are direct native obstruction checks: they say that an arbitrary small
annulus cannot host this exact-level family and cannot support positive
counting constants, not that large-scale DKKLM statistics fail.

## Remaining work

Open are the positive 44-level count, the ordinary $h\ge100$ and low $h\le10$
surrounding circuits, their IVT/level-set circuit extraction, prescribed
planar-fibre/domain probability transport and a uniform positive delta.
This is not a replacement for DKKLM Lemma 16.5, the accepted cited DCKMO
applications, parent geometry, O1--O3, `qip`, `MainMomentStatement` or
`thm:main`.

## Verification

The coordinator read both full mathematical sources and the reproducer, then
reran the package. `SMX6LQBE7_M4_COORDINATOR_REPLAY.log` passed in about 43
seconds with exact BASE/pins, canonical shared lock, package/source scanner
and fail-closed link oracles, regular canonical candidate copies and real
state copy, fresh warning-fatal main/client/audit/root elaboration, and
unchanged tracked sources and 2,122 cached OLEans.

The complete inventory is **34 entries**: 19 source entries (17
public/generated and 2 canonical-private), and 15 client entries (15
public/generated, including 2 metadata-only artifacts). All 34 receive
individual axiom checks; all 32 full signatures and both metadata-only
reports are retained, with no unavailable attribution and only `propext`,
`Classical.choice` and `Quot.sound`. Sources and audit match the accepted
package byte-for-byte.

`BUILD_SMX6LQBE7_M4_TARGETED.log` freshly elaborates both new modules and the
aggregate, giving **2,125 modules**.
`verification/run-SMX6LQBE7-m4-targeted.log` selects this scale audit and the
previous matrix-mixing audit: **2 of 1,326 unique registered audits**, scanning
all 2,125 local sources with permitted axioms only. The dynamic reports are in
`verification/DKKLMIntermediateLevelScaleAudit.log`.

This is a targeted, cache-assisted checked obstruction, not a full-registry
gate, a positive counting theorem or a completion of O1/O2/O3.
