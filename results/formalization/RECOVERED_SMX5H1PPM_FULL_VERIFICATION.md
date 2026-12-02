# Recovery checkpoint full verification

Source commit: `5a7cba44fc7b35cf33f19b91019c70d17973511a`.
Lean 4.33.1; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The HLFET exact-cache build with two workers passed with all **1,980 modules
valid for the exact cache key**. All three newly recovered modules had also
been freshly elaborated in isolated reproduction and in the canonical targeted
build. This is not a cold or cache-free build.

The complete batched registry exited 0 in **26m38.31s** with **257 Lean
invocations**. It executed **1,245 audits**, scanned all **1,980 sources**,
and used no axiom other than `propext`, `Classical.choice`, `Quot.sound`.
Of these audits, 1,026 safe audits ran in 33 bundles and 219 ran independently;
no bundle fallback was needed. All 864 reference-covered recovered logs were
byte-identical to their independent references after five required independent
replays; 381 additional fresh audits had no such reference.

Compressed full log: `verification/run-RECOVERED-SMX5H1PPM-full.log.xz`.
Its decompressed SHA-256 is
`295efe8c84d12d385205a0e1afdf6e293d7459fe5db2130968e0383fa4fb2be6`.
`RECOVERED_SMX5H1PPM_FULL_VERIFICATION.sha256` has an entry for all 1,245 audits,
hash-verified. Large-log treatment and preservation of pre-existing compressed
artifacts are recorded in `RECOVERED_SMX5H1PPM_COMPRESSED_LOGS.tsv`.

`RECOVERED_SMX5H1PPM_M1_M3_M4.md` records the precise boundary:
finite-horizon original left-limit finite-path product and filtration;
exact fixed-offset celstart datum/old-response/log-width/fourth-energy
clients; and the concrete innermost radius-one component’s radius-two Jordan
and dual-edge identification. The left-limit audit has 52 declarations plus
13 explicitly logged compiler index-only entries; celstart has 10 authored
and 10 generated declarations. The Jordan audit covers 219 module entries,
including 43 canonical-private declarations and 19 explicitly labelled
artifacts without ConstantInfo.

The changing-cell replay guard failed on its incorrect expectation of 10
rather than 20 declarations; this was repaired in canonical dynamic auditing,
not by hiding generated declarations. Two cosmetic Jordan cleanup attempts
were rejected and their failure logs retained. The final restored Jordan source
emits 34 non-fatal style warnings (28 unused simp arguments and six
unnecessary sequencer warnings). They are recorded, not disabled or suppressed.

This checkpoint does not construct the full original backward maximal
estimate, actual changing-cell recursion, arbitrary-cycle external Jordan
uniqueness, nonperiodic phase action, full qmom/qcur, QIP,
`MainMomentStatement`, or `thm:main`. The three recovered directions are not
counted as accepted swarm directions. `main` and the preserved O4 workspace
are unchanged. No cache-free final release is asserted.
