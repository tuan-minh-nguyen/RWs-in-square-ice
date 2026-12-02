# Recovered flattened-Poincare full verification

Source commit: `298db2fffd2ebb63e4c5a0b8f699f3b62e0d616e`.
This checkpoint adds the late m6 flattened finite-index/restriction transport,
global fine-cell Poincare, polynomial cutoff and actual-dual-gradient clients.
The intermediate local scale inequality remains; no full celdec or global O3
result follows.

The exact-cache two-worker HLFET build passed with **1955 local modules**
already valid. The full batched verifier exited 0 in **21m51.97s**:
**1226 audits**, **1955 scanned Lean source files**, only `propext`,
`Classical.choice` and `Quot.sound`; 1026 safe audits in 33 bundles plus 200
independent audits; 238 Lean invocations; no bundle replays; 864 byte-identical
reference logs with five independent repairs; 362 additional fresh audits.

`verification/run-SMX5A1VG5-full.log.xz` is the complete final log;
`run-SMX5A1VG5-recovered-summary.log` is the short receipt.
`SMX5A1VG5_RECOVERED_COMPRESSED_LOGS.tsv` records decompression hashes for 14
large logs. `SMX5A1VG5_RECOVERED_FULL_VERIFICATION.sha256` has one evidence
entry for every registered audit.

The first two audit-version failures concerned an overly restrictive authored
inventory and eight compiler-internal artifacts. The final inventory audits 30
inspectable declarations (22 public/generated and 8 private) and explicitly
logs the eight `_boxed`/`_redArg` artifacts without `ConstantInfo`. There is no
sorryAx or other nonstandard axiom. Full details are in
`SMX5A1VG5_M6_RECOVERED_INTEGRATION.md`.

Remote `main` remains unchanged. Development cleanup, external Jordan/parent
assembly, backward maximal control, qequ/qtail, genuinely small far covariance,
changing-cell scale recursion, cache-free final verification and final push to
main remain open.
