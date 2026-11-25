# Lean verification performance: overlapping independent audits

## Outcome

The 542-audit pipeline now supports two concurrent Lean invocations by default.
It passed all audits in **653.14 seconds** under `/usr/bin/time` on this four-CPU,
15-GiB VM. All **542 individual audit logs** and the complete combined audit body
are byte-identical to the saved serial sweep. The final verifier lines are:

```text
Verified 542 audits and scanned 746 local Lean source files.
Only propext, Classical.choice and Quot.sound occur in audited declarations.
```

No declaration, tactic, dependency or proof statement was changed for
performance. There were **9,138 permitted axiom groups** and **43 axiom-free
declarations**. Both the root build and complete audit output have no Lean
warnings or errors.

## Measurement scope

The root was `7e96e92185b12c834ec5e8ccc665e2a6548aa991` plus the eight-source
Wave 76 integration, with Lean 4.33.1 and unchanged pinned Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. The root already contained a fully
built cache. New source modules were freshly elaborated, not from-empty; no
`lake clean`, dependency update or upstream artifact rewrite was used.

Profiling used warm dependencies and `LEAN_PATH` beginning with the project
`.lake/build/lib/lean`. An initial profiling command omitted that path and
failed with `unknown module prefix 'SquareIce'`; it was corrected before the
reported measurements. `lean --profile` on
`Probability/RealTimeWalkerTwoStepCrossMoment.lean` then showed importing as the
predominant phase rather than proof tactic execution:

| measured phase | warm result |
|---|---:|
| import | 1.85 s |
| tactic execution | 139 ms |
| typeclass inference | 264 ms |
| interpretation | 216 ms |
| `.olean` serialization | 146 ms |
| wall clock | 2.93 s |

The corresponding audit uses a narrow import already, so replacing its import
would not remove this dependency cost. The significant cost is repeated
per-file loading in the registered-audit driver, not a demonstrated expensive
new theorem proof. No unrelated proof term was rewritten for a marginal gain.

## Controlled comparison

Each invocation was:

```sh
lean --profile tests/square_ice/RealTimeWalkerTwoStepCrossMomentAudit.lean
```

Three paired repetitions compared serial execution with two overlapping
processes. The two-process pair times were measured against the two usual serial
invocations, with output sent to separate files and the same project `LEAN_PATH`.

| quantity | median |
|---|---:|
| serial single process wall time | 2.265 s |
| serial pair wall time | 4.533 s |
| overlapping pair wall time | 2.460 s |
| pair speedup | **1.843×** |

Ranges for the second timing were 2.443--2.491 seconds; all six collected
single-process times were 2.250--2.296 seconds. Runs succeeded with the same
audit output. The exact measurements are preserved in
`verification/audit-two-worker-comparison.json`.

Single-process GNU-time peak RSS appeared around 6.8 GB, so parallelizing
without measurement would have been unsafe. Samples from `/proc/<pid>/smaps_rollup`
during the overlap showed combined at most 2.735 GiB RSS, of which approximately
1.916 GiB was shared-clean and 58 MiB anonymous. This explains why two workers fit
on this host despite large nominal process peaks. The sampled values are not a
proof of a universal memory bound or of safety at arbitrary worker counts.

## Full change and validation

The driver gained `--jobs N` with default 2 and explicit `--jobs 1` serial mode.
A small thread pool launches the same `lean` command for each independently
named audit. Per-file log paths are unique. The combined output is emitted in
**registration order**, not completion order, so concurrency does not scramble
the record. Every axiom group is still checked, and the source scan is unchanged.

The complete command was:

```sh
/usr/bin/time -f 'elapsed=%e user=%U sys=%S maxrss_kb=%M' \
  python3 scripts/verify_square_ice_additions.py --jobs 2 \
  > results/formalization/verification/run-746-jobs2.log 2>&1
```

Its resource record was `elapsed=653.14 user=834.71 sys=478.33 maxrss_kb=7101196`.
The parent max RSS is not a combined-memory measurement. All checks above passed
at this exact scope. The complete default command was then chosen to exercise
more resource-heavy historical audits too, not just the controlled example.

The earlier Wave 76 root-build-plus-serial-audit call took 1244.555 seconds.
That scope includes the initial build and differs from the timed 653.14-second
**audit-only** run, so their ratio is not quoted as a controlled speedup. The
matched two-process estimate is the appropriate timing comparison. A fresh full
run of `--jobs 1` after this implementation change was not separately timed;
serial output equivalence was established using the actual serial 542-audit
sweep completed before the scheduling change, followed by byte comparison after
the two-worker sweep.

## Remaining limits

- Candidate compilation and auditing remain cache-assisted; this is not a
  measured from-empty build speedup.
- Two workers were tested on this machine. Do not increase worker counts without
  new memory and contention measurements; `--jobs 1` remains available under
  memory pressure or on smaller machines.
- Reported times include the full 542 audits once. Build critical-path time,
  theorem-level optimizations and end-user computer performance were not measured.
- The positive-U/T J1 measurability gap and every principal mathematical target
  remain open; faster verification does not change proof coverage.
