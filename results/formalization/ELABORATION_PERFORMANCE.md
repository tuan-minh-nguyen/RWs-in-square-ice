# Lean elaboration and verification performance

## Status

The performance edits below are fully validated for the current tree. The
six `smx22dvyc` packages were integrated as
`e968fb70a0145e00001a221053fdf3717ad12c09` and confirmed on GitHub `main`.
That checkpoint passed 1,700 modules and 1,078 cache-free audits. The import
changes and all required downstream import repairs subsequently completed a
full 1,700-module rebuild and the final 1,078-audit registry. The best final
audit time is **2:59.46**, with every recovered log byte-identical to the
reference. No theorem statement, definition, or proof body was changed for
performance.

Machine and pins: 4 logical CPUs, 15 GiB RAM, no swap; Lean 4.33.1/compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`; Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. All runs used the existing built
`.olean` caches; no dependency or project build was cleaned. Unless stated
otherwise, one additional measurement process ran beside the serial registry,
so absolute timings include that reproducible background load. The same
background conditions apply to each displayed A/B pair.

## Where the 43 minutes goes

The first `smx22dvyc` integration took 26 seconds for its incremental build
(19:26:10--19:26:36 UTC) and 42 minutes 41 seconds for the 1,078-audit serial
registry (19:26:36--20:09:17 UTC). Verification, not source elaboration,
therefore dominates that checkpoint.

A small audit has almost pure startup/import cost:

| Target | Full audit (seconds) | Identical imports, checks removed (seconds) |
| --- | ---: | ---: |
| `ActualFiniteGreenKuboAudit` | 2.312, 2.347 | 2.331, 2.345 |
| `DKKLMCircuitBoundReductionAudit` | 4.025, 4.022 | 2.391, 2.363 |
| `IntegratedAudit` | 13.750, 13.981 | 2.564, 2.522 |

The first file is therefore dominated by repeated process/import setup. The
other two have meaningful `#check`/axiom-collection work on top of that setup.
There is also a heavy tail, but it does not explain the total: early serial
files consistently take about 2.28 seconds each. A running audit used one CPU
at approximately 98%, so serial execution leaves three logical CPUs unused.

Forty-two project files directly import whole `Mathlib`. The small example's
16-module local import closure contains four such gateways:
`Environment/Finite`, `Analysis/FiniteResolvent`, `Analysis/FinitePoisson`,
and `Probability/PoissonClock`. This unnecessarily reconstructs the large
import environment in every separate audit process.

## Two-worker measurement

The eight first registered audits were run under matched warm-cache
conditions using the same `lean` invocation and per-file capture as the
registry:

| Execution | Run 1 | Run 2 |
| --- | ---: | ---: |
| one worker | 19.267 s | 19.582 s |
| two workers | 9.785 s | 9.877 s |

Two workers essentially halve wall time in this sample. Full optimized-registry
measurements appear below; these eight measurements alone are not used as the
whole-suite claim. `/usr/bin/time` reported roughly 6.3--6.7 GiB maximum RSS per
process for these small imports. Those maxima are not naively additive:
Lean's file mappings share pages. They nevertheless justify retaining a
configurable worker limit and not assuming that four or eight processes are
safe by default.

## Import narrowing: private candidates

The installed `minImports` linter was run in untracked copies using
`#import_bumps`. Its recommended replacements were then compiled without the
linter. The validated candidate edits are:

- `SquareIce/Environment/Finite.lean`: replace `import Mathlib` with
  `Mathlib.Tactic.LinearCombination`, `Mathlib.Algebra.BigOperators.Fin`,
  `Mathlib.Algebra.Group.Translate`, and `Mathlib.Algebra.Order.Star.Real`.
- `SquareIce/Analysis/FiniteResolvent.lean`: replace it with
  `Mathlib.RingTheory.Perfection`, `Mathlib.Analysis.CStarAlgebra.Classes`,
  `Mathlib.Analysis.InnerProductSpace.Basic`,
  `Mathlib.Analysis.LocallyConvex.SeparatingDual`,
  `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, and
  `Mathlib.Analysis.Normed.Operator.Banach`.
- `SquareIce/Probability/PoissonClock.lean`: replace it with
  `Mathlib.Analysis.SpecialFunctions.Exponential`,
  `Mathlib.Algebra.Order.Star.Real`, and
  `Mathlib.Analysis.Normed.Lp.ProdLp`.
- `SquareIce/Analysis/FinitePoisson.lean`: remove only `import Mathlib`.
  Its remaining local imports already provide the required declarations and
  tactics. This file alone shows no timing improvement until its dependencies
  are narrowed; that negative result is retained rather than hidden.

Repeated direct source-elaboration measurements:

| Source | Baseline (seconds) | Narrowed (seconds) |
| --- | ---: | ---: |
| `Environment/Finite` | 3.38; 3.35, 3.27 | 1.48; 1.52, 1.63 |
| `Analysis/FiniteResolvent` | 6.70; 6.62, 6.60 | 4.01; 3.96, 3.91 |
| `Analysis/FinitePoisson` alone | 5.43, 5.62 | 5.37, 5.63 |

All variants compiled without output. These are direct measurements of both
importing and their existing proofs, not heartbeat or timeout changes.

## Combined downstream experiment

All four narrowed sources were serially compiled to their proper module paths
in a private symlink overlay of the verified canonical build. Base artifacts
were never modified or hard-linked for writing. The combined narrowed overlay
also reduced `FinitePoisson`'s own build to 3.14 seconds.

Three matched runs of the real `ActualFiniteGreenKuboAudit` then gave:

| Environment | Run 1 | Run 2 | Run 3 | Approximate peak RSS |
| --- | ---: | ---: | ---: | ---: |
| canonical imports | 2.42 s | 2.40 s | 2.48 s | 6.7 GiB |
| four narrowed gateways | 1.15 s | 1.14 s | 1.14 s | 3.2 GiB |

The baseline and narrowed audit outputs compared byte-identically with `cmp`.
Thus this isolated example saves about 52--54% of audit wall time without
changing the reported signatures or axioms. It is only one client, not a
whole-suite estimate. The overlay deliberately reused existing dependent
artifacts, so it did **not** establish that downstream sources were free of
hidden transitive imports. The subsequent canonical rebuild correctly exposed
those dependencies; the explicit consumer repairs and complete rebuild are a
separate validation step, not something this overlay proves.

## Incremental audit driver

`scripts/verify_square_ice_additions_cached.py` is a separate development
runner. It reads the single canonical `AUDITS` list, computes each audit's
source-plus-transitive-local-import fingerprint, and keys the cache on that
fingerprint together with Lean version, `LEAN_PATH`, Lake configuration,
manifest, toolchain, both verifier sources, and the previous log's SHA-256.
State lives under `.lake/build`, not in Git.

A cache hit still re-parses the log for placeholders and forbidden axioms;
every run still performs the textual placeholder/unsafe scan of all local
sources. A missing/mutated log or any changed dependency forces fresh Lean
elaboration. Parallel workers never write shared cache state themselves; the
ordered main loop records only successful fresh runs. The cache-free original
registry remains the required archive/release proof check.

Functional test using two audits in an isolated log/state directory:

1. initial run: **2 fresh, 0 cached**;
2. identical second run: **0 fresh, 2 cached**;
3. after deleting one private log: **1 fresh, 1 cached**.

A fully cached two-audit replay, including source hashing and the complete
text scan, takes about 3.5 seconds. This is honest workflow reuse, not a claim
that two fresh Lean invocations became faster.

## Registry-wide validated-cache replay

After the final full reference comparison, an exact current-fingerprint cache
was seeded from those independently checked logs. A subsequent all-registry
invocation reported **1,078 cached audits and 0 fresh elaborations**, repeated
all cached-log axiom checks and scanned all 1,700 sources. `/usr/bin/time -v`
reported **3.71 seconds wall**, 3.63 seconds user CPU, 0.18 seconds system CPU,
136,168 KiB maximum RSS and zero swap. See
`verification/PERFORMANCE_CACHE_REPLAY.log`.

This is even faster than the 3.5-second two-audit replay because it measures
Python/validation work, not fresh Lean. It must not be presented as another
fresh-audit speedup: seeding required the completed full rebuild/reference
comparison first. The meaningful distinction is **2:59.46 fresh versus
3.71 seconds for an unchanged, dependency-validated repeat**.

## Shared-process batching

`verify_square_ice_additions_batched.py` attacks the per-process cost directly.
It bundles imports, comments, options, `#check`/`#print axioms`, ordinary
one-token `#print`, delimiter-balanced multiline `#check`, and scoped
`open`, `namespace`, `section`, `variable`, and `universe` commands.
`#print prefix/sig/eqns/equations`, custom declarations, and custom
elaborators always stay in independent files. Each bundle puts audits
in sections, so options and scopes cannot
leak, and inserts explicit output boundaries. Any bundle error or unexpected
boundary replays all members through the original files. With a reference log
directory, a per-file output difference causes an additional independent
replay and another mandatory equality check.

`/opt/lean/src/lean/Lean/Util/CollectAxioms.lean` shows that this Lean version
already stores precomputed axiom sets for imported declarations and memoizes
within a collection. A custom axiom-dependency cache would therefore address
neither repeated process startup nor pretty-printing, and was not pursued.

Four full representative runs establish the improvement:

| Driver | Safe audits bundled | Independent audits | Lean invocations | Wall time | Output requirement |
| --- | ---: | ---: | ---: | ---: | --- |
| Original serial | 0 | 1,078 | 1,078 | 42:41 | cache-free reference |
| Initial batching | 747 in 24 bundles | 331 | 355 | 8:05.46 | all 1,078 logs byte-identical |
| Expanded scopes | 984 in 31 bundles | 94 | 130, including five individual reference replays | 3:37.29 | all 1,078 logs byte-identical |
| Expanded read-only print/check commands | 1,007 in 32 bundles | 71 | 108, including five individual reference replays | **2:59.46** | all 1,078 logs byte-identical |

The 2:59.46 run used 285.99 seconds user CPU and 95.19 seconds system CPU,
reached 212% CPU, used no swap, and had maximum RSS 7,851,280 KiB. It kept all
31 prior bundles unchanged and appended one 23-client bundle; there were zero
bundle replays and the same five guarded reference replays. Relative to the
same-layout 3:37.29 control, this was 31 seconds faster, not merely a predicted
process-count reduction. A later full run after all import repairs took
3:30.49 with the 984/31 layout; these controls are named explicitly rather
than mixing timings as if they were one experiment.

The full batched timing runs had no additional coordinator benchmark running
beside them. The 3:37 run used 322.19 seconds user CPU and 126.88 seconds
system CPU, reached 206% CPU, used no swap, and had zero replayed bundles. The five
reference mismatches were pretty-print namespace-resolution differences, not
axiom changes; the guard forced five original independent elaborations before
acceptance. The preceding broader test without that replay guard correctly
failed at `ExactArrivalCountAudit.lean` and is not counted as a pass.

Timing and recovered logs from these experiments are under
`.scratch/performance/full-batched-baseline/` and
`.scratch/performance/full-batched-scoped-repaired/`. The latter's complete
per-file logs were independently compared once more against
`results/formalization/verification/` after the process exited: zero
mismatches. These measurements do not recompile theorem source bodies, but
they do perform every registered audited elaboration and repeat the textual
scan of all 1,700 sources.

Typical guarded use after a cache-free reference run is:

```
python3 scripts/verify_square_ice_additions_batched.py \
  --jobs 2 --batch-size 32 \
  --logs results/formalization/verification-batched \
  --reference-dir results/formalization/verification
```

The original verifier remains available when no prior reference exists or a
canonical cache-free archive check is required.

## DAG scheduling and final migration validation

The original serial loop could not exploit independent ready modules.
`build_square_ice_parallel.py` now combines the original source/hashing/cache
predicate with the independently tested coordinator-owned executor in
`square_ice_build_executor.py`. It uses HLFET weighted bottom levels only for
admission, exclusive output ownership, temporary `.olean` files with atomic
publication, transactional JSON state and a cooperating-process build lock.
Cache eligibility never uses timing history. `BUILD_MODULE_DURATIONS.json` is
advisory historical telemetry, not a reason to skip elaboration.

The original final serial attempt performed 258 fresh jobs in 16:46.77 before
hitting the genuine missing-import failure at `RateTwoFixedTime`. After
repairing the consumer imports, the real HLFET adapter completed 170 jobs in
4:55 before one more missing-import stop, then the remaining 838 in 31:43.48;
there are 1,008 real successful `DONE` markers across those two invocations.
The final build summary covers all 1,700 local modules. A current production
`--dry-run` reports all 1,700 valid for the exact cache key. Three synthetic
support suites remain independently reproducible: 18 executor tests, eight
DAG/scheduling tests, and 13 expanded-audit-policy tests.

These durations are not a matched serial-versus-HLFET A/B speedup claim.
They mix real failures/resumes and different modules. The stronger validity
facts are the complete rebuild, the final cached-run consistency check, and
the subsequent 1,078-audit pass. The final two-worker migration used no swap;
its successful invocation had maximum RSS 10,154,020 KiB. Reservations are
admission guards, not OS memory enforcement, and the advisory lock does not
make arbitrary external writers safe. Concurrent builds/audits and input
mutation during a build still require coordinator discipline.

The production profiler (`lean_file_profile.py` and
`summarize_firefox_profile.py`) adds a direct one-file alternative to waiting
for an unrelated DAG. Sixteen offline tests passed. A real private
`PoissonClock` smoke run returned zero, produced its own `.olean`, trace,
resources and manifest, and correctly separated tactic events from GNU wall,
CPU and RSS measurements. It is a diagnosis tool, not a claimed local proof
speedup.

`verification/PERFORMANCE_AUDIT_EVIDENCE.json` records the final timing and
counts. Its aggregate hash over every audit filename and output is
`f539f09c57f9ac50654b0d86448a1eb31d7b853465351e06fe639a768150bb8e`,
identical for the independent reference and recovered batch output. This is
stronger than merely matching a truncated response-line summary.

## Remaining limitations

- This was a dependency-closure rebuild, not a fresh-machine/from-empty
  compilation of every module and dependency. The project's established
  caches are preserved; no `lake clean` or dependency upgrade was performed.
- There is still no matched, same-fresh-set HLFET-versus-serial whole-build
  control. Likewise, bundled sizes above 32 were not calibrated here.
- Incremental audit replay is developer convenience; the cache-free original
  becomes available again whenever a new canonical reference is needed.
- Full `qip`, `thm:main`, and the remaining probability inputs were not solved
  by this performance work.

No cached result substituted for the initial cache-free
1,700-module/1,078-audit integration check. Every performance edit was again
covered by source elaboration and the final complete audit registry.
