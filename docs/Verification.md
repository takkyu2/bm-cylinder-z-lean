# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Build log](verification/build.log) ·
[Verification log](verification/verification.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the single-pass formal verification executed on a
dedicated `x86_64` Linux host on 2026-12-27 UTC (`06:35:45` to `06:42:30` UTC),
together with the offline `PalomarSubmission` static audit performed on this
standalone repository.

## Observed timings and resource usage (x86_64 Linux)

Starting from a clean project build directory with the pinned Mathlib v4.36.0
cache restored, the single-pass script
[`VERIFY_JOBS=2 bash scripts/verify.sh`](../scripts/verify.sh) completed in
**405 seconds (6 minutes 45 seconds)** with exit status `0`, zero build errors,
and zero warnings, followed inside the same pass by dual-kernel Lake Comparator
replay (`con-ron --jobs=2 --verified` and Lean's default kernel) via
[`scripts/compare.sh`](../scripts/compare.sh). All raw outputs are preserved
in [verification.log](verification/verification.log) and
[build.log](verification/build.log).

| Stage | Elapsed time (s) | Sampled peak RSS (KiB) | Outcome |
| --- | ---: | ---: | --- |
| Clean build (`Solution` and `Challenge`) | 270.15 | 4,169,148 | 18,437 jobs; 93 project modules built, 0 errors, 0 warnings |
| Static source & metadata audit | 0.26 | 200 | 94 `module` Lean files, 7 matched slots, 0 forbidden primitives |
| Pinned dependency audit | 0.21 | 184 | 9 pinned packages clean; `Challenge` `trust_level: high` |
| Exact rational finite stress tests (`scripts/finite.py`) | 0.11 | 376 | 243 dimer cases, 3 twist factorizations, 281 shifts, 10 widths |
| Axiom check (`Axioms.lean`) | 1.87 | 4,340,292 | All 48 declarations use only `[propext, Classical.choice, Quot.sound]` |
| Lake Comparator total (`scripts/compare.sh`) | 132.65 | 7,209,320 | Export, declaration comparison, axiom scan, and dual-kernel replay passed |
| &nbsp;&nbsp;of which `leanexport` | 26.02 | 7,093,184 | Exported `Challenge` and `Solution` closures |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` | 10.01 | 457,460 | `con-ron: accepted 58117 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`) | 73.05 | 791,756 | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| **Total single-pass verification** | **405** | **7,209,320 (~6.88 GiB)** | **Passed (`2026-12-27T06:42:30Z`)** |

In [`scripts/measure.py`](../scripts/measure.py), `seconds` measures wall-clock
duration per stage, `largest_child_maxrss_KiB` records Linux
`getrusage(RUSAGE_CHILDREN)` peak RSS, and `sampled_tree_rss_KiB` sums
descendant RSS at ~1-second intervals (individual kernel rows report
single-process peak sampled RSS and first-to-last observation span). The
observed peak tree RSS (~6.88 GiB) and total wall time (6.75 min; comparator
2.21 min, `con-ron` 10.01 s) sit well within Palomar's default
`palomar-namespace-16x32-v1` runner envelope (31.4 GiB RAM, 350-minute job
budget, 60-minute initial `con-ron` cap).

## Scope of verification

1. **Independent specification and proof separation.**
   [`Challenge.lean`](../Challenge.lean) imports only `Mathlib` and shares its
   public definition preamble verbatim with
   [`CylinderZ/Statement.lean`](../CylinderZ/Statement.lean). Each of the 7
   named theorems in `Challenge.lean` uses a private postulate
   `private axiom spec_*` of exact target type on the specification side only.
   [`Solution.lean`](../Solution.lean) and its 91 imported modules under
   [`CylinderZ/`](../CylinderZ/) never import `Challenge.lean`, contain zero
   `sorry` or extra axioms, and prove all 7 comparison targets concretely.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) executes `#check` on all 7 comparison
   targets and `#print axioms` on 48 declarations (all 7 comparison targets
   plus 41 key intermediate theorems). Every declaration depends exclusively on
   `propext`, `Classical.choice`, and `Quot.sound`.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels` (as
   required for Palomar submission), writes a temporary configuration enabling
   `con-ron --jobs=2 --verified`, and executes `lake comparator` inside Linux
   `bubblewrap` namespaces (`scripts/bwrap-threads.sh` restores deterministic
   single-thread and hash-seed environment variables after `--clearenv`). Both
   `con-ron` (58,117 exported declarations) and Lean's default kernel accepted
   all 7 targets.
4. **Independent exact rational stress tests.**
   [`scripts/finite.py`](../scripts/finite.py) uses only Python's standard
   library (exact `int` and `fractions.Fraction`, zero floating point, zero
   randomness) to check:
   * **Optical normalization:** 243 two-site one-particle dimer parameter
     tuples verifying exact agreement between contact-subtracted Peierls
     response and the Ward density second moment;
   * **Noncommuting half-band twists:** 3 matrix instances where the half-band
     charge fails to commute with the boundary correction while the full $2 \pi$
     rotation factors exactly;
   * **Window autocorrelations and winding sums:** 281 shift remainders across
     $r \in \{1, 2, 3, 5, 12\}$ and 10 exact circumferential winding-sum
     coefficient identities;
   * **Failure mechanisms:** odd-circumference fractional vs. integer filling
     phases ($L = 3, 5, \dots, 49$), vacuum and maximally mixed compression
     norms, and perfectly correlated shared dimer signs.

## Post-verification standalone packaging and fingerprints

After the 2026-12-27 Linux verification run (whose 107-input digest recorded in
[verification.log](verification/verification.log) was
`6ed9269048aac2a467213c069fa720ab8cb17b788fe059761915efe4a53c34c5`), this
standalone repository updated only English documentation and Palomar v0.4
metadata (`README.md`, `formalization.yaml`, `CITATION.cff`, `docs/`,
`.github/workflows/palomar-preflight.yml`, `scripts/check.py`, plus two
comment headers in `scripts/audit.py` and `scripts/verify.sh`) together with
comment-only cleanup in 15 `.lean` files removing private monorepo commit
hashes and internal note numbers. **Every non-comment Lean token across all 94
`.lean` files is byte-for-byte identical to the VM-verified build**, as
verified by the comment-stripped digest checked in
[`scripts/check.py`](../scripts/check.py).

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Bash, Python 3.12.3, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (107 files) | `6ed9269048aac2a467213c069fa720ab8cb17b788fe059761915efe4a53c34c5` |
| Non-comment Lean SHA-256 (94 files) | `14beb164973516bccf9e4b8f59fafe827ec587a3a38b0e7a6107bebe1ce45037` |
| Current Lean SHA-256 (94 files) | `d42197df074a5e28e1f34a70d94e89c4c8f17c2e854c1165112254926ec99a51` |
| Current Inputs SHA-256 (110 files) | `7fc48d077b52e71012f835b8e078c8a64c1355c28da0e62bb455576d4fc8dd79` |
| Lean source inventory | 94 `module` files, 9,278 physical lines; longest file `Challenge.lean` (473 lines, 20,118 bytes) |
| Standalone checkout size | `118` files, `515,153` bytes (< 1 MiB; limit 500 MiB) |

## PalomarSubmission static checks

Against a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8)
at commit `e6254aed82dfc3bace3b4a7109c2c29a1cca56e8`, we ran its metadata
validator (`submission_contract.py`), source inspector
(`source_requirements.py`), comparator and manifest checks
(`verify_submission.py`), and ORCID validation against this standalone
repository. All static checks passed, as recorded in
[registry.log](verification/registry.log).

## Reproducing from a fresh checkout

Offline manifest and rational stress checks (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux single-pass build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=2 bash scripts/verify.sh
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`e6254aed82dfc3bace3b4a7109c2c29a1cca56e8` on `palomar-standard-v1` (requiring
the repository to be public).

## Limitations of local verification

The timings and peak memory above were observed on a dedicated `x86_64` Linux
verification host rather than Palomar's hosted CI runner. Hosted GitHub Actions
execution, advisory `nanoda` replay, Palomar Registry acceptance, and
independent peer review lie outside this local verification record.
