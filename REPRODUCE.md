# Artifact evaluation
Start from an empty checkout or extraction whose external hash you have authenticated. Inspect verify.py, audit.py, tests and verification before execution. Use a disposable machine without secrets. Only Python standard library, the Lean 4.0.0 release (ec941735c80d) and its Init library enter the proof workflow. No Mathlib, lake update, precompiled project objects or network during checking. Use Python 3.13.5 with assertions on. Budget at least an hour and several GB of free disk for extraction and temporary work. A timeout leaves the result unknown.

## Linux x86-64
From the root on a Docker host with curl, tar, zstd and shasum run

    sh scripts/check-linux

This convenience script downloads public tools, leaves the toolchain scratch directory for inspection and runs without container networking using a 3 GiB temporary filesystem. For an already extracted official toolchain in a fresh Linux environment use

    sh scripts/linux.sh /absolute/path/to/lean-4.0.0-linux

The driver validates SHA256SUMS.txt, checks the separate 213-entry verification/linux.sha256, and substitutes that manifest only in a temporary copy. It regenerates the derived manifest after checking the source pin. Use the new temporary tree only for this test. The root compiler.sha256 always describes Darwin. The full archive SHA-256 from the [v4.0.0 release](https://github.com/leanprover/lean4/releases/tag/v4.0.0) as measured at acquisition is e074c3b4e4694b2f93864e755096ffa3bcddf1b59c85154fa3cb116bdd778616 for lean-4.0.0-linux.tar.zst. This local pin is not a publisher signature. The test image is Python 3.13.5 slim, pinned by digest in the script.

## Intel macOS
Obtain lean-4.0.0-darwin.tar.zst from the same release. Check with shasum -a 256 against the historical 817e4d945bcd8cb65994fe6fc24774c4f88412cfe34f40f7c42fd3a95ab37b3a. Extract with zstd and tar into a fresh directory, then from the checkout run

    shasum -a 256 -c SHA256SUMS.txt
    python3 -uIB verify.py /absolute/path/to/lean-4.0.0-darwin/bin/lean

The verifier checks the required Darwin runtime files. Do not bypass a mismatch or use an elan proxy. The original test uses the pinned subset of this release. No support claimed for other compilers, Apple Silicon or other architectures.

## Acceptance
Require exit 0 and PASS complete replay. Inspect 1,863 module builds, zero cached, 5,614 public theorem checks, eight private Pilot lemmas and 4,803 named definition/type audits. Of these modules, 1,862 are reached from StandardTheorems and Examples is separate. Require no axiom dependencies for SatReview.Gen.Hist.VM.Standard.manuscript and .sheldonYoung in the same namespace, 84 REJECTED lines, 384 encoding checks and 46,410 sparse-tape comparisons. Additional checks use compiled objects from this run. Do not execute tests/start_cases.py directly. Its function definitions serve as test helpers. Negative controls change proof inputs in temporary directories, never the submitted modules. Inspect Lean errors on failure and record the first discrepancy. A failed build or timeout is inconclusive. For an integrity control alter a source byte in a disposable copy and require a package hash failure before compilation.

First read the statements and definitions without the paper. Then compare THEOREM-MAP.md. Review #print axioms in the last module and the endpoint enumeration in audit.py. Inspect tape semantics, cuts, length convention, and the quantifier order in StandardTargets. The checks trust Lean's kernel, runtime, system, hardware and the reporting scripts. The Python model exercises finite cases. A second host, human interpretation and a different kernel implementation are distinct assurance steps.

## Paper
Build main.tex from paper/ using a standard TeX distribution with BibTeX or Tectonic with cached dependencies. Compile overview.tex and summary.tex separately. Compare rendered text and citations. PDF creation metadata can differ between builds. No byte-identical PDF rebuild promised.
