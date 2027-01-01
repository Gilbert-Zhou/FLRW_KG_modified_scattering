# Critical modified scattering for the real Klein–Gordon equation on FLRW spacetimes with power-law expansion in Lean 4

This directory contains the Lean 4 formalization accompanying [Zheke Zhou's manuscript](../paper/FLRW_KG_modified_scattering.pdf). Run the commands below from this directory, which contains `lakefile.toml`.

## Main results

[`FLRW.main`](FLRW/Main.lean) proves [`FLRW.MainStatement`](FLRW/Statements.lean). Its five components are listed in conjunction order.

| Manuscript | Statement | Proof |
| --- | --- | --- |
| Corollary 1.2 | `EdSStatement` | [`edsScattering`](FLRW/EdSScattering.lean) |
| Theorem 1.1 | `ScatteringStatement` | [`scattering`](FLRW/Scattering.lean) |
| Proposition 3.3 | `LongObstructionStatement` | [`longObstruction`](FLRW/LongObstruction.lean) |
| Theorem 1.3 | `TerminalStatement` | [`terminalHomeomorph`](FLRW/TerminalHomeomorph.lean) |
| Theorem 1.4 | `GrowthStatement` | [`growthLimits`](FLRW/GrowthLimits.lean) |

All declarations in the table are in the `FLRW` namespace. The [verification guide](Verification/Guide.md) explains the hypotheses and the correspondence with the paper.

## Build

Install Git and [Elan](https://github.com/leanprover/elan). The [toolchain](lean-toolchain) selects Lean 4.36.0. The [Lake configuration](lakefile.toml) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and [lake-manifest.json](lake-manifest.json) records the dependencies.

```sh
lake exe cache get
lake build +FLRW.Main
lake env lean Audit.lean
```

The last command prints the axioms of the five declarations and their conjunction.

## Verify the proofs

For the full verification procedure, including the build and the dependency checks, run this single command with Python 3.9 or later.

```sh
python3 Verification/verify.py
```

On Windows, use `py -3 Verification/verify.py`. If the Mathlib cache is already installed, `--skip-cache` skips the download. To check only the recorded SHA-256 digests without invoking Lean or Lake, use `--integrity-only`.

## Source tree

| Path | Contents |
| --- | --- |
| [FLRW](FLRW/) | Definitions, estimates, proof modules and the five result files |
| [Manuscript](Manuscript/) | Supporting lemmas in `FLRW_KG_Core.lean` |
| [Audit.lean](Audit.lean) | Axiom reports |
| [Evidence](Evidence/) | Auxiliary checks, dependency tracing and the Lean source manifest |
| [Verification](Verification/) | Verification scripts, guide and additional input digests |
| [Vendor](Vendor/) | Imported source files, notices and licenses |

## Third-party licenses

See the [source notes](Vendor/README.md), [PDEAtlas license](Vendor/PDEAtlas.LICENSE) and [notice](Vendor/PDEAtlas.NOTICE), and [SymLean license](Vendor/SymLean.LICENSE) and [notice](Vendor/SymLean.NOTICE).
