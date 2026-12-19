*About this folder. Added on 18 December 2026, when it was put into this repository; not the reviewer's words.*

The Lean files here were written by ChatGPT, as a reviewer of the files about how much of each element a string holds, in [`../lean`](../lean) (pull request 5). V carried one reader file to it and to Gemini on 18 December 2026. ChatGPT sent back a report with a first archive, which is the folder [`../PeriodicTableChecks`](../PeriodicTableChecks), and the same evening this second one, `Earliest-Days-Lean.zip`. The fifteen Lean files, `Proof.md`, `regenerate.py`, the two-page summary and the folder `verification` are here as they came: their SHA-256 sums are the ones in `SHA256SUMS`, which is the reviewer's own list, and the workflow [`earliest.yml`](../.github/workflows/earliest.yml) holds the files to those sums.

Below the line is the reviewer's own README, word for word, with three notes added in square brackets where it speaks of a folder `upstream`. In the archive the library stood in that folder. Here it is this repository's own [`../lean`](../lean), and the third review's `ChemicalSharp.lean` is where it has been, in `../lean/review`. The 37 files of `upstream` were compared byte for byte with those, as they stood at revision `9f2752d`, the revision that the reviewer names, and are the same. (Since then `PeriodicTable.lean` and the root file have changed in their comments and in nothing else.) `lakefile.toml` differs from the reviewer's in those two paths and in nothing else, and `lake-manifest.json` is what Lake wrote for it. `SHA256SUMS` still lists the files of `upstream` and the reviewer's own three, so those lines have nothing here to be held against.

**What it proves.** The library's `periodic_table` says that Conway's table of abundances, as printed, holds for every string from day 278 on, to within one unit of the last printed place; `rounded_table` says the like of the table rounded afresh, from day 304 on, to within half a unit. Neither day was the least, and the README there said so. The reviewer's `exact_days` says which days are: the sentence of `periodic_table`, said of one day d, is true exactly when d is 259 or later, and that of `rounded_table` exactly when d is 285 or later. `printed_every` and `rounded_every` have the bounds with "less than" at both ends, in every cutting, from those days on. `fifteen_every` says that from day 285 on, in every cutting, the printed numbers that are more than half a unit from the share are exactly fifteen, and which. The statements use the library's definitions unchanged. [`../lean/README.md`](../lean/README.md) has them under "How much of each element".

**What was checked in the session that received the files.** It was a run of Claude, the one that wrote the files under review.

- Before anything was built, the sums of the archive's own list were checked, and the Lean files and the build file were searched for anything that runs code while Lean reads them or that weakens the check: `#eval`, `run_cmd`, `initialize`, `unsafe`, `extern`, `implemented_by`, `native_decide`, `sorry`, `axiom`, an import of Lean's own machinery, a macro. None is there. Two files raise Lean's limits of depth and of steps, and that is all.
- The archive was built as it came, from nothing: "Build completed successfully (107 jobs)", in 12 minutes 49 seconds on two cores, with the six guards of `Audit.lean` holding its results to the three standard axioms. The two finite checks took the longest, `CheckEdges` 4 minutes 39 seconds and `CheckNumbers` 2 minutes 8 seconds.
- This folder, with the library in `../lean`: "Build completed successfully (108 jobs)", in 5 minutes 19 seconds for the reviewer's files once the library was built. `lake env lean Inspect.lean` prints the six statements and their axioms as `verification/statements.txt` has them, line for line. leanchecker replayed the reviewer's modules and the third review's file in 6 minutes 7 seconds, with no output.
- The statements were read against the words: `Audit.lean`, `Sharp.lean`, `Strict.lean` and `Boundary.lean`. `exact_days` has the statements of `periodic_table` and `rounded_table`, letter for letter, with one day d in place of every day from 278 or 304 on.
- The two seeds that rule out days 258 and 284 were followed again with none of the reviewer's code: the rule itself until the string is elements, and the decay table from there, in whole numbers. `../lean/tools/eureka.py` does it as its check 7 and finds what `Boundary.lean` proves: 2212212212233312 has 1.002978 units too much rhodium on day 258, and 11211322112 has 0.500817 of a unit too much rubidium for the rounded table on day 284.
- `regenerate.py` was run, in the archive and here through a link to `../lean`. It finds 3,722 states, 26,224 edges and 503 output blocks, and writes both data files again byte for byte. The program was read only far enough to see that it reads the library and writes nothing unless asked; how it searches was not read.
- Not done: nobody has read the proofs of the certificate (`CertInput`, `CertGraph`, `CertLift`, `CertWords`, `CertScore`) against `Proof.md`. Lean's kernel has checked them, here and on GitHub's machine, and that is what the claim rests on.
- The reviewer's README speaks of "the earlier reader report". It reached the session after this archive did, and is in [`../PeriodicTableChecks`](../PeriodicTableChecks) as `Review.md`.
- No person has read these files.

---

# The first days of validity of Conway’s abundance tables

**Day 259 for the printed table and day 285 for the rounded table.** These are the earliest days that work simultaneously for all nonempty lists of natural numbers other than `[2,2]`. Individual inputs may meet the bounds earlier. The original word is day zero. The two upper bounds, their counterexamples, and the argument for minimality are all checked in Lean 4.37.0.

This closes the two upper bounds left to an external computation in the earlier reader report. It also strengthens that report’s strict rounding result. All 92 shares are strictly inside the respective intervals from the first possible day, and the same fifteen printed values are outside the nearest half-unit interval from day 285.

## Read or build

Start with [Audit.lean](Audit.lean). The statement `SharpDays.exact_days` spells out both predicates using the repository’s original definitions. [Sharp.lean](Sharp.lean) proves them. [Strict.lean](Strict.lean) gives the strict versions. [Proof.md](Proof.md) explains the reduction to finite tests.

With Lean 4.37.0 and Lake available, open this directory in a terminal and run

```sh
lake build
```

This package includes every Lean source it needs. No Mathlib, Python, compiled proof files, external repository, or network access is required once the specified Lean toolchain is installed. *[In this repository the library is not in this folder: see the note above the line.]* The finite checks take several minutes. On memory-constrained machines, limit concurrency with `LEAN_NUM_THREADS=2` in the environment before building.

To replay the new modules and the reviewer’s uniqueness proof after building, use the following two commands.

```sh
lake env leanchecker --verbose CertDefs WordData StateData CheckEdges CheckNumbers CertInput CertWords CertScore
lake env leanchecker --verbose ChemicalSharp Boundary CertGraph CertLift Sharp Strict Audit
```

For a short statement and axiom report after building, run `lake env lean Inspect.lean`. The file [Inspect.lean](Inspect.lean) is a convenience for reading the theorem signatures. The default build already checks the axiom guards in [Audit.lean](Audit.lean). A guard fails if its declaration’s reported dependencies differ from `propext`, `Classical.choice`, and `Quot.sound`.

## The main results

| Lean declaration | Meaning |
|---|---|
| `SharpDays.printed_259` | All 92 printed intervals hold simultaneously at day 259 |
| `SharpDays.rounded_285` | All 92 rounded intervals hold simultaneously at day 285 |
| `TableReview.not_on_258` | The printed assertion fails at day 258 |
| `TableReview.not_on_284` | The rounded assertion fails at day 284 |
| `SharpDays.exact_days` | At any given day the two universal assertions are equivalent to the corresponding numerical lower bounds |
| `SharpDays.earliest` | The same equivalences hold for all days from the given day onward |
| `SharpDays.printed_every`, `SharpDays.rounded_every` | Strict inequalities in every valid cutting from the respective thresholds |
| `SharpDays.fifteen_every` | Exactly fifteen species fail the printed half-unit test in every valid cutting from day 285 |

## Using the bounds in a proof

With `import Audit` and the original hypotheses `u`, `hu`, `h22`, `n` and `hn`, the following terms give the original conclusions with the sharper day assumptions.

| Day hypothesis | Lean proof term |
|---|---|
| `hn : 259 ≤ n` | `(SharpDays.printed_iff n).mpr hn u hu h22` |
| `hn : 285 ≤ n` | `(SharpDays.rounded_iff n).mpr hn u hu h22` |

## Sources and reproducibility

The directory [upstream](upstream/) contains unmodified Lean dependencies from [6reyVVolf/twenty-four-days, PR 5](https://github.com/6reyVVolf/twenty-four-days/pull/5) at [9f2752d46cb398b0f07456d3b8249b6079637b70](https://github.com/6reyVVolf/twenty-four-days/tree/9f2752d46cb398b0f07456d3b8249b6079637b70/lean). These include the library’s `LookAndSay.lean` and `LookAndSay/`, plus the independent reviewer’s `review/ChemicalSharp.lean` placed directly under `upstream/`. *[The folder `upstream` is not here. Its files are this repository's `../lean/LookAndSay.lean`, `../lean/LookAndSay/` and `../lean/review/ChemicalSharp.lean`.]* Their original comments and names are retained. [Boundary.lean](Boundary.lean) is the counterexample module from the earlier review. Files in the package root extend the original library without editing it.

[regenerate.py](regenerate.py) is optional. With Python 3, run `python3 regenerate.py` to reproduce the two Lean data files and compare their bytes. *[Here the program needs a folder `upstream` to read the library from. On Linux or macOS, `ln -s ../lean upstream` in this folder gives it one, and the workflow does that.]* To write copies as well, supply `--output` and a new directory name. The generator searches for integer certificates. Lean computes the tests from the supplied data, verifies them with `decide +kernel`, and proves their mathematical consequences. No Python result enters as a hypothesis.

The [verification directory](verification/) records the build, kernel replay, theorem signatures, axiom reports and data regeneration. The first build started with no compiled files. I finished copying the strengthened strictness module while Lake was compiling its dependencies. Lake detected the source change and requested a restart, recorded in [initial-build.txt](verification/initial-build.txt) with the local workspace path abbreviated. The [successful build](verification/build.txt) reused the completed dependencies and finished all 107 jobs. Its timing covers only that last run. A further incremental build and both example terms above passed as well. The kernel replay used the same proof sources in a separate build directory.

The two-page [summary](Earliest-Days.pdf) is also included here. [SHA256SUMS](SHA256SUMS) lists all other files for integrity checking. All paths in this guide are relative to the extracted package.
