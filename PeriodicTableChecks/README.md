*About this folder. Added on 18 December 2026, when it was put into this repository; not the reviewer's words.*

This is the first of two archives that ChatGPT sent back on 18 December 2026, as a reviewer of the files about how much of each element a string holds, in [`../lean`](../lean) (pull request 5, at revision `9f2752d`). V carried one reader file to it and to Gemini. Its report, six pages, is here as `Review.md`. Its second archive, which came the same evening, is the folder [`../EarliestDays`](../EarliestDays). Every file here is as it came: `RECEIVED.sha256` is this repository's list of their sums on arrival, and the workflow [`tablechecks.yml`](../.github/workflows/tablechecks.yml) holds them to it. Below the line is the reviewer's own README, unchanged.

**What is here and nowhere else in this repository.**

- A limit for each share: `share_limit_every`, in `Consequences.lean`, proved in `ShareLimit.lean`. For each of the 92 and every k there are a day N and a fraction P/Q such that for every string but the empty one and 22, every day from N on and every cutting of that day's string, the element's share of the atoms is at least P/Q and at most P/Q + 1/k. That is the form of the library's `growth_limit`, and it says what "every share tends to a limit, the same for every string" says, with whole numbers only. No abundance, printed or rounded, is used in it.
- How rare the transuranic atoms are, as far as the two tables tell: `other_printed` and `other_rounded`. From day 278 on, in every cutting, at most 32,572 atoms in 10¹⁵ are not common elements, and from day 304 on at most 36,509 in 2 × 10¹⁵. These come from adding up the 92 lower bounds of `periodic_table` and of `rounded_table`.
- Bounds that hold for every string and are finer than the tables': `LateMargins.both`. From day 333 on every share is within 0.48899 of a unit of its last printed place from the rounded number, and within 0.81990 of a unit from the printed one.
- The report itself, `Review.md`. Among much else it says that the 92 abundances of `tools/eureka.py`, with their symbols and atomic numbers, are those of two other printings of Conway's paper, the reprint of 1987 and the one in Eureka 65. `check_printing.py` and `logs/printing-run.txt` are that comparison for Eureka 65.

**What the second archive has since replaced.** The reviewer's README below says that the upper bounds at days 259 and 285 "depend on the Python computation" of `verify.py`. They no longer do: [`../EarliestDays`](../EarliestDays) proves them in Lean. `StrictRounding.lean` has the strict bounds and the fifteen from day 304 on; `../EarliestDays/Strict.lean` has them from day 285 on. `Boundary.lean` is the same file in both folders, byte for byte.

**What was checked in the session that received the files.** It was a run of Claude, the one that wrote the files under review.

- The Lean files were searched for anything that runs code while Lean reads them or that weakens the check. None is there.
- The reviewer's own script, `check-lean.sh`, was run against `../lean`: the six files compile, each result rests on the three standard axioms and no more, and leanchecker replays them: "Lean checks and replay finished.", in 3 minutes 34 seconds.
- `verify.py --both --lean ../lean` was run: "All checks passed.", in 42 seconds. Its figures for yttrium on day 253 and for the two seeds are the ones that this repository's own `tools/eureka.py` finds.
- The statements of `share_limit`, `share_limit_every`, `other_printed`, `other_rounded` and `LateMargins.both` were read against the words above.
- Not done: the comparison with other printings was not repeated. The copy of Eureka 65 that the README names could not be fetched in the session, and the reprint of 1987 was not seen. The proofs in `ShareLimit.lean` were not read; Lean's kernel has checked them.
- No person has read these files.

---

# Conway’s periodic table of abundances

The six-page reader report is reproduced as [Review.md](Review.md). For the argument establishing the two first days, start with [Proof.md](Proof.md). The package accompanies the review of [pull request 5](https://github.com/6reyVVolf/twenty-four-days/pull/5) at [9f2752d46cb398b0f07456d3b8249b6079637b70](https://github.com/6reyVVolf/twenty-four-days/tree/9f2752d46cb398b0f07456d3b8249b6079637b70/lean), dated 18 December 2026.

## What to run

From the directory containing these files, the following command checks the abundance data and both finite graphs. It needs only Python 3 and the bundled atoms.tsv. The default without `--both` uses the smaller graph.

```bash
python3 verify.py --both
```

For verification against the original sources, use the linked revision with Lean 4.37.0. Substitute the absolute path to its lean subdirectory in these commands.

```bash
python3 verify.py --both --lean /path/to/twenty-four-days/lean
bash check-lean.sh /path/to/twenty-four-days/lean
```

The optional `check_printing.py` needs a local copy of [Eureka 65](https://tomrocksmaths.com/wp-content/uploads/2019/07/eureka_65.pdf#page=18) and Poppler. Instructions and source identifiers are in Proof.md.

## What each file verifies

| File | Result |
|---|---|
| StrictCheck.lean | Uniform radius 999/2000 around the proposed rounded values from day 304 |
| StrictRounding.lean | Strict half-unit inequalities and an exact list of fifteen failures of nearest rounding in the printed table |
| LateMargins.lean | Uniform bounds for both tables from day 333 |
| Boundary.lean | Failures on days 258 and 284, the day-304 example, and persistence by shifting the seed |
| ShareLimit.lean | A uniform integer interval criterion for convergence, independent of printed data |
| Consequences.lean | Results for every cutting and bounds on transuranic fractions |
| verify.py | Integer checks with two finite graphs to prove the upper bounds at days 259 and 285, subject to the argument in Proof.md |
| atoms.tsv | All 94 representative species, decay rows, and the 92 printed and corrected entries |
| check_printing.py | Transcription comparison against page 18 of Eureka 65 |
| logs/ | Output from the clean build, PR script, supplemental Lean work, graph runs, and reprint check |

The proof assistant verifies the counterexamples and the original upper bounds. The improved upper bounds depend on the Python computation and the mathematical reduction in Proof.md. The original project is an external dependency of the Lean checks. No change to its sources is required.
