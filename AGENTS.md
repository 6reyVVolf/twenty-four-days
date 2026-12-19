# Notes for agents

This repository holds machine-checked proofs about the look-and-say sequence: three Coq files at the top, a Lean 4 library with no dependencies in `lean/`, a reviewer's extension with mathlib in `ConwayGrowth/`, and two further folders by a reviewer, with no mathlib, `EarliestDays/` and `PeriodicTableChecks/`. `lean/tools/eureka.py` holds numbers read off a scan of Conway's paper of 1986; a review cannot check those against the scan, and should say so if it matters to a finding. The READMEs say what is proved, what is not, and who has checked what. Never push to `main`; changes come as pull requests.

## Code Review Rules

The proofs are read by Coq and by Lean's kernel in the workflows. A review is of most use on what no kernel reads: the words.

- Hold every sentence about a theorem against the theorem's type. Report any place where a README, a docstring or a comment says more than the type says; names a string, a day or a number that the statement does not name; or is a day out. Day 0 is the string itself, and a bound `N ≤ n` on `len n u` and `len (n + 1) u` speaks of days `n` and `n + 1`.
- Report any claim that something is new, first, least or not in print unless the same passage says what proves it or how it was looked for.
- Report `sorry`, `native_decide`, `axiom`, `implemented_by` or `extern` in a Lean file, and `Admitted` or `Axiom` in a Coq file.
- Report a number in a README (a count, a time, a hash, a day) that a script or a file in the same change contradicts.
- The files under `lean/review/`, the two Lean files in `ConwayGrowth/`, in `EarliestDays/` the Lean files, `Proof.md`, `regenerate.py`, the summary and the folder `verification`, and in `PeriodicTableChecks/` everything but the top of `README.md` and `RECEIVED.sha256`, are reviewers' work, kept as it came. Do not ask for changes to them. Report only if they no longer fit the library they import. Two files in `lean/review/` are this repository's own and may be reviewed like any other: `Bridge.lean` and `TableEvery.lean`, each of which joins something from outside the library to it. In `EarliestDays/` the repository's own are `lakefile.toml`, `lake-manifest.json` and the part of `README.md` above the line.
- `Tables.lean`, `CheckA.lean` to `CheckD.lean`, `CheckS.lean`, `CheckG.lean` and `CheckAll.lean` are written by `lean/tools/tables.py`, and `PeriodicTable.lean` by `lean/tools/eureka.py`. Review the script, not what it writes. `StateData.lean` and `WordData.lean` in `EarliestDays/` are written by the reviewer's `regenerate.py` and are held to its checksums.
- Style, naming and layout are not worth a comment, unless a name says something false about what it names.
