# Notes for agents

This repository holds machine-checked proofs about the look-and-say sequence: three Coq files at the top, a Lean 4 library with no dependencies in `lean/`, and a reviewer's extension with mathlib in `ConwayGrowth/`. The READMEs say what is proved, what is not, and who has checked what. Never push to `main`; changes come as pull requests.

## Code Review Rules

The proofs are read by Coq and by Lean's kernel in the workflows. A review is of most use on what no kernel reads: the words.

- Hold every sentence about a theorem against the theorem's type. Report any place where a README, a docstring or a comment says more than the type says; names a string, a day or a number that the statement does not name; or is a day out. Day 0 is the string itself, and a bound `N ≤ n` on `len n u` and `len (n + 1) u` speaks of days `n` and `n + 1`.
- Report any claim that something is new, first, least or not in print unless the same passage says what proves it or how it was looked for.
- Report `sorry`, `native_decide`, `axiom`, `implemented_by` or `extern` in a Lean file, and `Admitted` or `Axiom` in a Coq file.
- Report a number in a README (a count, a time, a hash, a day) that a script or a file in the same change contradicts.
- The files under `lean/review/` and the two Lean files in `ConwayGrowth/` are reviewers' work, kept as it came. Do not ask for changes to them. Report only if they no longer fit the library they import.
- `Tables.lean`, `CheckA.lean` to `CheckD.lean`, `CheckS.lean`, `CheckG.lean` and `CheckAll.lean` are written by `lean/tools/tables.py`. Review the script, not what it writes.
- Style, naming and layout are not worth a comment, unless a name says something false about what it names.
