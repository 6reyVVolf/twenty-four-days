# Twenty-Four Days

Conway's Cosmological Theorem for the look-and-say sequence, for every string, checked in Coq, and proved again in Lean 4 in the folder [`lean`](lean), which has a README of its own. The Lean folder also has how long every string is, day by day: Conway's polynomial and Conway's constant, without real numbers; which elements a string holds: from day 51 on, all 92; and how much of each: from day 278 on, the abundances of Conway's Periodic Table, as he printed them in 1986, are right for every string but the empty one and 22, to within one unit of their last place. A reviewer has proved the first day on which that is so, 259 (the folder [`EarliestDays`](EarliestDays)), and that each element's share has a limit, the same for every string (the folder [`PeriodicTableChecks`](PeriodicTableChecks)).

## What is proved

The look-and-say rule reads a string as runs and writes each run as its length and its digit: 1211 is one 1, one 2 and two 1s, so a day later it is 111221. Conway found 92 strings, which he called elements, hydrogen (22) to uranium (3), and for every number n other than 1, 2 and 3 two more, the transuranic elements, which end in n. He stated that every string ends up as a compound of elements: elements laid end to end that from then on evolve side by side, each as it would alone.

`Every.v` proves this for every string, with the bound of 24 days, and proves that each element is an atom: it cannot itself be cut in two parts that evolve side by side for ever. `Cosmo.v` proves the common-element case: for strings of 1s, 2s and 3s in which no digit comes four times running, the 92 are enough. `More.v` proves that 24 is the least, and that those strings are exactly the ones that ever become compounds of the 92.

```coq
(* Every.v *)
Theorem every_string (u : list nat) (n : nat) : 24 <= n -> CompoundE (day n u).
Theorem witness_23_every : ~ CompoundE (day 23 [3;3;3;2;2;2;1;1;2]).
Theorem element_atom e : Element e -> Atom e.

(* Cosmo.v and More.v *)
Theorem cosmological u : C3 u -> forall n, 24 <= n -> Compound (day n u).
Theorem exactly u : C3 u <-> Compound (day 24 u).
Theorem witness_23 :
  ~ (exists es, day 23 [3;3;3;2;2;2;1;1;2] = concat es /\ Forall (fun e => In e elems) es).
```

Here `u` is any finite list of natural numbers; `day n u` is the rule applied n times to `u`, so day 0 is `u` itself; `C3 u` says that `u` is made of 1s, 2s and 3s with no digit four times running; `elems` is the list of the 92; and

```coq
Definition dig (x : nat) : Prop := x = 1 \/ x = 2 \/ x = 3.
Definition Pu (m : nat) : list nat :=
  [3;1;2;2;1;1;3;2;2;2;1;2;2;2;1;1;2;1;1;2;3;2;2;2;1;1;m].
Definition Np (m : nat) : list nat :=
  [1;3;1;1;2;2;2;1;1;3;3;2;1;1;3;2;2;1;1;2;2;1;1;2;1;3;3;2;2;1;1;m].
Definition Transuranic (e : list nat) : Prop := exists m, ~ dig m /\ (e = Pu m \/ e = Np m).
Definition Element (e : list nat) : Prop := In e elems \/ Transuranic e.

Definition CompoundP (P : list nat -> Prop) (s : list nat) : Prop :=
  exists es, s = concat es /\ Forall P es /\ forall n, day n s = concat (map (day n) es).
Definition CompoundE : list nat -> Prop := CompoundP Element.

Definition Splits (e : list nat) : Prop :=
  exists a b, a <> [] /\ b <> [] /\ e = a ++ b /\ forall n, day n e = day n a ++ day n b.
Definition Atom (e : list nat) : Prop := e <> [] /\ ~ Splits e.
```

`Compound`, in `Cosmo.v`, is `CompoundP` with the 92 alone.

In words: from day 24 on, every finite string of natural numbers is a compound of the 92 and the transuranic elements, and each of those elements is an atom. On day 23 the string 333222112 is no such compound, so 24 is the least number that will do for every string. A string is a compound of the 92 alone on day 24 if and only if it is made of 1s, 2s and 3s with no digit four times running.

A count is one number, not its decimal digits: twelve 7s are said as the two numbers 12 and 7. Coq's numbers begin at 0, so a string here may hold a 0, which the literature does not allow; a 0 behaves like any number above 3. The empty string is a compound of no elements.

## How to check it

Coq 8.18.0, standard library only. On Ubuntu 24.04, `apt-get install coq` gives that version.

```
coqc Cosmo.v             # about a minute; prints "Closed under the global context"
coqc -Q . "" More.v      # a few seconds; prints it twice
coqc -Q . "" Every.v     # about forty seconds; prints it three times
coqchk -silent -o -Q . "" -norec Cosmo More Every    # optional, about ten minutes; "Axioms: <none>"
```

"Closed under the global context" means the theorem rests on no axioms. SHA-256 of the files begins `efe6389c` (Cosmo.v, 1,013 lines), `c45a513f` (More.v, 204 lines) and `b6647a07` (Every.v, 1,093 lines).

## How the proof goes

`Cosmo.v`. One level of a machine holds the run it is in the middle of and says "count, digit" when the run ends. Nine levels, each fed by the one below, turn a seed into its ninth day a digit at a time; `machine_day` proves that this is exactly `day 9`. A search over all seeds, a digit at a time, cuts the machine's output wherever a split is certain (`cutB`, proved sound from the part of Conway's Starting Theorem that it needs) and comes back to a table of 4,287 states. Every piece cut off is one of 400 strings, and each of those is a compound of elements 15 days on. Coq builds the table and the list itself with a search about which nothing is proved, then checks them by evaluation (`vm_compute`); `walk_sound` proves what a successful check means for every seed, however long.

`Every.v` does the first two days by an argument that holds for any string, and leaves seven to the same machine. A day on, no number comes four times running (`look_norun`). So two days on every count is 1, 2 or 3, and a number other than 1, 2 and 3 stands alone at a digit's place; it is never said as a count again, so the string splits after it for ever (`never_big`). Between two such numbers the two-day-old string obeys a small grammar (`day2_acc`): runs are 1, 2 or 3 long, and a run of three starts at a count of the day-old string. Which number other than 1, 2 and 3 ends a piece makes no difference (`day_sub`), so the search writes 4 for it. Seven levels are then fed every piece the grammar allows, and the search comes back to a table of 1,442 states. Every piece cut off is one of 666 strings, each a compound 15 days on. 2 + 7 + 15 = 24.

That each element is an atom is checked directly: cut each of the 92, and the two transuranic strings, at every place inside it, and within nine days the two sides are no longer what the whole has become.

## What is not proved

- That a compound splits in only one way, in these Coq files. In Lean a reviewer has proved it (`lean/review/ChemicalSharp.lean`, `unique_cutting`).
- Conway's two companion theorems, in these Coq files: that every string but the empty one and 22 comes to hold all 92 elements, and that strings grow at the rate of Conway's constant. Both are in the Lean folder since 17 December 2026. The first is there with a day: on day 51 and after, every such string holds all 92 at once (`lean/README.md`, "Which elements a string holds"); 51 is the least such day, because the string 22333222112 has no arsenic on day 50: two programs find that, and a reviewer has proved it in Lean (`lean/review/ChemicalSharp.lean`, `sharp`). The second is there in a form without real numbers: from day 24 the amount by which a string grows each day obeys the recurrence of Conway's polynomial, and the factor by which it grows each day has a limit, the same for every string but the empty one and 22, held there between two numbers a hundred places long. See `lean/README.md`, "How long the strings are". The rest of the second, which needs real numbers, is in the folder [`ConwayGrowth`](ConwayGrowth), written by a reviewer: the limit is the one positive root of Conway's polynomial, and its degree over the rationals is exactly 71. Conway's paper also gives each element's share of the atoms in the long run, to eleven figures. Since 18 December 2026 the Lean folder proves his 92 printed numbers right to within one unit of their last place, for every string but the empty one and 22, from day 278 on; and it proves which fifteen of them are a unit off the share rounded (`lean/README.md`, "How much of each element"). A reviewer's proof, in the folder [`EarliestDays`](EarliestDays), gives the first days exactly, 259 for the printed table and 285 for the rounded one, and has the bounds with "less than", so that the fifteen are not the nearest. The same reviewer's first archive, in [`PeriodicTableChecks`](PeriodicTableChecks), proves that each share has a limit, the same for every string, in the whole-number form of `growth_limit`. What the limits are, beyond the bounds of the two tables, is not proved.

## Earlier work

The theorem is Conway's (1986). His proof with Richard Parker, and Mike Guy's proof of the 24, were lost. Later proofs: Ekhad and Zeilberger (1997, by computer, with 29 days; arXiv:math/9808077); Litherland (2003, by computer, with 24); Watkins (2006, by Haskell programs); Lairez and Storozhenko (2024, by automata; arXiv:2409.20341, Amer. Math. Monthly 132(9), 2025).

In a proof assistant we know of four earlier developments. The last of them proves the general theorem, and it came before these files.

- Cody Roux, `look_and_say.v` (Coq, January 2021, github.com/codyroux/look-and-say): in the sequence that starts from 1, no number above 3 ever appears.
- Weiyi Wang, `LookAndSay` (Lean 4 with Mathlib, July and August 2025, github.com/wwylele/LookAndSay): the rule, the 92 elements with their decay a day on, and parts of the splitting theory.
- Charles C. Norton, `conway.v` (Coq, December 2025, github.com/CharlesCNorton/conway-verified). It has the rule on four symbols, the 92 elements and their decay a day on, the lemma that no digit comes four times running after a day (for every word), the elements unsplit to a depth of ten days, and single elements followed for up to 18 days. Its own last section lists what it lacks, the general convergence theorem first, and three of its lemmas are admitted.
- `conway-cosmological-lean-proof` (Lean 4.27 with Mathlib, github.com/MarcPotempa/conway-cosmological-lean-proof; its five commits are dated 13 December 2026). It proves the theorem for every finite list of natural numbers, with the bound of 24 days, and that 23 days will not do for 333222112. Its README says that it was produced by Claude Fable 5 (model ID claude-fable-5-2), the model that wrote the files here, and commissioned by Marc Potempa. Its method is another one: an automaton for each of the 24 days, after Lairez and Storozhenko, where these files run one search over a machine of seven levels.

So the general theorem had been proved in a proof assistant, in Lean, before `Every.v` was written (15 December 2026) and before anything in this repository was public (its first commit is of that day). We learned of that proof on 17 December, from a reviewer, and we claim no priority. The two were made apart: nothing here was taken from it, and its README does not name this repository. Where they can be compared they agree. Its 92 elements and its two transuranic families are the same strings as `elems`, `Pu` and `Np` (compared by a script). Its rule reads a string from the right and ours from the left, and they are one function (`lean/review/Bridge.lean` proves it). Its main theorem, `cosmological_forever`, is then the statement of `every_string`. We have read its statements and have not built it.

What stands here and, as far as we have read, not there: the theorem in Coq, on no axioms, and in Lean with no library; that 23 days on the string 333222112 cannot even be written as common elements laid end to end (`witness_23`; the day-23 theorem there excludes the ways of writing it that split); the exact domain of the 92 (`exactly`); and that the elements are atoms (`element_atom`). What stands there and not here: its statements in a file of their own, made for an independent comparison tool, and a description of the proof for human readers.

Lean's mathlib keeps a list of a hundred theorems to formalize (issue 6091, "My 100 theorems"); this theorem and Conway's constant are on it, and a copy of that page from September 2026 shows the entry unmarked. As worded there, the first part asks for strings that use only the digits 1 to 3. That is not enough: 1111 is such a string, a day on it is 41, and the 4 never goes. `exactly` gives the condition that is right. The second part, Conway's constant, is in neither of those two proofs. Since 17 December 2026 it is in this repository's two Lean folders: its whole-number half in `lean`, and the limit and the degree in `ConwayGrowth`, by a reviewer.

## Who wrote it, and who has checked it

The proofs and the three files were written by Claude (Anthropic's model Claude Fable 5.2) between 11 and 15 December 2026, in two conversations with V, who ran the sessions, carried the statements to reviewers and brought back what they said. The Lean files in `lean/` were written by the same model on 15 and 16 December, from these Coq files; `lean/README.md` says how they were checked and who has read them.

Checked so far:

- `coqc` and `coqchk`, as above, in the sessions where the files were written.
- Two AI reviewers (Gemini and ChatGPT) read the definitions and the theorem statements of all three files, not the proofs, and found that they say what the prose says. Four of the theorems above (`witness_23`, `exactly`, `witness_23_every` and `element_atom`) came from their remarks, and so did two corrections to the prose.
- The 92 strings of `elems` were compared one by one with the table on Wikipedia's look-and-say page. All 94 strings were compared with the periodic table in the appendix of Lairez and Storozhenko's paper, where each row's decay as printed is also what the rule gives a day on. `More.v` also shows that the list is exactly what the string 3 falls into.
- A separate C program put all 73,587 admissible strings of one to ten digits through 26 days: all are compounds by day 24, and six not before.
- A separate Python program, with a different test for splits, found the first day on which a string is all elements, for every string of 1 to 9 digits from 1 to 4 (349,524 strings), every string of 1 to 7 digits from 0 to 5 (335,922), and 3,000 random strings with long runs and large numbers. None needs more than 24 days. Of those up to nine digits, three need 24: 333222112, 333222113 and 333222114.
- One reviewer wrote a program of its own for the elements, their decay, the day-23 string and 3,906 short seeds. It was run again in the session and prints what the reviewer reported.
- On 17 December two AI reviewers (Gemini and ChatGPT again), each alone, read the Lean definitions and the six Lean statements against these Coq files, and found no difference of meaning and nothing to change in a definition or a statement. One of them built the Lean project from a clean copy. What they did find, the earlier Lean proof above among it, is in `lean/README.md` under "Who has read it".
- The same day the same two reviewers, each alone, read the five Lean files about lengths. Both found three faults in the words and none in a statement. One of them, ChatGPT, sent back a proof of what those files had left open: that the limit is Conway's constant and that the constant has degree 71. It is in [`ConwayGrowth`](ConwayGrowth) as it came, with a README that says what has and has not been checked.

- On 18 December 2026 a session read Conway's paper of 1986 itself, in the Archimedeans' archive, and held its polynomial, its root and its table of abundances against the Lean files (`lean/tools/eureka.py`). The three Lean files that came of it were read the same day by the automatic review and by two AI reviewers, Gemini and ChatGPT, each alone. They found faults in the words, which are mended, and none in a definition or a statement. ChatGPT sent back proofs of what was open, in two folders that are here as they came: the first days on which the two tables hold for every string, 259 and 285 ([`EarliestDays`](EarliestDays)), and a limit for each share ([`PeriodicTableChecks`](PeriodicTableChecks)). It also reports that the 92 numbers are those of two other printings of the paper. No person has read any of it.

Outside those sessions: this repository's workflow (`.github/workflows/check.yml`) runs the four commands above on GitHub's machines whenever the files change, and the Actions tab shows whether they succeeded. No person has yet read the proofs.
