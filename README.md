# Twenty-Four Days

The common-element case of Conway's Cosmological Theorem for the look-and-say sequence, checked in Coq.

## What is proved

The look-and-say rule reads a string as runs and writes each run as its length and its digit: 1211 is one 1, one 2 and two 1s, so a day later it is 111221. Conway found 92 strings, which he called elements, hydrogen (22) to uranium (3), and stated that every string ends up as a compound of elements: elements laid end to end that from then on evolve side by side, each as it would alone.

`Cosmo.v` proves this for every string of 1s, 2s and 3s in which no digit comes four times running, with the bound of 24 days. `More.v` proves that 24 is the least, and that these strings are exactly the ones that ever become compounds of the 92.

```coq
Theorem cosmological u : C3 u -> forall n, 24 <= n -> Compound (day n u).
Theorem exactly u : C3 u <-> Compound (day 24 u).
Theorem witness_23 :
  ~ (exists es, day 23 [3;3;3;2;2;2;1;1;2] = concat es /\ Forall (fun e => In e elems) es).
Theorem twenty_three : exists u, C3 u /\ ~ Compound (day 23 u).
```

Here `day n u` is the rule applied n times to `u`; `C3 u` says that `u` is made of 1s, 2s and 3s with no digit four times running; `elems` is the list of the 92; and

```coq
Definition Compound (s : list nat) : Prop :=
  exists es, s = concat es /\ Forall (fun e => In e elems) es /\
             forall n, day n s = concat (map (day n) es).
```

In words: from day 24 on, every such string is a compound of the 92. A string is a compound on day 24 if and only if it is such a string. And on day 23 the string 333222112 cannot even be written as elements laid end to end.

## How to check it

Coq 8.18.0, standard library only. On Ubuntu 24.04, `apt-get install coq` gives that version.

```
coqc Cosmo.v             # about a minute; prints "Closed under the global context"
coqc -Q . "" More.v      # a few seconds; prints it twice
coqchk -silent -o -Q . "" -norec Cosmo More    # optional, five minutes; "Axioms: <none>"
```

"Closed under the global context" means the theorem rests on no axioms. SHA-256 of the files begins `efe6389c` (Cosmo.v, 1,013 lines) and `c45a513f` (More.v, 204 lines).

## How the proof goes

One level of a machine holds the run it is in the middle of and says "count, digit" when the run ends. Nine levels, each fed by the one below, turn a seed into its ninth day a digit at a time; `machine_day` proves that this is exactly `day 9`. A search over all seeds, a digit at a time, cuts the machine's output wherever a split is certain (`cutB`, proved sound from the part of Conway's Starting Theorem that it needs) and comes back to a table of 4,287 states. Every piece cut off is one of 400 strings, and each of those is a compound of elements 15 days on. Coq builds the table and the list itself with a search about which nothing is proved, then checks them by evaluation (`vm_compute`); `walk_sound` proves what a successful check means for every seed, however long.

## What is not proved

- Conway's theorem for all strings of positive integers. A number above 3, or a digit four or more times running, is outside these files, and with it the two families of transuranic elements.
- That the 92 strings are atoms (that none of them splits), and that a compound splits in only one way.
- Anything about Conway's constant.

## Earlier work

The theorem is Conway's (1986). His proof with Richard Parker, and Mike Guy's proof of the 24, were lost. Later proofs: Ekhad and Zeilberger (1997, by computer, with 29 days; arXiv:math/9808077); Litherland (2003); Watkins (2006); Lairez and Storozhenko (2024, by automata; arXiv:2409.20341, Amer. Math. Monthly 132(9), 2025).

In a proof assistant we know of one earlier development: Charles C. Norton, `conway.v` (December 2025, github.com/CharlesCNorton/conway-verified). It has the rule on four symbols, the 92 elements and their decay a day on, the lemma that no digit comes four times running after a day (for every word), the elements unsplit to a depth of ten days, and single elements followed for up to 18 days. Its own last section lists what it lacks, the general convergence theorem first, and three of its lemmas are admitted. So the decay table and the one-day lemma were formalized before these files. What these files add is the theorem for every admissible string, the splitting for ever, the bound of 24 with a proof that it is the least, and the exact domain.

We know of no earlier proof-assistant proof of the general statement. The search was small, and we would be glad to be corrected.

## Who wrote it, and who has checked it

The proofs and both files were written by Claude (Anthropic's model Claude Fable 5.2) on 11 and 15 December 2026, in a conversation with Vuk, who ran the session, carried the statements to reviewers and brought back what they said.

Checked so far:

- `coqc` and `coqchk`, as above, in the session where the files were written.
- Two AI reviewers (Gemini and ChatGPT) read the definitions and the theorem statements, not the proofs, and found that they say what the prose says. Two of the theorems above (`witness_23` and `exactly`) came from their remarks.
- The 92 strings of `elems` were compared one by one with the table on Wikipedia's look-and-say page; `More.v` also shows that the list is exactly what the string 3 falls into.
- A separate C program put all 73,587 admissible strings of one to ten digits through 26 days: all are compounds by day 24, and six not before.

Outside that session: this repository's workflow (`.github/workflows/check.yml`) runs the three commands above on GitHub's machines whenever the files change, and the Actions tab shows whether they succeeded. No person has yet read the proofs.
