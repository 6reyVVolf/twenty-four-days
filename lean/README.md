# Twenty-Four Days, in Lean 4

Conway's Cosmological Theorem for the look-and-say sequence, for every string, checked by Lean's kernel. It is the theorem of the Coq files in this repository (`Cosmo.v`, `More.v`, `Every.v`), proved again in Lean 4.37.0 with no library beyond Lean's own.

## What is proved

The look-and-say rule reads a string as runs and writes each run as its length and its digit: 1211 is one 1, one 2 and two 1s, so a day later it is 111221. Conway found 92 strings, which he called elements, hydrogen (22) to uranium (3), and for every number m other than 1, 2 and 3 two more, the transuranic elements, which end in m. He stated that every string ends up as a compound of elements: elements laid end to end that from then on evolve side by side, each as it would alone.

```lean
-- LookAndSay/Main.lean
theorem every_string (u : List Nat) (n : Nat) (hn : 24 ≤ n) : CompoundE (day n u)

-- LookAndSay/Least.lean
def slow : List Nat := [3,3,3,2,2,2,1,1,2]
theorem witness_23_every : ¬ CompoundE (day 23 slow)
theorem cosmological (u : List Nat) (h : C3 u) (n : Nat) (hn : 24 ≤ n) : Compound (day n u)
theorem exactly (u : List Nat) : C3 u ↔ Compound (day 24 u)
theorem witness_23 :
    ¬ ∃ es : List (List Nat), day 23 slow = es.flatten ∧ ∀ e ∈ es, e ∈ elems

-- LookAndSay/Atoms.lean
theorem element_atom {e : List Nat} (h : Element e) : Atom e
```

In words:

- `every_string`: from day 24 on, every finite string of natural numbers is a compound of the 92 and the transuranic elements.
- `witness_23_every`: on day 23 the string 333222112 is no such compound. So 24 is the least number that will do for every string.
- `element_atom`: each of those elements is an atom. It cannot itself be cut in two parts that evolve side by side for ever.
- `cosmological`: for a string of 1s, 2s and 3s in which no digit comes four times running, the 92 are enough.
- `exactly`: those are exactly the strings that are compounds of the 92 alone on day 24.
- `witness_23`: on day 23 the string 333222112 cannot even be written as elements of the 92 laid end to end, whether or not they would then split from one another.

Every definition these statements use is in `LookAndSay/Defs.lean`, which has no proofs in it:

```lean
def say (c d : Nat) : List Nat → List Nat
  | [] => [c, d]
  | x :: s => if x = d then say (c + 1) d s else c :: d :: say 1 x s
def look : List Nat → List Nat
  | [] => []
  | x :: s => say 1 x s
def day : Nat → List Nat → List Nat
  | 0, s => s
  | n + 1, s => look (day n s)

def elems : List (List Nat) := [ ... ]   -- the 92, written out

def Dig (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 3
def Pu (m : Nat) : List Nat := [3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,m]
def Np (m : Nat) : List Nat := [1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,m]
def Transuranic (e : List Nat) : Prop := ∃ m, ¬ Dig m ∧ (e = Pu m ∨ e = Np m)
def Element (e : List Nat) : Prop := e ∈ elems ∨ Transuranic e

def CompoundP (P : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ es : List (List Nat),
    s = es.flatten ∧ (∀ e ∈ es, P e) ∧ ∀ n, day n s = (es.map (day n)).flatten
def Compound (s : List Nat) : Prop := CompoundP (fun e => e ∈ elems) s
def CompoundE (s : List Nat) : Prop := CompoundP Element s

def norun4 (d c : Nat) : List Nat → Bool
  | [] => true
  | x :: u => if x = d then decide (c < 3) && norun4 d (c + 1) u else norun4 x 1 u
def C3 (u : List Nat) : Prop := (∀ x ∈ u, Dig x) ∧ norun4 0 0 u = true

def Splits (e : List Nat) : Prop :=
  ∃ a b, a ≠ [] ∧ b ≠ [] ∧ e = a ++ b ∧ ∀ n, day n e = day n a ++ day n b
def Atom (e : List Nat) : Prop := e ≠ [] ∧ ¬ Splits e
```

`day n u` is the rule applied n times to `u`, so day 0 is `u` itself. `C3 u` says that `u` is made of 1s, 2s and 3s with no digit four times running. A count is one number, not its decimal digits: twelve 7s are said as the two numbers 12 and 7. Lean's numbers begin at 0, so a string here may hold a 0, which the literature does not allow; a 0 behaves like any number above 3. The empty string is a compound of no elements.

`LookAndSay/Examples.lean` has checks on these definitions: 1211 becomes 111221; day 7 of 1 is 1113213211; the list has 92 strings and 1,223 digits, none twice; it is what the string 3 falls into when each string's next day is cut wherever the split test allows; plutonium becomes neptunium, and neptunium becomes Hf Pa H Ca Pu.

## How to check it

Lean 4.37.0 (`lean-toolchain` names it) and nothing else: no Mathlib, no other package.

```
lake build
```

It takes about four minutes on two cores and should end with "Build completed successfully". No single Lean process needed more than 1.5 GB of memory.

The root file `LookAndSay.lean` restates the six theorems and, under each, has a `#guard_msgs` that fails the build unless the theorem rests on these axioms and no others: `propext`, `Classical.choice` and `Quot.sound`, the three that Lean's own library uses (`witness_23` needs only `propext`). There is no `sorry`, and no `native_decide`: no compiled code is trusted, and `Lean.ofReduceBool` and `Lean.trustCompiler` do not appear.

Two more checks, run once here on the compiled files, with programs that come with the Lean release:

```
lake env leanchecker LookAndSay
```

replays every declaration through the kernel again (five minutes, no output when all is well).

And nanoda 0.4.31, a checker written in Rust that shares no code with Lean's kernel, read an export of the six theorems and of everything they rest on:

```
lake env leanexport LookAndSay -- LookAndSay.every_string LookAndSay.witness_23_every \
  LookAndSay.element_atom LookAndSay.cosmological LookAndSay.exactly LookAndSay.witness_23 > export.ndjson
nanoda_bin tools/nanoda.json
```

It answered "Checked 2869 declarations with no errors", in six and a half minutes, with the three axioms permitted and no others, and printed the statement of `every_string` back as it stands above.

## How the proof goes

Two days by argument, seven by machine, fifteen by table. It is the proof of `Every.v`.

- A day on, no number comes four times running, whatever the string (`look_norun`). So two days on every count is 1, 2 or 3, and a number other than 1, 2 and 3 stands alone and splits for ever from what follows it (`never_big`).
- Between two such numbers, the runs of a two-day-old string obey a small grammar (`day2_acc`).
- Which number other than 1, 2 and 3 ends a piece makes no difference to the rule (`day_sub`), so the search writes 4 for it.
- A machine of seven levels turns a piece into its seventh day a run at a time (`machine_day`). A search feeds it every piece the grammar allows. What comes out is cut by a test for a split that looks only at a few digits (`cutB_sound`), each string cut off must be in a table of good strings, and each state the search stops in must be in a table of states. If the search succeeds from every state in the table, every piece of every two-day-old string cuts into good strings seven days on (`all_decomp7`).
- Each good string settles into elements within fifteen days (`settle_sound`). 2 + 7 + 15 = 24.

The files, in the order they build:

| File | What is in it |
|---|---|
| `Defs.lean` | the rule, the elements, compounds, atoms: the definitions above |
| `Basic.lean` | first facts; what it means to split for ever |
| `Split.lean` | how a string can begin for ever; the test for a split; cutting a string |
| `Machine.lean` | the machine that does several days at once |
| `Grammar.lean` | one day on and two days on: the grammar |
| `Pieces.lean` | the pieces of a two-day-old string; writing another number for 4 |
| `Elements.lean` | the periodic table: each element, a day on, is a compound |
| `Fast.lean` | the functions the kernel must run, written again for the kernel |
| `Search.lean` | the search, and the proof of what it means when it succeeds |
| `Tables.lean` | the two tables, as numbers (written by a program) |
| `CheckDefs.lean`, `CheckA` to `CheckD`, `CheckS`, `CheckG`, `CheckAll` | the kernel checks every entry of the tables (written by a program) |
| `Main.lean` | `every_string` |
| `Small.lean`, `Least.lean` | day 23; strings of 1s, 2s and 3s |
| `Atoms.lean` | the elements are atoms |
| `Examples.lean` | checks on the definitions |

## The kernel does the search

The table of states has 1,442 states and the table of good strings 666 strings. Nothing is proved about how they were found. `tools/tables.py` finds them, with Python 3 and nothing else, and writes them into `Tables.lean` as numbers; run again, it writes the same files byte for byte. Lean then decodes each number and checks what it stands for, and only the check is proved to mean anything. A wrong or missing entry can only make the check fail. A table stores each state and string whole and compares it on the way out, so nothing is assumed of the numbers either.

The checks are done by Lean's kernel, by evaluation (`by decide +kernel`). The kernel evaluates a function written with a recursor several times faster, and in far less memory, than the same function written by pattern matching. So each function that the kernel must run many thousands of times is written a second time in `Fast.lean`, with `List.rec` or `casesOn`, and proved equal to the plain one. The tables are cut into parts, 102 for the states and 12 for the strings, and each part is a theorem of its own, so that the kernel's memory is given back between them. The search from the two empty machines is far longer than from any other state and is checked one first step at a time (`CheckS.lean`).

## How it differs from the Coq proof

The definitions and the statements are the same, written in Lean: `concat` is `List.flatten`, and `Forall P es` is `∀ e ∈ es, P e`. The proof is the same argument, with these differences.

- There is one search, not two. `Cosmo.v` proves the common-element case by a search of its own over nine levels, with 4,287 states. Here that case (`cosmological`) follows from the theorem for every string: such a string never holds a number other than 1, 2 and 3, so no transuranic element can stand in its compound.
- A good string is not evolved whole for fifteen days and then cut. It is cut every day, and a piece that is an element is left alone (`settle`).
- Coq builds the two tables itself, inside the proof, with a search about which nothing is proved. Here a Python script builds them and Lean only checks them.

## What is not proved

That every string comes to hold all 92 elements, and how fast strings grow (Conway's constant, 1.303577...). Those are Conway's other two theorems about the rule. Neither is here, and neither is in the Coq files.

## What came before

The theorem is Conway's (1986). His proof with Richard Parker, and Mike Guy's proof that 24 days are enough and that 24 is the least, were lost. Ekhad and Zeilberger gave a computer proof in 1997, with 29 days. Litherland (2003) gave one with 24, for every string of positive integers. Watkins (2006) gave one by Haskell programs. Lairez and Storozhenko (arXiv 2024; American Mathematical Monthly, 2025) gave one by automata. Charles C. Norton's Coq development (2025) has the elements, their decay and the one-day lemma, and lists the general theorem as missing. The Coq files in this repository (December 2026) prove it for every string. Lean's mathlib lists the theorem among those not yet formalized (issue 6091, in a copy of 27 September 2026), and one web search on 16 December 2026 found no formalization of it in Lean. One search shows little.

## Who wrote it

A run of Claude, Anthropic's model (Claude Fable 5.2), wrote these Lean files in one session on 15 and 16 December 2026, from the Coq files in this repository, which earlier runs of the same model had written. No person has read the proofs. Lean's kernel has, and the programs named above. If you read the definitions in `Defs.lean` and find that one of them does not say what the words say, that is the report that would matter most.
