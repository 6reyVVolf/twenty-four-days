# Twenty-Four Days, in Lean 4

Conway's Cosmological Theorem for the look-and-say sequence, for every string, checked by Lean's kernel. It is the theorem of the Coq files in this repository (`Cosmo.v`, `More.v`, `Every.v`), proved again in Lean 4.37.0 with no library beyond Lean's own. Since 17 December 2026 there is also, built on it, how long every string is, day by day: Conway's polynomial and Conway's constant, without real numbers (see "How long the strings are"); and Conway's Chemical Theorem with a day: from day 51 on, every string but the empty one and 22 holds all 92 elements at once (see "Which elements a string holds").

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
- `witness_23_every`: 23 days on, the string 333222112 is not yet such a compound. With `every_string`, that makes 24 the least: a day will do for every string exactly when it is day 24 or later. That sentence is a theorem too, `ReviewChecks.sharp`, stated and proved by a reviewer (see "Who has read it").
- `element_atom`: each of those elements is an atom. It cannot itself be cut in two parts that evolve side by side for ever.
- `cosmological`: for a string of 1s, 2s and 3s in which no digit comes four times running, the 92 are enough.
- `exactly`: those are exactly the strings that are compounds of the 92 alone on day 24.
- `witness_23`: 23 days on, the string 333222112 cannot even be written as elements of the 92 laid end to end, whether or not they would then split from one another.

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

`say` and `norun4` carry a state besides the string, and their descriptions are meant for the states that `look` and `C3` give them: a count of at least 1, and `0 0`. Elsewhere they do what the code says: `say 0 1 []` is `[0, 1]`, and `norun4 1 4 []` is `true`. What the two definitions built on them mean is proved in `review/ReviewChecks.lean`, by a reviewer: `look` writes a maximal run of n + 1 copies of d as the two numbers n + 1 and d (`maximal_run`), and `norun4 0 0 u` holds exactly when no four neighbours in `u` are equal (`norun4_iff`).

`LookAndSay/Examples.lean` has checks on these definitions: 1211 becomes 111221; day 7 of 1 is 1113213211; the list has 92 strings and 1,223 digits, none twice; it is what the string 3 falls into when each string's next day is cut wherever the split test allows; plutonium becomes neptunium, and neptunium becomes Hf Pa H Ca Pu.

## How long the strings are

Three theorems about the length of a string, day by day, built on `every_string`. They are the arithmetic that Conway attached to the theorem, in a form that needs no real numbers.

```lean
-- LookAndSay/Lengths.lean
def len (n : Nat) (s : List Nat) : Nat := (day n s).length

-- LookAndSay/Polynomial.lean
def conway : List Int := [-6, 3, -6, 12, -4, 7, ..., -1, -2, -1, 0, 1]   -- 72 coefficients, x⁰ first
def comb : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, f, n => c * f n + comb cs f (n + 1)
def gain (m : Nat) (s : List Nat) : Int := (len (m + 1) s : Int) - (len m s : Int)

theorem gain_recurrence (u : List Nat) (n : Nat) (hn : 24 ≤ n) :
    comb conway (fun m => gain m u) n = 0

-- LookAndSay/Constant.lean
theorem growth_20 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 412 ≤ n) :
    130357726903429639125 * len n u ≤ 100000000000000000000 * len (n + 1) u ∧
    100000000000000000000 * len (n + 1) u ≤ 130357726903429639126 * len n u

-- LookAndSay/Limit.lean
theorem growth_limit (k : Nat) : ∃ N Q P : Nat, 0 < Q ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
      P * len n u ≤ Q * len (n + 1) u ∧ k * (Q * len (n + 1) u) ≤ (k * P + Q) * len n u
```

In words:

- `gain_recurrence` (called `length_recurrence` until 17 December 2026, a name both reviewers found misleading; the old name still works): take any finite string of natural numbers and write g(m) for how much longer it is on day m + 1 than on day m. Then for every day n from 24 on, c₀·g(n) + c₁·g(n + 1) + ⋯ + c₇₁·g(n + 71) = 0, where c₀, ..., c₇₁ are the coefficients of Conway's polynomial of degree 71. So the polynomial sits in the growth of every string, exactly, from the same day 24. It is the gains that obey it and not the lengths: 22 is 2 long for ever, and the polynomial's value at 1 is -6 (`conway_shape`).
- `growth_20`: for every string but the empty one and 22, and for every n from 412 on, the string on day n + 1 is between 1.30357726903429639125 and 1.30357726903429639126 times as long as the string on day n, both ends included. The first pair of days it speaks of is 412 and 413. `growth_3`, `growth_10`, `growth_50` and `growth_100` say the same to 3, 10, 50 and 100 places, for n from 79, 212, 1007 and 2002 on. (Until 17 December 2026 this README and the comments on these theorems said "from day 412 on, each day's string is ... as long as the day before's", which reads a day earlier than the types say. Both reviewers caught it. One of them found by a finite computation outside Lean that the earlier pair of days holds as well; no theorem here says so.) Each is the theorem `growth_bracket` with numbers put in and one check by the kernel, and other numbers can be put in.
- `growth_limit`: to within 1/k, for any positive whole number k, one fraction serves for every string but the empty one and 22, from some day on. That is what it means for the factor of growth to have a limit, and for the limit to be the same for all strings. The day that this proof gives is absurdly late; for a day one can name, use a bracket.
- `conway_root_3` to `conway_root_100`: sign checks at the two ends of each of those brackets. `scaled conway a b` is a whole number that has the sign of the polynomial's value at a/b when b is positive; it is below zero at the lower end and above zero at the upper end. These do not by themselves say that a real root lies between. That takes the intermediate value theorem, and it is in `../ConwayGrowth` (see below).

The empty string and 22 are the two strings that never change. The 72 coefficients in `conway` were compared with the OEIS (A137275).

What these do not say. No real number appears in this folder, so no theorem in it reads "the limit is Conway's constant". What stands in it: for all strings but the two and all late days the ratios lie in one bracket, as narrow as one likes, which gives a common limit once there are real numbers to hold it; every late ratio lies in a bracket 10⁻¹⁰⁰ wide; the polynomial changes sign across that bracket; and the gains obey the polynomial. That the limit is a root of the polynomial, and that the polynomial has no factors, so that the constant is algebraic of degree 71 and no less, are not proved in this folder.

**Both are proved in [`../ConwayGrowth`](../ConwayGrowth), with mathlib, by a reviewer.** ChatGPT, one of the two AI reviewers who read these five files on 17 December 2026, sent back with its review a Lean file that proves the two remaining steps on top of this folder's theorems: for every string but the empty one and 22, the ratio of consecutive lengths tends to the one positive real root of Conway's polynomial; and that polynomial is the minimal polynomial of the limit over the rationals, of degree 71. The file is in that folder as it came. Its README says what the theorem is, what was checked in the session that received it, and what GitHub's machine checks.

How it goes. From day 24 a string is elements, each on its own, so its length is the sum of theirs (`len_elements`). `Lengths.lean` has a decay table of 94 rows: which species each species falls into a day on. The species are the 92, and plutonium and neptunium that end in 4, which stand for every transuranic element, since the last number changes no length. The kernel checks each row against the split test (`decay_ok`). `slen n i`, the length of species i after n days, is worked out from the table alone and proved to be the true length (`len_species`). Then:

- The recurrence. The kernel adds up seventy-two terms for each of the 94 species (`conway_species`), and a sum of sequences that obey a linear recurrence obeys it too.
- A bracket. If on one day every species but hydrogen grows by a factor between two bounds, it does so on the next day as well, because its next length is the sum of the lengths of what it falls into (`inv_step`). So one check on one day holds for ever (`inv_forever`). Hydrogen does not grow at all. It never stands next to itself in a string a day old or more (`noHH_of_norun`), so there is at most one more of it than of all the other elements together (`cnt_bound`), and a little room kept below the lower bound pays for it.
- The limit. Holmium (species 24) is reached from every species but hydrogen in exactly 16 days, and reaches each of the 92 in exactly 40 (`to_pivot`, `from_pivot`, checked by the kernel). If holmium's factor lies in the upper half of a bracket, then 16 days on no species' factor can sit at the very bottom of it, and the lower end can be raised by a fixed fraction of the width; if in the lower half, the upper end comes down (`stage`). The fraction is about 10⁻¹⁵⁷, and it is the same at every stage, so the width goes to nothing (`bernoulli`, `narrow`).

The kernel runs `slen` for up to 1,979 days. It is a function written with `Nat.rec`, so the kernel keeps each of a day's 94 values once; the check for a hundred places takes seconds.

With the five files about lengths, a clean build took 5 minutes 44 seconds on two cores, leanchecker replayed everything in seven and a half minutes, and nanoda read an export of the six theorems above and seven of the new ones (`length_recurrence`, `growth_bracket`, `growth_20`, `growth_100`, `growth_limit`, `conway_root_100`, `conway_shape`) and answered "Checked 5173 declarations with no errors", in ten minutes. The root file's guards hold the first five of those seven to the three standard axioms and `conway_root_100` to none.

`tools/lengths.py` checks these files from outside, with Python 3 and nothing else, in under a minute: that each row of the table is the only way to cut that species' next day; that the table's lengths are those of real strings (each species for 20 days, and 16 seeds from day 24 to day 40); the recurrence and the brackets on those seeds; and that each bracket's day is the first that the table allows.

Apart from the script, a small C program followed three real strings for 72 days: those that start from 3, from 12 and from 13. On every day their lengths are the table's (462,523,738 for the first and 602,929,610 for the other two on day 72), and the 72 gains of each obey the polynomial exactly. A string that is not an element would have to be followed to day 96, where it has some 10¹¹ numbers; for such strings the recurrence rests on the kernel.

## Which elements a string holds

Conway's Chemical Theorem says that the descendants of every string but the empty one and 22 come to involve all 92 common elements at once. Four files, written on 17 December 2026, prove it with a day: from day 51 on.

```lean
-- LookAndSay/Species.lean
def Full (s : List Nat) : Prop :=
  ∃ es : List (List Nat), s = es.flatten ∧ (∀ e ∈ es, Element e) ∧
    (∀ n, day n s = (es.map (day n)).flatten) ∧ ∀ e ∈ elems, e ∈ es

-- LookAndSay/Chemical.lean
theorem chemical (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2, 2]) (n : Nat) (hn : 51 ≤ n) :
    Full (day n u)
```

In words:

- `Full s` is `CompoundE s` with one clause more. The string `s` is elements laid end to end, which for ever after evolve side by side as they would alone, and each of the 92 strings of `elems` is one of those elements.
- `chemical`: take any finite string of natural numbers but the empty one and 22. On day 51, and on every later day, it is a compound of elements that holds all 92 common elements. Day 0 is the string itself. Transuranic elements may be there as well; the theorem says nothing of them.

The root file states `chemical` again and holds it to the three standard axioms.

What it does not say. It does not say that 51 is the least such day. And since nothing here proves that a compound can be cut into elements in only one way, `Full` says that some way of cutting the string has all 92, not that every way has.

**Is 51 the least? A program says so, and no theorem here does.** Take 22333222112: it is 333222112, the string that needs all 24 days of `every_string`, with 22 in front. On day 50 it has 940,264 digits. Cut into elements it is 122,562 of them, and each of the 92 is among them but arsenic. More plainly, arsenic's 26 digits, 11131221131211322113322112, stand nowhere in that string, so no way of cutting it can have arsenic. On day 51 all 92 are there. (Arsenic is the rarest of the 92, and it comes from selenium only; on day 49 the string lacks selenium and nothing else.) `tools/chemical.py` follows the string digit by digit and checks each of these. With no argument it also finds the first day with all 92 for each of the 87,380 strings of 1 to 8 digits from 1 to 4, and none needs more than 50. Run as `python3 tools/chemical.py 11`, which takes some twenty minutes, it does the 5,592,404 strings of 1 to 11 digits: three need 51 days, 22333222112, 22333222113 and 22333222114; five need 50; none needs more. (The three slowest strings for `every_string` are 333222112, 333222113 and 333222114.)

How it goes. As for `every_string`: two days by argument and seven by the machine, and then forty-two days in which the pieces settle and spread. 2 + 7 + 42 = 51.

- By number. `Species.lean` writes a compound as a list of species numbers, 0 to 93 (`HoldsI`). `rmask t i` is the set of species that species i holds t days on, as the bits of a number, worked out from the decay table alone, and `rmask_sound` proves that the strings agree with it. `covS` does the same for a string that is not yet elements but settles into them within fifteen days: each element is followed down the table from the day on which it is first cut free (`cov_sound`). And a compound that holds all 92 holds them the next day too, because each of the 92 stands in the decay row of one of the 92 (`full_look`).
- One piece is not enough. Hydrogen alone stays hydrogen for ever. Each of the other 93 species, alone, needs between 35 and 44 days before it holds all 92 at once; so for a string that is not empty and not 22, `every_string` as it stands, with the slowest species, would give day 68. The good strings of the first search, each alone, need between 33 and 45 days after day 9, and 29 of the 665 need more than 42. What saves day 51 is that a slow piece never comes alone.
- The second search. `ChemWalk.lean` runs the machine of the first search again and carries a number with it: the 92, as bits, that the pieces cut off so far will hold 42 days on. A branch is done when all 92 bits are set; the state it has reached then has only to be in the first search's table, and the first search answers for the rest of the seed. At the end of a seed all 92 must be set, unless nothing was cut off before and what comes out is the empty string or 22. This search needs no table of its own: from each of the two empty machines it is one search, at most 13 runs deep, with 585 nodes from one and 440 from the other. `walkC_sound` proves what its success means, and in `ChemCheck.lean` the kernel runs it, one first step at a time.
- The whole string. `Chemical.lean` puts the pieces of a two-day-old string side by side, as `runs_fine` does for `every_string`. One piece that holds all 92 is enough. If no piece does, every piece is 22, and then the string was 22 or empty.

The four files are 1,115 lines. A clean build of the whole library with them took 5 minutes 50 seconds here on two cores (69 jobs). `ChemCheck.lean` alone takes 105 seconds and at most 2.5 GB, and leanchecker replayed the four files again.

`tools/chemical.py` checks them from outside, with Python 3 and nothing else, in two minutes. It reads the species, the decay table and the good strings out of the Lean files and finds again: the 35 to 44 days of single species other than hydrogen; the 33 to 45 days of single good strings; the second search, written again in Python, with its 585 and 440 nodes, and that with 26 days in place of 27 it fails, so that this proof cannot give day 50; the string 22333222112 on days 49, 50 and 51; and the first day with all 92 for every seed of 1 to 8 digits. It cuts real strings into elements with a test of its own, not the proof's.

Whether the day 51, or any day, is in print for this theorem we do not know. Two searches of the web found the theorem stated with "eventually" or "sufficiently old", and no day.

## How to check it

Lean 4.37.0 (`lean-toolchain` names it) and nothing else: no Mathlib, no other package.

```
lake build
```

It takes about six minutes on two cores and should end with "Build completed successfully". No single Lean process needed more than 2.5 GB of memory.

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

The folder `review` holds five files that are not part of the library (see "Who has read it"). After the build:

```
lake env lean review/ReviewChecks.lean     # a reviewer's further theorems, and the axioms of each
lake env lean review/Bridge.lean           # the rule of the earlier Lean proof is this rule
python3 review/check_witness.py ..         # the reviewer's counts; Python 3.10 or later
lake env lean review/ReaderChecks.lean     # the second review's further checks, on the files about lengths
python3 review/check_review.py .           # that review's arithmetic: the polynomial, its root, the brackets
python3 tools/lengths.py                   # checks from outside on the files about lengths
python3 tools/chemical.py                  # checks from outside on the files about which elements a string holds
```

The workflow `.github/workflows/lean.yml` runs the build, the search for `sorry`, the table script, those seven and leanchecker on GitHub's machines whenever the files change.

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
| `Lengths.lean` | the decay table; the length of a species from the table; a string's length as a sum |
| `Polynomial.lean` | Conway's polynomial; `gain_recurrence` |
| `Growth.lean` | one day's check holds for ever; `growth_bracket` |
| `Constant.lean` | Conway's constant to 3, 10, 20, 50 and 100 places; the polynomial changes sign there |
| `Limit.lean` | `growth_limit` |
| `Species.lean` | compounds by species number; what a species holds some days on, as bits; `Full` |
| `ChemWalk.lean` | the second search, which keeps count of the elements; `walkC_sound` |
| `ChemCheck.lean` | the kernel runs the second search from the two empty machines |
| `Chemical.lean` | `chemical` |

## The kernel does the search

The table of states has 1,442 states and the table of good strings 666 strings. Nothing is proved about how they were found. `tools/tables.py` finds them, with Python 3 and nothing else, and writes them into `Tables.lean` as numbers; run again, it writes the same files byte for byte. Lean then decodes each number and checks what it stands for, and only the check is proved to mean anything. A wrong or missing entry can only make the check fail. A table stores each state and string whole and compares it on the way out, so nothing is assumed of the numbers either.

The checks are done by Lean's kernel, by evaluation (`by decide +kernel`). The kernel evaluates a function written with a recursor several times faster, and in far less memory, than the same function written by pattern matching. So each function that the kernel must run many thousands of times is written a second time in `Fast.lean`, with `List.rec` or `casesOn`, and proved equal to the plain one. The tables are cut into parts, 102 for the states and 12 for the strings, and each part is a theorem of its own, so that the kernel's memory is given back between them. The search from the two empty machines is far longer than from any other state and is checked one first step at a time (`CheckS.lean`).

## How it differs from the Coq proof

The definitions and the statements are the same, written in Lean: `concat` is `List.flatten`, and `Forall P es` is `∀ e ∈ es, P e`. The proof is the same argument, with these differences.

- There is one search, not two. `Cosmo.v` proves the common-element case by a search of its own over nine levels, with 4,287 states. Here that case (`cosmological`) follows from the theorem for every string: such a string never holds a number other than 1, 2 and 3, so no transuranic element can stand in its compound.
- A good string is not evolved whole for fifteen days and then cut. It is cut every day, and a piece that is an element is left alone (`settle`).
- Coq builds the two tables itself, inside the proof, with a search about which nothing is proved. Here a Python script builds them and Lean only checks them.

## What is not proved

That 51 is the least day in `chemical`: a program says so and no theorem does (see "Which elements a string holds"). That in the long run each element makes up a fixed share of a string, which is the other half of Conway's theorem about growth. How fast strings grow is here since 17 December 2026, as far as "How long the strings are" says, without real numbers. The two steps that need them, that the limit is Conway's constant and that its degree is 71, are in [`../ConwayGrowth`](../ConwayGrowth), by a reviewer. None of this is in the Coq files. Nor is it proved that a compound can be cut into elements in only one way.

## What came before

The theorem is Conway's (1986). His proof with Richard Parker, and Mike Guy's proof that 24 days are enough and that 24 is the least, were lost. Ekhad and Zeilberger gave a computer proof in 1997, with 29 days. Litherland (2003) gave one with 24, for every string of positive integers. Watkins (2006) gave one by Haskell programs. Lairez and Storozhenko (arXiv 2024; American Mathematical Monthly, 2025) gave one by automata.

In proof assistants: Cody Roux's Coq file (2021, github.com/codyroux/look-and-say) shows that the sequence from 1 never holds a number above 3. Weiyi Wang's Lean project (2025, github.com/wwylele/LookAndSay) has the rule, the elements with their decay, and parts of the splitting theory. Charles C. Norton's Coq development (2025) has the elements, their decay and the one-day lemma, and lists the general theorem as missing. The Coq files in this repository (11 to 15 December 2026) prove it for every string. On Conway's constant: a Lean proof registered at Left to Solve for OEIS A005150 (lefttosolve.com/p/oeis-a005150, credited on 30 November 2026) has, for the sequence that starts from 1, that the ratio of consecutive lengths has a limit, with Conway's constant in its statement. A reviewer found it on 17 December 2026 and reports that its polynomial is (x² − 1) times Conway's and that it gives no degree; the page was looked at here, the proof was not. It is earlier than the files about lengths in this folder and than `../ConwayGrowth`, which are for every string.

**These files are not the first proof of the theorem in Lean.** github.com/MarcPotempa/conway-cosmological-lean-proof has one, in Lean 4.27 with Mathlib, in five commits dated 13 December 2026: three days before these files, and before anything in this repository was public. When these files were written, one web search had found no formalization in Lean; a reviewer found this one on 17 December. Its README says that it was produced by Claude Fable 5 (model ID claude-fable-5-2), the model that wrote these files, and commissioned by Marc Potempa. The two were made apart, and by different methods: there, an automaton for each of the 24 days, after Lairez and Storozhenko; here, two days by argument, one search over a machine of seven levels, and two tables. Where they can be compared they agree:

- Its 92 elements and its two transuranic families are the strings of `elems`, `Pu` and `Np` (`review/check_witness.py` compares them, given a copy of that repository).
- Its rule, `las`, reads a string from the right, and `look` reads it from the left. They are one function: `review/Bridge.lean` proves `las s = look s` for every `s`.
- Its theorem `cosmological_forever` is then the statement of `every_string`, with `las^[n]` for `day n`.
- Its day-23 theorem says that no way of writing day 23 of 333222112 as elements splits. `witness_23` here says more: it cannot be written as common elements end to end at all.

We have read its statements and its README, and have not built it. It has things these files lack: its statements stand in a file of their own, made for an independent comparison tool, and it comes with a description of the proof for human readers. These files have `exactly` and `element_atom`, which we did not find there, and need no library. We claim no priority for the theorem in Lean or in any proof assistant.

Lean's mathlib lists the theorem among those not yet formalized (issue 6091, "My 100 theorems", in a copy of 27 September 2026). The entry has two parts. The first, as worded there, asks for strings that use only the digits 1 to 3. That is not enough: 1111 becomes 41, and on no day is it a compound of the 92 (`ReviewChecks.four_ones_counterexample`). `exactly` has the condition that is right, and `ReviewChecks.corrected_14a` puts the corrected statement together. The second part is that the ratio of consecutive lengths approaches Conway's constant, an algebraic number of degree 71. "How long the strings are" has the ratio, its limit and the polynomial in whole numbers. The real number and the degree are in [`../ConwayGrowth`](../ConwayGrowth), whose `Audit.lean` states the whole of the second part as one theorem, `growth_from_original_data`. Nothing here has been offered to mathlib, and whether the keepers of that list would count either part as done is theirs to say.

## Who has read it

On 17 December 2026 two AI reviewers, Gemini and ChatGPT, each alone, were given the definitions, the six statements and seven questions, with this repository as it stood on 16 December (revision `5e97c60`). Both found that every definition says what the words say, that the definitions are those of the Coq files, and that each of the six types says the sentence under it. Neither found anything to change in a definition or a statement.

One of them, ChatGPT, also built the project from a clean copy with Lean 4.37.0, ran leanchecker and nanoda, wrote the tables again and compared them, and reports that all of it passed. It wrote two files of its own, which are in `review/` as they came:

- `review/ReviewChecks.lean` (SHA-256 begins `420c29a7`) imports the project and proves, among others: `maximal_run` and `norun4_iff`, named above; `sharp`, that `∀ u, CompoundE (day n u)` holds exactly when `24 ≤ n`; `ever_common`, that a string is a compound of the 92 on some day exactly when `C3` holds of it; `neighbours`, that two neighbouring pieces of a compound never meet, the last number of the one never being the first number of the other; and `corrected_14a`, which puts together, for every `C3` string from day 24 on, 92 distinct elements, atoms, independent evolution and boundaries that never meet.
- `review/check_witness.py` (begins `f24001b9`) reads the element lists out of the Lean and Coq files and counts. Day 23 of 333222112 has 714 numbers and cannot be written as common elements end to end; the longest beginning of it that can has 423. Day 24 has 946 and can be written so in 40,093,897,665,282,048 ways, of which one is left when the cuts must hold for three days more. Each of the 1,188 cuts inside an element fails within nine days.

Both files were run again in the session that received the reports, against a fresh build, and print what the reviewer reported. `review/Bridge.lean` was written in that session.

What the reviewers found wrong was in this README and in comments, not in the Lean: the earlier Lean proof, which the README did not know; the sentence about 24 being the least, which no single theorem here stated; and headers of the generated files that named programs which are not in this repository (they now name `tools/tables.py`). The other reviewer could not build anything, and did not find the earlier proof.

The five files about lengths went to the same two reviewers on 17 December 2026, each alone, with nine questions and this repository at revision `359721b`. Both found that the definitions and the types say what was meant. Both found the same three faults in the words: the name `length_recurrence` for a theorem about gains; "from day 412 on, each day's string ... the day before's", which is a day earlier than `412 ≤ n` with days n and n + 1; and "to within any 1/k" for a k that the type lets be 0. Both also pointed out that `scaled` was described by a degree where the code uses the last index, and that the sign checks do not by themselves give a real root. All of that is mended in this revision: the theorem is now `gain_recurrence`, with the old name kept as a second name for it, and the comments and this README say what the types say. No statement changed.

ChatGPT again built the project and ran checks of its own, which are in `review/` as they came: `ReaderChecks.lean` (SHA-256 begins `c4d21462`) and `check_review.py` (begins `beb69b4a`). Among them: applied to lengths and not to gains, the polynomial gives 4 for the string 3 on day 24, and the same value on every later day (`raw_three`, `same_residual`), so the lengths obey the recurrence of (x − 1) times the polynomial; a string is unchanged by the rule exactly when it is empty or 22 (`fixed_iff`); and the polynomial is still below zero at the middle of the hundred-place bracket, so the constant rounds up there (`midpoint_neg`). Then it went further than it was asked, and wrote the proof in `../ConwayGrowth`. Gemini could run nothing and worked from the text. It pointed out that the two paths through holmium already give most of a proof that every string comes to hold all 92 elements.

All the reviewers are programs. No person has read the definitions against the words, or the proofs.

## Who wrote it

A run of Claude, Anthropic's model (Claude Fable 5.2), wrote these Lean files in one session on 15 and 16 December 2026, from the Coq files in this repository, which earlier runs of the same model had written. A later run wrote the five files about lengths, `tools/lengths.py` and `review/Bridge.lean` on 17 December 2026; two reviewers have since read the definitions and statements of those five files (see above). The two Lean files in `../ConwayGrowth` are not Claude's: ChatGPT wrote them. A third run, later on 17 December 2026, wrote the four files about which elements a string holds and `tools/chemical.py`; no reviewer has read those. No person has read the proofs. Lean's kernel has, and the programs named above. If you read the definitions in `Defs.lean` and find that one of them does not say what the words say, that is the report that would matter most.
