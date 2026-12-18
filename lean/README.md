# Twenty-Four Days, in Lean 4

Conway's Cosmological Theorem for the look-and-say sequence, for every string, checked by Lean's kernel. It is the theorem of the Coq files in this repository (`Cosmo.v`, `More.v`, `Every.v`), proved again in Lean 4.37.0 with no library beyond Lean's own. Since 17 December 2026 there is also, built on it, how long every string is, day by day: Conway's polynomial and Conway's constant, without real numbers (see "How long the strings are"); and Conway's Chemical Theorem with a day: from day 51 on, every string but the empty one and 22 holds all 92 elements at once, and no earlier day will do, which a reviewer proved (see "Which elements a string holds"). Since 18 December 2026 there is also how much of each element a string holds: from day 278 on, the 92 abundances of Conway's Periodic Table, as he printed them, are right for every string but those two, to within one unit of their last place; a reviewer has proved that day 259 is the first on which that is so, and that every share has a limit (see "How much of each element").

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

The empty string and 22 are the two strings that never change. The 72 coefficients in `conway` were compared with the OEIS (A137275) and, on 18 December 2026, with the polynomial as Conway's paper prints it (see "How much of each element").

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

Conway's Chemical Theorem says that the descendants of every string but the empty one and 22 come to involve all 92 common elements at once. Four files, written on 17 December 2026, prove it with a day: from day 51 on. A reviewer's file, which came the same day, proves that no earlier day will do, and that a string can be cut into elements in only one way.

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

What it does not say. `chemical` does not say that 51 is the least such day. And `Full` says that some way of cutting the string into elements has all 92, not that every way has. The library proves neither. A reviewer's file proves both (see "Who has read it"). It imports the library as it stands and is checked with it:

```lean
-- review/ChemicalSharp.lean, a reviewer's file
def Cutting (s : List Nat) (es : List (List Nat)) : Prop :=
  s = es.flatten ∧ (∀ e ∈ es, Element e) ∧ ∀ n, day n s = (es.map (day n)).flatten

theorem unique_cutting {s : List Nat} {es fs : List (List Nat)}
    (h : Cutting s es) (k : Cutting s fs) : es = fs

theorem full_iff_every (s : List Nat) :
    Full s ↔ CompoundE s ∧ ∀ es, Cutting s es → ∀ e ∈ elems, e ∈ es

theorem persists {s : List Nat} (h : Full s) (t : Nat) : Full (day t s)

theorem sharp (n : Nat) :
    (∀ u : List Nat, u ≠ [] → u ≠ [2,2] → Full (day n u)) ↔ 51 ≤ n

def methuselum (m : Nat) : List Nat := [2,2,3,3,3,2,2,2,1,1,m]

theorem methuselum_iff {m : Nat} (hm : m ≠ 1) (n : Nat) :
    Full (day n (methuselum m)) ↔ 51 ≤ n
```

In words:

- `unique_cutting`: `Cutting s es` says of a list `es` what `CompoundE s` asks some list to be: elements that laid end to end are `s` and for ever after evolve side by side. Two such lists for one string are the same list. So a string is cut into elements in one way or in none, and for a compound "some way of cutting it has all 92" and "every way has" are one sentence (`full_iff_every`).
- `persists`: a string that holds all 92 holds them on every later day.
- `sharp`: for a day n, the sentence "every string but the empty one and 22 holds all 92 on day n" is true exactly when n is 51 or more. So no day before 51 will do in `chemical`.
- `methuselum_iff`: the string 2233322211 with one more number m after it, any natural number but 1, holds all 92 on day n exactly when n is 51 or more. With 2 for m it is 22333222112.

**The string that needs all 51 days.** Take 22333222112. Conway's paper shows it, with any number above 1 for its last, under the name Methuselum, in his Figure 2, with its first split on day 9. (A reviewer read that there; the paper could not be opened in the session that wrote this section. A later session read it, and found the figure's first dot on its tenth line, which is day 9. What else it found is under "How much of each element".) Litherland's article, looked at here, says that Guy found atoms of longevity 24 and that dropping their first two digits leaves strings of longevity 24 too. 333222112, the string of `witness_23`, is this one without its first two digits. On day 50 the long string has 940,264 digits. Cut into elements it is 122,562 of them, and each of the 92 is among them but arsenic. More plainly, arsenic's 26 digits, 11131221131211322113322112, stand nowhere in that string. On day 51 all 92 are there. (Arsenic is the rarest of the 92, and it comes from selenium only; on day 49 the string lacks selenium and nothing else.)

Two programs and a proof say so. `tools/chemical.py` follows the string digit by digit and checks each of these figures. So does the reviewer's `review/check51.py`, which shares nothing with it. The reviewer's proof does not build the long string. In the kernel it cuts day 24 of the string into elements (958 numbers and 124 elements, by the reviewer's program) and follows each of them down the decay table for 26 days more: the bit for arsenic stays clear (`check24`). A clear bit gives a cutting of that element's descendants with no arsenic in it (`rmask_clear`). Laid end to end these are a cutting of day 50 without arsenic, and since a string has only one cutting, day 50 is not `Full` (`no_arsenic`, `late`). The kernel does this for the last numbers 2, 3 and 4, and any other last number but 1 goes as 4 does (`avoids_arsenic`).

Shorter strings do not need so long. With no argument `tools/chemical.py` finds the first day with all 92 for each of the 87,380 strings of 1 to 8 digits from 1 to 4: 22 never holds them, and none of the others needs more than 50 days. Run as `python3 tools/chemical.py 11`, which takes a quarter of an hour, it does the 5,592,404 strings of 1 to 11 digits. Of those, 22 never holds them; three need 51 days, 22333222112, 22333222113 and 22333222114; five need 50, which are 221, 22122, 2233322112, 2233322113 and 2233322114; and no other needs more than 49. The reviewer's program finds the same eight. (For `every_string`, among the strings of 1 to 9 digits from 1 to 4, the three that need all 24 days are 333222112, 333222113 and 333222114, which are the three slow strings here without their first two digits. They are not the only ones: 22333222112 and 22333222113 need all 24 days too. On day 23 neither can be written as common elements end to end, by a small search made here after the automatic review had said so.)

Which strings need all 51 days? `methuselum_iff` proves it of 2233322211m for every m but 1. The reviewer's report describes all of them: any number of blocks 2233322211m, each with an m other than 1, 2 and 3, and after them nothing, or 22, or 22333222112, or 22333222113, or 22333222113 followed by 22 (the empty string and 22 alone are left out). This rests on a finite search and an argument in the report. It is not proved in Lean. The search was run again here and prints what the report says; the argument was read and not checked.

How it goes. As for `every_string`: two days by argument and seven by the machine, and then forty-two days in which the pieces settle and spread. 2 + 7 + 42 = 51.

- By number. `Species.lean` writes a compound as a list of species numbers, 0 to 93 (`HoldsI`). `rmask t i` is the set of species that species i holds t days on, as the bits of a number, worked out from the decay table alone, and `rmask_sound` proves that the strings agree with it. `covS` does the same for a string that is not yet elements but settles into them within fifteen days: each element is followed down the table from the day on which it is first cut free (`cov_sound`). And a compound that holds all 92 holds them the next day too, because each of the 92 stands in the decay row of one of the 92 (`full_look`).
- One piece is not enough. Hydrogen alone stays hydrogen for ever. Each of the other 93 species, alone, needs between 35 and 44 days before it holds all 92 at once; so for a string that is not empty and not 22, `every_string` as it stands, with the slowest species, would give day 68. The good strings of the first search, each alone, need between 33 and 45 days after day 9, and 29 of the 665 that are not 22 need more than 42. What saves day 51 is that a slow piece never comes alone.
- The second search. `ChemWalk.lean` runs the machine of the first search again and carries a number with it: the 92, as bits, that the pieces cut off so far will hold 42 days on. A branch is done when all 92 bits are set; the state it has reached then has only to be in the first search's table, and the first search answers for the rest of the seed. At the end of a seed all 92 must be set, unless nothing was cut off before and what comes out is the empty string or 22. This search needs no table of its own: from each of the two empty machines it is one search, at most 13 runs deep, with 585 nodes from one and 440 from the other. `walkC_sound` proves what its success means, and in `ChemCheck.lean` the kernel runs it, one first step at a time.
- The whole string. `Chemical.lean` puts the pieces of a two-day-old string side by side, as `runs_fine` does for `every_string`. One piece that holds all 92 is enough. If no piece does, every piece is 22, and then the string was 22 or empty.

The four files are 1,115 lines. A clean build of the whole library with them took 5 minutes 50 seconds here on two cores (69 jobs). `ChemCheck.lean` alone takes 105 seconds and at most 2.5 GB, and leanchecker replayed the four files again. nanoda, the second checker (see "How to check it"), read an export of `chemical`, `every_string`, `gain_recurrence` and `growth_limit` with all that they rest on: 5,320 declarations, no errors.

`tools/chemical.py` checks them from outside, with Python 3 and nothing else, in two minutes. It reads the species, the decay table and the good strings out of the Lean files and finds again: the 35 to 44 days of single species other than hydrogen; the 33 to 45 days of single good strings; the second search, written again in Python, with its 585 and 440 nodes and its 2,219 and 1,655 hand-overs, each to a state that is in the first search's table, and that with 26 days in place of 27 it fails, at 6 ends and at 2, so that this proof cannot give day 50; the string 22333222112 on days 49, 50 and 51; and the first day with all 92 for every seed of 1 to 8 digits. It cuts real strings into elements with a test of its own, not the proof's.

Is the day in print? We did not find it, and this is how it was looked for. The theorem is stated without a day: Litherland's article says it of any "sufficiently old descendant", and both reviewers read Conway's own statement the same way. Litherland's notes on his programs say that a notebook among them works out the earliest day by which, starting from any common element, all the common elements are present at once, and they print no number. One reviewer compiled that package's table program, repeated the notebook's test on its matrix and gets 44, the figure above. With the 24 days of the Cosmological Theorem that makes day 68 for every string. The same reviewer reads in Conway's proof, for the elements, an explicit and far more generous bound: 400 days after an element other than hydrogen is first there. In this session the article, those notes and Lairez and Storozhenko's paper were looked at for a day, through a tool that reads a page and answers questions about it, and two searches of the web were made. The reviewers between them also went through Conway's paper, Ekhad and Zeilberger, Watkins, and the entry A005150 of the OEIS with its comments. None of these has the day 51, or any exact day for every string. Martín's "Look-and-Say Biochemistry" (American Mathematical Monthly, 2006) none of us could read in full. No more is claimed than that. On 18 December 2026 a later session read Conway's paper itself (see "How much of each element"): his Chemical Theorem is stated with no day, and the 400 days are in its proof, on page 13.

## How much of each element

Conway's paper has a Periodic Table (Eureka 46, pages 8 and 9) that gives each of the 92 common elements an abundance: how many of every million atoms are of that element, in the long run. Each is printed to eleven figures. His Arithmetical Theorem (page 13) says that in every string made of common elements, other than the empty one and 22, the relative abundances of the common elements tend to fixed values, all of them positive. Three files, written on 18 December 2026, hold the printed numbers themselves to that. They prove that from a named day on the shares in every string are those numbers, to within one unit of the last printed place; and then the like of the same numbers rounded afresh, to within half a unit. They do not prove that the shares tend to anything. A reviewer has since proved that, and the first days on which the two tables hold; both are further down.

```lean
-- LookAndSay/Abundance.lean
def Cut (s : List Nat) (es : List (List Nat)) : Prop :=
  s = es.flatten ∧ (∀ e ∈ es, Element e) ∧ ∀ n, day n s = (es.map (day n)).flatten
def occ (a : List Nat) : List (List Nat) → Nat
  | [] => 0
  | e :: es => (if e = a then 1 else 0) + occ a es

-- LookAndSay/PeriodicTable.lean, written by tools/eureka.py
def printedL : List Nat := [102562852490, 56072543129000, ...]   -- 92 numbers, in the order of elems
def ulpL : List Nat := [10, 1000, ...]
def roundedL : List Nat := [102562852490, 56072543129000, ...]
def printed (j : Nat) : Nat := printedL.getD j 0
def ulp (j : Nat) : Nat := ulpL.getD j 0
def rounded (j : Nat) : Nat := roundedL.getD j 0

theorem periodic_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length

theorem rounded_table (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 304 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length

theorem printed_high : (List.range 92).filter (fun j => Nat.beq (rounded j + ulp j) (printed j))
    = [2, 7, 17, 40, 45, 46, 56, 58, 68, 86, 90]
theorem printed_low : (List.range 92).filter (fun j => Nat.beq (rounded j) (printed j + ulp j))
    = [36, 70, 78, 79]
theorem printed_right :
    ((List.range 92).filter (fun j => Nat.beq (rounded j) (printed j))).length = 77
```

In words:

- `Cut s es` is the body of `CompoundE s` with the list named: the strings of `es` are elements, laid end to end they are `s`, and for ever after they evolve side by side. `occ a es` is how many entries of the list `es` are the string `a`. `species j`, for j below 92, is entry j of `elems`.
- `printed j` is the abundance that the paper prints for that element, as a whole number of atoms in every 10¹⁵. The paper has atoms per million, so uranium's 102.56285249 is 102562852490. `ulp j` is one unit of its last printed place on that scale: 10 for uranium, whose abundance has eight decimals.
- `periodic_table`: take any finite string of natural numbers but the empty one and 22, and any day n from 278 on. Day 0 is the string itself. That day's string has a cutting into elements in which each of the 92 common elements has the share of the atoms that the paper prints for it, to within one unit of the last printed place, both ends included. The share is of all the atoms of the cutting, transuranic ones among them; those are none of the 92. It is one cutting for all 92.
- `rounded_table`: `rounded j` is a second table of 92 numbers on the same scale. On every day from 304 on, in a cutting of the same strings, each of the 92 has a share within half a unit of the last printed place of `rounded j`, both ends included. So on each of those days `rounded j` is a nearest number of that place to the day's share. That it is the only nearest, and in every cutting, needs "less than" where this theorem has "at most"; a reviewer has proved that (see "The first days", below).
- `printed_high`, `printed_low`, `printed_right`: the two tables are the same for 77 of the 92. For eleven the printed number is one unit of its last place above the rounded one: protactinium, thorium, xenon, tellurium, cadmium, palladium, chlorine, aluminium, magnesium, beryllium and helium. For four it is one unit below: lead, gold, platinum and rhodium. Tellurium, for one, is printed 2743.3629718, and its share rounds to 2743.3629717. The lists in these three theorems are places in `elems`; each line of the tables in `PeriodicTable.lean` names its element.

Two more theorems in that file follow from `periodic_table`. `commonest_rarest`: from day 278 on, in such a cutting, none of the 92 has more atoms than hydrogen and none has fewer than arsenic. `hydrogen_and_arsenic`: Conway's page 7 says that of every million atoms about 91790 are hydrogen and about 27 are arsenic; on those days hydrogen is at least 91790 and at most 91791 in a million of the cutting's atoms, taken all together, and arsenic at least 27 and at most 28. These are rates for the whole cutting, and say nothing of any one stretch of a million atoms.

The root file states all of these again. Its guards hold `periodic_table`, `rounded_table`, `commonest_rarest`, `hydrogen_and_arsenic` and `shares_of_table` to the three standard axioms.

So the table as printed is right to within one unit of its last place, and fifteen of its entries are not the nearest: each is one unit of its last place off. (For xenon that changes two digits: 4661.8342720 is printed, and 4661.8342719 is the share rounded.) For each of the fifteen, and each day from 304 on, `rounded_table` with `printed_high` or `printed_low` puts the share at least half a unit away from the printed number, on the side of the rounded one. By themselves these theorems stop a little short of "not the nearest": their bounds include both ends, so a share exactly in the middle between two neighbours would satisfy them with either neighbour. Both reviewers of 18 December pointed at that, and one of them, ChatGPT, closed it in Lean: `rounded_every` has "less than" at both ends, in every cutting, from day 285 on, and `fifteen_every` says that in every such cutting the printed numbers that are more than half a unit from the share are exactly these fifteen (see "The first days", below).

`tools/eureka.py` finds that 480 days on from one atom of uranium no share is nearer to such a middle than 0.011 of a unit (tellurium's), and no printed number further from its share than 0.82 of a unit (rhodium's). Those are figures for one string on one day, and they bound nothing else: the same reviewer proved that on day 304 the tellurium that yttrium has become is nearer to the middle than 0.011 of a unit (`near_midpoint_304`). It also proved bounds that do hold for every string: from day 333 on every share is within 0.48899 of a unit of its last printed place from the rounded number, and within 0.81990 of a unit from the printed one (`LateMargins.both`, in [`../PeriodicTableChecks`](../PeriodicTableChecks)). Whether the fifteen have been remarked on in print is taken up at the end of this section.

What these do not say.

- That the numbers in `PeriodicTable.lean` are the numbers of the paper is not a theorem. They were read off a scan (see below).
- No limit is proved in this library. `periodic_table` and `rounded_table` put each share between two bounds on every late day, as `growth_20` does for the growth, and `shares_of_table`, in `Shares.lean`, gives bounds of this kind for any table of bounds for which one day's check of the decay table succeeds. That each share tends to a limit, the same for every string, is a reviewer's theorem, `share_limit_every`, which is to the shares what `growth_limit` is to the growth (see "A limit for each share", below).
- "Has a cutting." The library's theorems say that the day's string has a cutting with these shares. A string has at most one cutting, by the reviewer's `unique_cutting` (see "Which elements a string holds"), and from day 24 on it has one (`every_string`). `review/TableEvery.lean` joins the two: `periodic_table_every` and `rounded_table_every` say the same of every cutting of the day's string. That file is this repository's own, and it is not part of the library because the reviewer's file is not.
- The two days are not the least. 278 is 24 + 254: the 24 days of `every_string`, and day 254 of the decay table, the first day on which the check that this proof needs succeeds (`tools/eureka.py`, check 5). 304 is 24 + 280 in the same way. When these files were written, all that was known of earlier days was that day 253 is too early for the printed table: on day 253 the string 1112133, which is yttrium, has too little palladium (`yttrium_253` and `not_on_253` in `review/TableEvery.lean`, by the kernel and `unique_cutting`). A reviewer has since proved the first days exactly: 259 and 285 (see "The first days", below).
- Of the transuranic atoms the tables say this much and no more: the 92 lower bounds of `periodic_table` add up to all but 32,572 in 10¹⁵, so from day 278 on at most that share of a cutting's atoms is transuranic. A reviewer proved it, with the like for the rounded table: `other_printed` and `other_rounded`, in [`../PeriodicTableChecks`](../PeriodicTableChecks). That their share tends to nothing is not proved.
- A reviewer (Gemini) remarked that `printed j - ulp j` is a subtraction of natural numbers, which would stop at 0 if a unit were larger than its number. It never is: every number in the two tables is at least ten thousand million times its unit, as the lines of `PeriodicTable.lean` show, and the other reviewer's `grid_info` has the kernel check that each unit is positive and no larger than its rounded number.

```lean
-- review/TableEvery.lean (this repository's own; it imports the reviewer's ChemicalSharp.lean)
theorem periodic_table_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
    10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length

def yttrium : List Nat := [1,1,1,2,1,3,3]
theorem yttrium_253 (es : List (List Nat)) (h : Cut (day 253 yttrium) es) :
    10 ^ 15 * occ (species 68) es < (printed 68 - ulp 68) * es.length
theorem not_on_253 : ¬ ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es : List (List Nat), Cut (day 253 u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length
```

Species 68 is palladium. `rounded_table_every` is `periodic_table_every` with the bounds and the day of `rounded_table`.

**The first days: 259 and 285.** ChatGPT, one of the two reviewers of 18 December, sent back proofs of what this section had left open, in two archives. The first days are in the folder [`../EarliestDays`](../EarliestDays), as it came, with a README that says what has and has not been checked.

```lean
-- EarliestDays/Audit.lean (a reviewer's)
theorem exact_days (d : Nat) :
    ((∀ (u : List Nat), u ≠ [] → u ≠ [2,2] →
      ∃ es : List (List Nat), Cut (day d u) es ∧ ∀ j, j < 92 →
        (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
        10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length)
      ↔ 259 ≤ d) ∧
    ((∀ (u : List Nat), u ≠ [] → u ≠ [2,2] →
      ∃ es : List (List Nat), Cut (day d u) es ∧ ∀ j, j < 92 →
        (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
        2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length)
      ↔ 285 ≤ d)

-- EarliestDays/Strict.lean (the same reviewer's)
theorem rounded_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 285 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (2 * rounded j - ulp j) * es.length < 2 * 10 ^ 15 * occ (species j) es ∧
    2 * 10 ^ 15 * occ (species j) es < (2 * rounded j + ulp j) * es.length
```

In words: the sentence of `periodic_table`, said of one day d in place of every day from 278 on, is true exactly when d is 259 or later; and the sentence of `rounded_table`, said of one day, exactly when d is 285 or later. So 259 and 285 are the first days on which the two tables hold for every string but the empty one and 22, and they hold on every day after. `printed_every` and `rounded_every` say it of every cutting and with "less than" at both ends, from those two days on. `fifteen_every` says that from day 285 on, in every cutting, the printed numbers that are more than half a unit of their last place from the share are exactly the fifteen named above. The definitions are this library's own, unchanged: `Cut`, `occ`, `species`, `printed`, `rounded`, `ulp`.

What rules out the day before each: the string 2212212212233312 has too much rhodium on day 258, by 1.003 units of the last place, and the string 11211322112 has too much rubidium for the rounded table on day 284, by 0.5008 of a unit (`rhodium_258` and `rubidium_284` in the reviewer's `Boundary.lean`). `tools/eureka.py` finds the same, with whole numbers and none of the reviewer's code (check 7). And a table that holds for every string on one day holds on the next, since a day-old string is a string too (`shift`, which the other reviewer had also remarked): so no day before 259, and none before 285, serves every string.

What makes 259 and 285 enough is a search over the library's machine of seven levels once more, this time with three numbers of credit kept at each of 3,722 states, such that along any path the credits cancel and the bounds add up. The reviewer's `Proof.md` tells it. `periodic_table` and `rounded_table` stay as they are, with their days 278 and 304. They need one check of the decay table and no search, and the reviewer's proof uses their tables and their counting (`cnt_species`).

**A limit for each share.** The same reviewer's first archive is in the folder [`../PeriodicTableChecks`](../PeriodicTableChecks), as it came, with its report. It has the theorem that this section did not have:

```lean
-- PeriodicTableChecks/Consequences.lean (a reviewer's), from share_limit in ShareLimit.lean
theorem share_limit_every (j : Nat) (hj : j < 92) (k : Nat) :
    ∃ N Q P : Nat, 0 < Q ∧ 24 ≤ N ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
    ∀ es, Cut (day n u) es →
      P * es.length ≤ Q * occ (species j) es ∧
      k * (Q * occ (species j) es) ≤ (k * P + Q) * es.length
```

In words: for each of the 92 and every k there are a day N and a fraction P/Q such that, for every string but the empty one and 22, on every day from N on and in every cutting of that day's string, the element's share of the atoms is at least P/Q and at most P/Q + 1/k. One day and one interval serve all strings. That is the form of `growth_limit`, and it is what "every share tends to a limit, the same for every string" means when there are no real numbers to say it with. For k = 0 the second inequality says nothing. No abundance, printed or rounded, enters the proof: it carries the holmium argument of `Limit.lean` over to the counts of `Shares.lean`. With `periodic_table` beside it, the limit of each share can be no further than one unit of the last place from the printed number; that last step is not written in Lean, where there is no real number to be the limit. What the limits are beyond the bounds of the tables, for one that they are the entries of an eigenvector of the decay matrix, is not proved.

Two more things are in that folder and nowhere else. `other_printed`: from day 278 on, in every cutting, at most 32,572 atoms in 10¹⁵ are not common elements; `other_rounded` has at most 36,509 in 2 × 10¹⁵ from day 304 on. `LateMargins.both`: from day 333 on, every share is within 0.48899 of a unit of its last printed place from the rounded number and within 0.81990 of a unit from the printed one.

**The paper, read at the source.** The session that wrote these files read Conway's paper itself on 18 December 2026. Until then this README had what it says of the paper from reviewers and from later authors. It is J. H. Conway, "The Weird and Wonderful Chemistry of Audioactive Decay", Eureka 46 (January 1986), pages 5 to 16, with a prelude by others on page 4. The whole issue is a scan in the Archimedeans' Eureka Digital Archive, which archim.org.uk/publications links to, under a cover sheet that gives its licence as CC BY 4.0. What was read there and held against these files:

- The table of pages 8 and 9 is the `printed` of this section.
- The polynomial on page 16 is `conway`, coefficient for coefficient (`tools/eureka.py`, check 1).
- The root printed on the same page, to 34 decimals, has the first 31 decimals of the polynomial's largest root and no more: its decimals 32 to 34 are 498, where the root has 518 (check 2).
- Page 16 says that Richard Parker and Conway proved the polynomial irreducible by reading it modulo 5, with repeated fifth powers of the decay matrix. The proof of irreducibility in [`../ConwayGrowth`](../ConwayGrowth) works modulo the same prime.
- The slow string of "Which elements a string holds" is there by name. Page 14 calls the isotopes of Methuselum, 2233322211n, the longest-lived of the exotic elements, and Figure 2 on page 15 follows it down 25 lines.
- The Chemical Theorem, on page 12, is stated of all sufficiently late descendants, with no day. Its proof, on page 13, gives all 92 at once from 400 days after a common element other than hydrogen is first there. `chemical` has day 51, for every string.
- The Cosmological Theorem, on page 14, is stated with a bound that is not named, and no proof is printed: the paper tells how two proofs were lost. We did not find the number 24 in its text.
- The prelude gives the puzzle's earliest known appearance as the International Mathematical Olympiad of 1977, in Belgrade.

How the numbers were read. A session of Claude read the scan page by page in a browser on Anthropic's servers, took the table, the polynomial and the root from the scan's text layer, and held each by eye against a close-up of the page. Afterwards it held the table against the one on Wikipedia's page for the sequence, in a copy stored on 4 September 2026 and fetched through a tool that reads a page and answers questions about it. 90 of the 92 rows are the same digit for digit, all fifteen of the rows named above among them. The two that differ are neon and nickel: the paper has 11109.006821 and 13871.124200, which are the shares rounded, and that copy has 11109.006696 and 13871.123200. Not held against the scan: the strings in the table's third column. The atomic numbers in `tools/eureka.py` are those of Wikipedia's table. A printed number attached to the wrong string would fail check 3, with one exception: uranium and strontium have the same share exactly, since yttrium falls into one atom of each and nothing else makes either, and the paper prints one number for both. Those two are told apart by the chain that heads the table's third column, which check 3 also tests: element 92 is the string 3, and each element below it stands in what the next one falls into a day on. No one but that session has held these numbers against the scan.

Other printings. ChatGPT, which could not open the scan either, reports that it held all 92 abundances of the script's table, with their symbols and atomic numbers, against two other printings of the paper: the reprint of 1987 (in Cover and Gopinath's Open Problems in Communication and Computation, pages 177 and 178) and the one in Eureka 65 (page 18). It found them the same to the last zero, the fifteen among them. That is its report, in [`../PeriodicTableChecks/Review.md`](../PeriodicTableChecks/Review.md); the session that received it could not fetch the copy of Eureka 65 that it names, and has not seen the reprint. It also reports that MathWorld's table has the same two slips as the copy of Wikipedia's, for neon and nickel, and that the reprint in Eureka 65 has four misprints in its column of strings (the rows of hafnium, gadolinium, selenium and gallium). That last says nothing of the printing of 1986, whose strings were read here and not typed.

How it goes.

- Counting. From day 24 a string is elements, each on its own (`every_string`), and what an element falls into a day on is a row of the decay table of `Lengths.lean`. `scnt j n i` is the number of atoms of species j among what species i has become n days on, and `stot n i` the number of all its atoms, both worked out from the table alone. `cnt_species` proves that they are the numbers of atoms in a cutting of the real string, and `element_cnt` carries that to every element, the transuranic ones too.
- One day's check holds for ever, as for the lengths. `InvS j lo up S D n` says that on day n, among the descendants of every species but hydrogen, species j has at least `lo` in every `S` of the atoms, counting two atoms more than there are, and at most `up`, with `D` to spare on the scale where one atom is `S`. If it holds on one day it holds on the next (`invS_step`), because the next day's numbers are this day's added up along a row of the table. An atom of hydrogen stays one atom of hydrogen, so among its own descendants no share ever moves, and it brings no room to spare. Two different facts pay for the hydrogens, one in each step; a reviewer (Gemini) found that the telling it was given ran the two together, and the sentences here are mended to keep them apart. In the step from a day to the next, the room that the other atoms of a row bring must cover the row's hydrogens and leave one whole allowance over: a row with h hydrogens and m other atoms needs h + 2 ≤ 2m, and every row of the table but hydrogen's own has that (`row_ok`). In the last step, from elements to a whole string, the allowance is given up, and h ≤ 2m is enough: a string a day old or more has at most one more hydrogen than it has atoms of all other kinds (`cnt_bound`), and one that is not empty and not 22 has an atom that is not hydrogen (`all_hydrogen`). `growth_bracket` uses the same facts.
- Every string. On day 24 the string is elements. `shares_of_inv` follows each of them for the days that remain and adds up, and `shares_of_table` does it for a whole table of bounds.
- The checks. For each of the 92 the kernel evaluates `InvS` on day 254 with the printed number and one unit, and on day 280 with the rounded number and half a unit, up to eight elements to a theorem (`chunk_0` to `chunk_88`, `half_0` to `half_88`; the last of each twelve has four). The numbers of atoms on those days have about thirty digits.

The three files are 980 lines, of which the 471 of `PeriodicTable.lean` are written by the script. A clean build of the whole library with them took 6 minutes 55 seconds here on two cores (75 jobs). `PeriodicTable.lean` alone takes about two minutes and at most 1.5 GB. leanchecker replayed the whole library, these files among it, in 7 minutes 39 seconds, with no output. nanoda, the second checker (see "How to check it"), read an export of `periodic_table`, `rounded_table`, `commonest_rarest`, `hydrogen_and_arsenic`, `printed_high`, `printed_low`, `printed_right` and `shares_of_table` with all that they rest on: 4,317 declarations, no errors, in eleven minutes. It printed the statements of the first two back, in its own spelled-out notation.

`tools/eureka.py` checks all of this from outside, with Python 3 and nothing else, in half a minute. It holds the paper's polynomial, root and table, and reads the elements, the decay table and `conway` out of the Lean files. It follows the decay table for 480 days from one atom of uranium, with whole numbers, and takes the shares of that day. It checks: the polynomial (check 1); the root (check 2); that each printed abundance is within one unit of that share, with the fifteen named, and that the numbering of the elements is the chain of the table (check 3); that `PeriodicTable.lean` is what it writes, byte for byte (check 4); that days 254 and 280 are the first on which the two checks succeed, and that with half a unit the printed table does not pass on any of 600 days (check 5); and that on day 253 yttrium alone is outside the printed table, by its palladium and its rhodium, while from day 254 to day 600 each species but hydrogen, alone, is inside it (check 6); and that the two seeds of the reviewer's proof fail on days 258 and 284 as it says, and are inside every bound a day later (check 7).

Two more checks were made in the session and are not kept as files. The kernel was asked for the check of day 253: it fails for palladium and for rhodium, and holds for a neighbour of theirs. And it was asked for neon with the number that the copy of Wikipedia's page has: on day 254 it refuses 11109.006696 and accepts 11109.006821.

Is any of this in print, or in a proof assistant elsewhere? One search of the web on 18 December 2026, for a formalization of the abundances, found none. Gemini, asked without access to the web, knew of none, and of no note of the fifteen entries. ChatGPT reports that its searches for the corrected values, for errata, and for look-and-say work in Lean, Coq and Isabelle found no earlier notice of the fifteen and no proof of the abundances in a proof assistant. The nearest thing it names is R. A. Litherland's Audioactive Package, sections 5 and 6: a notebook that computes the abundances to high precision and shows eleven figures, in which it found no comparison with the printed column. That is all the looking that was done. No priority is claimed.

## How to check it

Lean 4.37.0 (`lean-toolchain` names it) and nothing else: no Mathlib, no other package.

```
lake build
```

It takes about seven minutes on two cores and should end with "Build completed successfully". No single Lean process needed more than 2.5 GB of memory.

The root file `LookAndSay.lean` restates the six theorems and, under each, has a `#guard_msgs` that fails the build unless the theorem rests on these axioms and no others: `propext`, `Classical.choice` and `Quot.sound`, the three that Lean's own library uses (`witness_23` needs only `propext`). There is no `sorry`, and no `native_decide`: no compiled code is trusted, and `Lean.ofReduceBool` and `Lean.trustCompiler` do not appear.

Two more checks, run once here on the compiled files, with programs that come with the Lean release:

```
lake env leanchecker LookAndSay
```

replays every declaration through the kernel again (five minutes then; seven minutes 39 seconds on 18 December 2026, with the three files about how much of each element; no output when all is well).

And nanoda 0.4.31, a checker written in Rust that shares no code with Lean's kernel, read an export of the six theorems and of everything they rest on:

```
lake env leanexport LookAndSay -- LookAndSay.every_string LookAndSay.witness_23_every \
  LookAndSay.element_atom LookAndSay.cosmological LookAndSay.exactly LookAndSay.witness_23 > export.ndjson
nanoda_bin tools/nanoda.json
```

It answered "Checked 2869 declarations with no errors", in six and a half minutes, with the three axioms permitted and no others, and printed the statement of `every_string` back as it stands above.

The folder `review` holds eight files that are not part of the library (see "Who has read it"). After the build:

```
lake env lean review/ReviewChecks.lean     # a reviewer's further theorems, and the axioms of each
lake env lean review/Bridge.lean           # the rule of the earlier Lean proof is this rule
python3 review/check_witness.py ..         # the reviewer's counts; Python 3.10 or later
lake env lean review/ReaderChecks.lean     # the second review's further checks, on the files about lengths
python3 review/check_review.py .           # that review's arithmetic: the polynomial, its root, the brackets
lake env lean review/ChemicalSharp.lean    # the third review's theorems: one cutting only, and 51 is the least day
python3 review/check51.py --lean . --through 11   # that review's own program; Python 3.10 or later, two minutes
python3 tools/lengths.py                   # checks from outside on the files about lengths
python3 tools/chemical.py                  # checks from outside on the files about which elements a string holds
python3 tools/eureka.py                    # the numbers printed in Conway's paper; the Lean file of the two tables
mkdir -p /tmp/rev && lake env lean --root=review -o /tmp/rev/ChemicalSharp.olean review/ChemicalSharp.lean
LEAN_PATH="$(lake env printenv LEAN_PATH):/tmp/rev" lean review/TableEvery.lean   # the two tables in every cutting; day 253
```

The workflow `.github/workflows/lean.yml` runs the build, the search for `sorry`, the table script, those nine, the two for the tables and leanchecker on GitHub's machines whenever the files change. `review/TableEvery.lean` imports the reviewer's `ChemicalSharp.lean`, which is not part of the library, so that file is first compiled, as it came, to a place of its own. The folder [`../EarliestDays`](../EarliestDays) is a Lake project of its own that uses this one: after the build here, `lake build` there takes about five minutes more, and the workflow `earliest.yml` runs it, the reviewer's record of its statements and a replay through the kernel. The folder [`../PeriodicTableChecks`](../PeriodicTableChecks) is the same reviewer's first archive: `bash ../PeriodicTableChecks/check-lean.sh "$PWD"`, run here after the build, checks its six Lean files and replays them in about four minutes, and the workflow `tablechecks.yml` runs that and the reviewer's Python program.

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
| `Abundance.lean` | cuttings; the numbers of atoms of each kind, from the decay table; `cnt_species` |
| `Shares.lean` | one day's check bounds a share for ever; `shares_of_inv`, `shares_of_table` |
| `PeriodicTable.lean` | Conway's 92 abundances as printed, and rounded afresh; `periodic_table`, `rounded_table` (written by a program) |

## The kernel does the search

The table of states has 1,442 states and the table of good strings 666 strings. Nothing is proved about how they were found. `tools/tables.py` finds them, with Python 3 and nothing else, and writes them into `Tables.lean` as numbers; run again, it writes the same files byte for byte. Lean then decodes each number and checks what it stands for, and only the check is proved to mean anything. A wrong or missing entry can only make the check fail. A table stores each state and string whole and compares it on the way out, so nothing is assumed of the numbers either.

The checks are done by Lean's kernel, by evaluation (`by decide +kernel`). The kernel evaluates a function written with a recursor several times faster, and in far less memory, than the same function written by pattern matching. So each function that the kernel must run many thousands of times is written a second time in `Fast.lean`, with `List.rec` or `casesOn`, and proved equal to the plain one. The tables are cut into parts, 102 for the states and 12 for the strings, and each part is a theorem of its own, so that the kernel's memory is given back between them. The search from the two empty machines is far longer than from any other state and is checked one first step at a time (`CheckS.lean`).

## How it differs from the Coq proof

The definitions and the statements are the same, written in Lean: `concat` is `List.flatten`, and `Forall P es` is `∀ e ∈ es, P e`. The proof is the same argument, with these differences.

- There is one search, not two. `Cosmo.v` proves the common-element case by a search of its own over nine levels, with 4,287 states. Here that case (`cosmological`) follows from the theorem for every string: such a string never holds a number other than 1, 2 and 3, so no transuranic element can stand in its compound.
- A good string is not evolved whole for fifteen days and then cut. It is cut every day, and a piece that is an element is left alone (`settle`).
- Coq builds the two tables itself, inside the proof, with a search about which nothing is proved. Here a Python script builds them and Lean only checks them.

## What is not proved

That the share of each element has a limit, which is the other half of Conway's theorem about growth: since 18 December 2026 "How much of each element" has every share between bounds eleven figures long on every late day, and no theorem about a limit in this library. A reviewer has proved, the same day, that each share has a limit, the same for every string (`share_limit_every`), and the first days on which the two tables hold for every string (259 and 285). What the limits are, beyond the bounds of the two tables, is not proved: for one, that they are the entries of an eigenvector of the decay matrix. Nor is it proved that the share of the transuranic atoms tends to nothing. Which strings need all 51 days of `chemical`: a reviewer's report describes them, and its Lean file proves it of one family (see "Which elements a string holds"). How fast strings grow is here since 17 December 2026, as far as "How long the strings are" says, without real numbers. The two steps that need them, that the limit is Conway's constant and that its degree is 71, are in [`../ConwayGrowth`](../ConwayGrowth), by a reviewer. None of this is in the Coq files. That 51 is the least day in `chemical`, and that a compound can be cut into elements in only one way, are not proved in the library itself: a reviewer's file, `review/ChemicalSharp.lean`, proves both.

## What came before

The theorem is Conway's (1986). His proof with Richard Parker, and Mike Guy's proof that 24 days are enough and that 24 is the least, were lost. Ekhad and Zeilberger gave a computer proof in 1997, with 29 days. Litherland (2003) gave one with 24, for every string of positive integers. Watkins (2006) gave one by Haskell programs. Lairez and Storozhenko (arXiv 2024; American Mathematical Monthly, 2025) gave one by automata. Litherland's article and theirs say that a string splits into atoms in only one way; in Lean, that two such splittings of one string are the same is `unique_atoms` in `review/ChemicalSharp.lean`, a reviewer's.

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

The four files about which elements a string holds went to the same two reviewers on 17 December 2026, each alone, with eight questions and this repository at revision `afc046a`. Both found that the definitions and the type of `chemical` say the sentence over them, that no day is out by one, and that the hand-over from the second search to the first is sound. Each without the other pointed to the same next step: prove that the cutting is unique, and then prove that 51 is the least without building the long string, by cutting day 24 into elements and following each through the decay table for 26 days. Gemini, which could run nothing, set this out as a plan, with a sketch of the proof of uniqueness. ChatGPT did it.

ChatGPT's two files are in `review/` as they came. `ChemicalSharp.lean` (SHA-256 begins `044189b5`) imports the library and proves the theorems shown under "Which elements a string holds", and with them `rmask_exact`, that a bit of `rmask` is set exactly when the species is in the cutting, and `direct_handover`, a shorter way from the second search to `Full`, which the library does not use. Ten guards in it hold its theorems to the three standard axioms. `check51.py` (begins `3b978e00`) shares nothing with `tools/chemical.py`. It finds the 92 elements by starting from the string 3 alone, follows 22333222112 to day 51 and prints where arsenic stands on days 49 and 51, finds the first day with all 92 for each of the 5,592,404 seeds, and builds the second search again from the open ends of the strings, looking up each hand-over in the table. Where the two programs count the same thing they agree to the digit. It also reads `elems` and the decay table out of the Lean files and finds them to be the 92 strings and the rows that it built for itself; and by the reviewer's own run, which was not repeated here, they are the 92 of the OEIS list A119566 and of the table that Litherland's program prints. Both files were run again in the session that received them, against a build of these sources: the Lean file compiles with no output, leanchecker replays it, nanoda read an export of eight of its theorems, `sharp` among them, with all that they rest on (3,515 declarations, no errors), and the program prints line for line what the reviewer's own log has. The reviewer also built the library, replayed it with leanchecker, wrote the tables again, and had nanoda read an export of `chemical` alone (3,340 declarations, no errors).

What the two found wrong was in the words and in a script, again not in the Lean. This README counted 22 among the short seeds of which "none needs more", though 22 never holds the 92, and it said "29 of the 665" without saying that the 665 are the 666 good strings without 22. `tools/chemical.py` ended a branch of the second search when all 92 were covered without looking the state up in the first search's table, as the Lean does; it did not check the length on day 49, nor the names of the five seeds that need 50 days; and it stopped with an error when asked for seeds of one or two digits. All of that is mended in this revision, and no Lean file of the library changed for it. A count of declarations that went to the reviewers in a note came without the list of theorems exported; it stands above with its list. ChatGPT also found the slow string's name in Conway's paper and the calculation in Litherland's package (see "Which elements a string holds").

This repository has an automatic review on its pull requests (Codex, a program). It read the pull request that brought the four files, before the two reviewers did, and found one sentence of this README wrong: it gave hydrogen, too, 35 to 44 days to hold all 92, and hydrogen never does. It read the pull request again when the reviewers' files had been added, and found a second: a sentence named three strings as the slowest for `every_string`, and that is so only among strings of up to nine digits. Both are mended.

The three files about how much of each element, `tools/eureka.py` and `review/TableEvery.lean` were written on 18 December 2026. The automatic review (Codex) read the pull request that brought them and found one sentence wrong, in the script and in this README: that a printed number attached to the wrong string would always fail check 3. Uranium and strontium have the same share exactly. That is mended, and the script now tests the numbering by the table's chain as well.

The same day two AI reviewers read the definitions (`Cut`, `occ`, `printed`, `ulp`, `rounded`) and the statements against the words, each alone, from a reader file that V carried to them. Neither report has anything to change in a definition or a statement.

- Gemini found three things in the words. The telling it was given of why one day's check holds for ever ran two facts about hydrogen together; the proof uses `row_ok` in the step from a day to the next and `cnt_bound` in the last step, and "How it goes" now says so. `rounded_table` has "at most" at both ends, so by itself it does not make the fifteen printed numbers "not the nearest". And "fifteen last digits" was loose, since for xenon the unit changes two digits. It checked the days and the scale and found them right; it remarked that a table that holds for every string on one day holds on the next; and it judged that a share of all the atoms, transuranic ones among them, is Conway's abundance in the long run, because a transuranic atom leaves one transuranic atom a day on, so that their number stays while the rest grows. That last is its reasoning and is not proved here. It could open neither the scan nor the repository.
- ChatGPT built the project, ran the script, and wrote a report of six pages, which is in [`../PeriodicTableChecks`](../PeriodicTableChecks) as `Review.md`, with a first archive of Lean files. A second archive came the same evening and is [`../EarliestDays`](../EarliestDays). It found the definitions, the scale and the days right, and the same gap as Gemini: the bounds of `rounded_table` allow a tie. Its other findings were in the words, and they are mended. The Arithmetical Theorem is about strings of common elements other than the empty one and 22, and its positive limits are those of the common elements. "Of every million atoms" read as if each million had its share, where the theorem has a rate for the whole cutting. "A string has only one cutting" should be "at most one" until one is known to be there. "Nothing" was too much to say of the transuranic atoms, since the lower bounds add up. The script's figures 0.011 and 0.82 are of one string on day 480 and bound nothing else. And the last of each twelve checks has four elements, not eight. It reports that it held the 92 abundances against two other printings of the paper and found them the same (see "The paper, read at the source"). And it proved what was open: the first days, 259 and 285; the strict bounds; a limit for each share; a bound on the transuranic atoms; and bounds for every string from day 333 on.

All the reviewers are programs. No person has read the definitions against the words, or the proofs.

## Who wrote it

A run of Claude, Anthropic's model (Claude Fable 5.2), wrote these Lean files in one session on 15 and 16 December 2026, from the Coq files in this repository, which earlier runs of the same model had written. A later run wrote the five files about lengths, `tools/lengths.py` and `review/Bridge.lean` on 17 December 2026; two reviewers have since read the definitions and statements of those five files (see above). The two Lean files in `../ConwayGrowth` are not Claude's: ChatGPT wrote them. A third run, later on 17 December 2026, wrote the four files about which elements a string holds and `tools/chemical.py`; two reviewers have since read their definitions and the statement of `chemical` (see above). `review/ChemicalSharp.lean` and `review/check51.py` are not Claude's: ChatGPT wrote them. A fourth run, on 18 December 2026, read Conway's paper at the source and wrote the three files about how much of each element, `tools/eureka.py` and `review/TableEvery.lean`. The folders `../EarliestDays` and `../PeriodicTableChecks` are not Claude's: ChatGPT wrote them, as a reviewer of those files. No person has read the proofs. Lean's kernel has, and the programs named above. If you read the definitions in `Defs.lean` and find that one of them does not say what the words say, that is the report that would matter most.
