/-
# Conway's Cosmological Theorem for the look-and-say rule

The statements, gathered in one place. `LookAndSay/Defs.lean` has every definition
that the first six use; the three later sections say where theirs are.

Each `#guard_msgs` below makes the build fail unless the theorem under it rests on
the axioms named there and no others: Lean's three standard axioms, or fewer. In particular no compiled code is
trusted (`Lean.ofReduceBool` does not appear): the tables of the search were checked
by Lean's kernel.
-/
import LookAndSay.Atoms
import LookAndSay.Examples
import LookAndSay.Constant
import LookAndSay.Limit
import LookAndSay.Chemical
import LookAndSay.PeriodicTable

open LookAndSay

/-- From day 24 on, every finite string of natural numbers is a compound of Conway's
92 common elements and his transuranic elements. -/
example (u : List Nat) (n : Nat) (hn : 24 ≤ n) : CompoundE (day n u) := every_string u n hn

/-- On day 23 the string 333222112 is no such compound: 24 is the least. -/
example : ¬ CompoundE (day 23 [3,3,3,2,2,2,1,1,2]) := witness_23_every

/-- Each element is an atom. -/
example (e : List Nat) (h : Element e) : Atom e := element_atom h

/-- The common-element case: for strings of 1s, 2s and 3s in which no digit comes
four times running, the 92 are enough. -/
example (u : List Nat) (h : C3 u) (n : Nat) (hn : 24 ≤ n) : Compound (day n u) :=
  cosmological u h n hn

/-- And those are exactly the strings that become compounds of the 92. -/
example (u : List Nat) : C3 u ↔ Compound (day 24 u) := exactly u

/-- On day 23 the string 333222112 cannot even be written as elements laid end to end. -/
example : ¬ ∃ es : List (List Nat),
    day 23 [3,3,3,2,2,2,1,1,2] = es.flatten ∧ ∀ e ∈ es, e ∈ elems := witness_23

/-- info: 'LookAndSay.every_string' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms every_string

/-- info: 'LookAndSay.witness_23_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_23_every

/-- info: 'LookAndSay.element_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms element_atom

/-- info: 'LookAndSay.cosmological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cosmological

/-- info: 'LookAndSay.exactly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exactly

/-- info: 'LookAndSay.witness_23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms witness_23

/-!
# How long the strings are

`len n u` is the length of `u` on day `n`, and `gain m u` is how much longer it is on
day `m + 1` than on day `m`. `conway` is Conway's polynomial of degree 71, lowest
coefficient first, and `comb c f n` is `c₀ · f n + c₁ · f (n + 1) + ⋯`. They are
defined in `LookAndSay/Lengths.lean` and `LookAndSay/Polynomial.lean`.
-/

/-- From day 24 on, the amount by which any string grows each day obeys the linear
recurrence that Conway's polynomial writes down. -/
example (u : List Nat) (n : Nat) (hn : 24 ≤ n) : comb conway (fun m => gain m u) n = 0 :=
  gain_recurrence u n hn

/-- Conway's constant to twenty places: for every string but the empty one and 22, and
for every `n` from 412 on, the string on day `n + 1` is between 1.30357726903429639125
and 1.30357726903429639126 times as long as the string on day `n`, both ends included. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 412 ≤ n) :
    130357726903429639125 * len n u ≤ 100000000000000000000 * len (n + 1) u ∧
    100000000000000000000 * len (n + 1) u ≤ 130357726903429639126 * len n u :=
  growth_20 u hu h22 n hn

/-- The growth has a limit: to within `1/k`, for any positive `k`, one fraction serves for every string
but the empty one and 22, from some day on. -/
example (k : Nat) : ∃ N Q P : Nat, 0 < Q ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
      P * len n u ≤ Q * len (n + 1) u ∧ k * (Q * len (n + 1) u) ≤ (k * P + Q) * len n u :=
  growth_limit k

/-- info: 'LookAndSay.gain_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gain_recurrence

/-- info: 'LookAndSay.growth_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth_bracket

/-- info: 'LookAndSay.growth_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth_20

/-- info: 'LookAndSay.growth_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth_100

/-- info: 'LookAndSay.growth_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms growth_limit

/-- info: 'LookAndSay.conway_root_100' does not depend on any axioms -/
#guard_msgs in
#print axioms conway_root_100

/-!
# Which elements a string holds

`Full s` says that `s` is a compound of elements in which every one of the 92 common
elements occurs. It is defined in `LookAndSay/Species.lean`, and it is `CompoundE s`
with one clause more.
-/

/-- What `Full` says, word for word. -/
example (s : List Nat) : Full s ↔
    ∃ es : List (List Nat), s = es.flatten ∧ (∀ e ∈ es, Element e) ∧
      (∀ n, day n s = (es.map (day n)).flatten) ∧ ∀ e ∈ elems, e ∈ es :=
  Iff.rfl

/-- Conway's Chemical Theorem, with a day. Every finite string of natural numbers but
the empty one and 22 is, on day 51 and on every later day, a compound of elements in
which every one of the 92 common elements occurs. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 51 ≤ n) :
    Full (day n u) :=
  chemical u hu h22 n hn

/-- info: 'LookAndSay.chemical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chemical

/-!
# How much of each element

`Cut s es` says that the list `es` is a cutting of the string `s` into elements, and
`occ a es` is how often the string `a` stands in the list `es`; both are defined in
`LookAndSay/Abundance.lean`. `species j`, for `j` below 92, is entry `j` of `elems`.
`printed j` is the abundance that Conway's paper of 1986 prints for that element, in
atoms per 10¹⁵ where the paper has atoms per million, and `ulp j` is one unit of its
last printed place on the same scale. `rounded j` is the share itself, rounded to that
place. The three lists are in `LookAndSay/PeriodicTable.lean`, which `tools/eureka.py`
writes.
-/

/-- What `Cut` says, word for word. -/
example (s : List Nat) (es : List (List Nat)) : Cut s es ↔
    (s = es.flatten ∧ (∀ e ∈ es, Element e) ∧ ∀ n, day n s = (es.map (day n)).flatten) :=
  Iff.rfl

/-- A string is a compound of elements exactly when it has a cutting. -/
example (s : List Nat) : CompoundE s ↔ ∃ es, Cut s es := Iff.rfl

/-- What `occ` counts: hydrogen stands twice in this list. -/
example : occ [2,2] [[2,2], [1,2], [2,2]] = 2 := by decide

/-- Three lines of the table. Entry 0 is uranium, printed 102.56285249; entry 3 is
hydrogen, printed 91790.383216; entry 80 is arsenic, printed 27.246216076. -/
example : species 0 = [3] ∧ printed 0 = 102562852490 ∧ ulp 0 = 10 ∧
    species 3 = [2,2] ∧ printed 3 = 91790383216000 ∧ ulp 3 = 1000 ∧
    species 80 = arsenic ∧ printed 80 = 27246216076 ∧ ulp 80 = 1 := by decide +kernel

/-- Conway's Periodic Table, as printed. Take any finite string of natural numbers but
the empty one and 22, and any day from 278 on. That day's string has a cutting into
elements in which each of the 92 common elements has the share of the atoms that the
paper prints for it, to within one unit of the last printed place. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length :=
  periodic_table u hu h22 n hn

/-- On those days, in that cutting, none of the 92 has more atoms than hydrogen and none
has fewer than arsenic. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      occ (species j) es ≤ occ [2,2] es ∧ occ arsenic es ≤ occ (species j) es :=
  commonest_rarest u hu h22 n hn

/-- And hydrogen is between 91790 and 91791 in a million of that cutting's atoms, taken
all together, and arsenic between 27 and 28. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 278 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧
      91790 * es.length ≤ 1000000 * occ [2,2] es ∧ 1000000 * occ [2,2] es ≤ 91791 * es.length ∧
      27 * es.length ≤ 1000000 * occ arsenic es ∧ 1000000 * occ arsenic es ≤ 28 * es.length :=
  hydrogen_and_arsenic u hu h22 n hn

/-- The table rounded afresh. From day 304 on, in a cutting of the same strings, each
of the 92 has a share of the atoms within half a unit of the last printed place of
`rounded j` atoms in 10¹⁵. -/
example (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 304 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length :=
  rounded_table u hu h22 n hn

/-- Where the two tables differ: for eleven species the printed number is one unit of
its last place above the rounded one, for four it is one unit below, and for the other
77 the two are the same. Species 56 is tellurium: printed 2743.3629718, rounded
2743.3629717. -/
example :
    (List.range 92).filter (fun j => Nat.beq (rounded j + ulp j) (printed j))
      = [2, 7, 17, 40, 45, 46, 56, 58, 68, 86, 90] ∧
    (List.range 92).filter (fun j => Nat.beq (rounded j) (printed j + ulp j))
      = [36, 70, 78, 79] ∧
    ((List.range 92).filter (fun j => Nat.beq (rounded j) (printed j))).length = 77 ∧
    printed 56 = 2743362971800 ∧ rounded 56 = 2743362971700 ∧ ulp 56 = 100 :=
  ⟨printed_high, printed_low, printed_right, by decide +kernel⟩

/-- info: 'LookAndSay.periodic_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms periodic_table

/-- info: 'LookAndSay.commonest_rarest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commonest_rarest

/-- info: 'LookAndSay.hydrogen_and_arsenic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hydrogen_and_arsenic

/-- info: 'LookAndSay.rounded_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rounded_table

/-- info: 'LookAndSay.shares_of_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shares_of_table
