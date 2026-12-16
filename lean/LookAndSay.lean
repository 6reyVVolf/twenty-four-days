/-
# Conway's Cosmological Theorem for the look-and-say rule

The statements, gathered in one place. `LookAndSay/Defs.lean` has every definition
that they use.

Each `#guard_msgs` below makes the build fail unless the theorem under it rests on
Lean's three standard axioms and nothing else. In particular no compiled code is
trusted (`Lean.ofReduceBool` does not appear): the tables of the search were checked
by Lean's kernel.
-/
import LookAndSay.Atoms
import LookAndSay.Examples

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
