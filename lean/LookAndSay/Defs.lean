/-
Defs.lean: the look-and-say rule, Conway's elements, and what it means to be a
compound. Everything a reader needs in order to read the statements of the
theorems, and nothing else. No proofs here.
-/

namespace LookAndSay

/-- `say c d s`: `c` copies of the digit `d` have just been read, and `s` is still to come. -/
def say (c d : Nat) : List Nat → List Nat
  | [] => [c, d]
  | x :: s => if x = d then say (c + 1) d s else c :: d :: say 1 x s

/-- One day: read the string out as runs. `1211` becomes `111221`. -/
def look : List Nat → List Nat
  | [] => []
  | x :: s => say 1 x s

/-- The rule applied `n` times. Day 0 is the string itself. -/
def day : Nat → List Nat → List Nat
  | 0, s => s
  | n + 1, s => look (day n s)

/-- Conway's 92 common elements, shortest first: uranium (3) to the two longest. -/
def elems : List (List Nat) := [
  [3],
  [1,2],
  [1,3],
  [2,2],
  [1,3,2],
  [3,1,2],
  [1,1,1,2],
  [1,1,1,3],
  [3,1,1,2],
  [3,1,1,3],
  [1,1,1,3,1],
  [1,1,1,3,2],
  [1,3,2,1,1],
  [3,1,1,3,2],
  [3,2,1,1,2],
  [1,1,1,3,1,2],
  [1,3,1,1,1,2],
  [1,3,2,1,1,2],
  [1,3,2,1,1,3],
  [3,1,1,3,1,1],
  [3,1,1,3,1,2],
  [3,1,1,3,3,2],
  [1,1,1,2,1,3,3],
  [1,1,1,3,2,2,2],
  [1,3,2,1,1,3,2],
  [1,3,2,2,1,1,2],
  [1,3,2,2,1,1,3],
  [3,1,1,2,1,1,2],
  [3,1,1,2,2,2,1],
  [1,1,1,3,1,2,2,1],
  [1,1,1,3,3,1,1,2],
  [1,3,1,2,2,1,1,2],
  [1,3,2,1,1,3,1,2],
  [1,3,2,1,1,3,2,1],
  [3,1,1,3,1,1,1,2],
  [1,2,3,2,2,2,1,1,2],
  [1,2,3,2,2,2,1,1,3],
  [3,1,1,3,1,1,2,2,2],
  [1,1,1,3,1,2,2,1,1,2],
  [1,1,1,3,1,2,2,1,1,3],
  [1,1,1,3,2,2,2,1,1,2],
  [1,1,1,3,2,2,2,1,1,3],
  [1,3,2,1,1,2,2,1,1,2],
  [1,3,2,1,1,3,1,1,1,2],
  [1,3,2,1,1,3,3,1,1,2],
  [3,1,1,3,1,1,2,2,1,1],
  [3,1,1,3,3,2,2,1,1,2],
  [3,1,1,3,3,2,2,1,1,3],
  [1,3,2,2,1,1,3,3,1,1,2],
  [1,1,1,2,1,3,3,2,2,1,1,2],
  [1,1,1,2,1,3,3,2,2,1,1,3],
  [1,1,1,3,1,1,2,2,2,1,1,2],
  [1,1,1,3,1,2,2,1,1,3,1,2],
  [1,3,2,1,1,3,2,1,2,2,2,1],
  [3,1,1,3,1,1,2,2,2,1,1,2],
  [3,1,1,3,1,1,2,2,2,1,1,3],
  [1,3,2,2,1,1,3,3,1,2,2,1,1],
  [1,1,1,3,1,2,2,1,1,3,1,1,1,2],
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1],
  [1,1,1,3,1,2,2,1,1,3,3,1,1,2],
  [1,1,1,3,1,2,2,1,2,2,2,1,1,2],
  [3,1,1,2,1,1,2,3,2,2,2,1,1,2],
  [3,1,1,2,1,1,2,3,2,2,2,1,1,3],
  [3,1,1,3,2,2,1,1,3,2,1,2,2,2,1],
  [3,1,1,3,1,1,2,2,1,1,3,2,2,1,1,2],
  [3,1,1,3,1,1,2,2,2,1,1,3,1,1,1,2],
  [3,1,1,3,1,1,2,2,2,1,1,3,3,1,1,2],
  [1,3,2,2,1,1,3,3,1,2,2,2,1,1,3,3,2],
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,1,1],
  [1,3,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,2],
  [1,3,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,3],
  [3,1,1,3,1,1,2,2,2,1,1,3,1,1,1,2,2,1],
  [1,3,2,1,1,3,2,1,2,2,2,1,1,3,2,2,2,1,1,2],
  [1,3,2,1,1,3,2,2,2,1,1,3,1,2,1,1,3,2,1,1],
  [1,3,2,2,1,1,3,3,1,2,2,2,1,1,3,1,1,2,2,1,1],
  [1,2,3,2,2,2,1,1,3,3,1,2,2,2,1,1,3,1,1,2,2,1,1],
  [3,1,1,3,1,1,2,2,2,1,1,3,1,1,1,2,2,1,1,3,2,2,2],
  [1,1,1,3,1,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,2],
  [1,1,1,3,1,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,3],
  [3,1,1,3,1,1,2,2,2,1,1,3,1,1,1,2,2,1,1,3,1,2,2,1],
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,2,1,1,3,3,2,2,1,1,2],
  [3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,2],
  [3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,3],
  [1,1,1,3,1,2,2,1,1,3,3,2,2,1,1,3,1,1,1,2,2,1,1,3,1,2,2,1],
  [3,1,1,3,1,1,2,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,2],
  [3,1,1,3,1,1,2,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,3],
  [1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,2],
  [1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,3],
  [1,3,2,1,1,3,2,1,2,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,2],
  [1,3,2,1,1,3,2,1,2,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,3],
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,2],
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,3]
]

/-- The numbers that the common elements are made of. -/
def Dig (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 3

/-- Plutonium that ends in the number `m`. -/
def Pu (m : Nat) : List Nat :=
  [3,1,2,2,1,1,3,2,2,2,1,2,2,2,1,1,2,1,1,2,3,2,2,2,1,1,m]

/-- Neptunium that ends in the number `m`. -/
def Np (m : Nat) : List Nat :=
  [1,3,1,1,2,2,2,1,1,3,3,2,1,1,3,2,2,1,1,2,2,1,1,2,1,3,3,2,2,1,1,m]

/-- For every number `m` other than 1, 2 and 3 there are two transuranic elements.
0 is such a number here, since Lean's numbers begin at 0. -/
def Transuranic (e : List Nat) : Prop := ∃ m, ¬ Dig m ∧ (e = Pu m ∨ e = Np m)

/-- An element, common or transuranic. -/
def Element (e : List Nat) : Prop := e ∈ elems ∨ Transuranic e

/-- `CompoundP P s`: `s` is made of strings with the property `P`, laid end to end,
which evolve side by side for ever, each as it would alone. -/
def CompoundP (P : List Nat → Prop) (s : List Nat) : Prop :=
  ∃ es : List (List Nat),
    s = es.flatten ∧ (∀ e ∈ es, P e) ∧ ∀ n, day n s = (es.map (day n)).flatten

/-- A compound of the 92 common elements. -/
def Compound (s : List Nat) : Prop := CompoundP (fun e => e ∈ elems) s

/-- A compound of elements, common or transuranic. -/
def CompoundE (s : List Nat) : Prop := CompoundP Element s

/-- `norun4 d c u`: after `c` copies of `d`, the string `u` never makes a run of four. -/
def norun4 (d c : Nat) : List Nat → Bool
  | [] => true
  | x :: u => if x = d then decide (c < 3) && norun4 d (c + 1) u else norun4 x 1 u

/-- Strings of 1s, 2s and 3s in which no digit comes four times running. -/
def C3 (u : List Nat) : Prop := (∀ x ∈ u, Dig x) ∧ norun4 0 0 u = true

/-- A string splits if it is two strings, neither of them empty, that evolve side by
side for ever. -/
def Splits (e : List Nat) : Prop :=
  ∃ a b, a ≠ [] ∧ b ≠ [] ∧ e = a ++ b ∧ ∀ n, day n e = day n a ++ day n b

/-- An atom is a string, not empty, that does not split. -/
def Atom (e : List Nat) : Prop := e ≠ [] ∧ ¬ Splits e

end LookAndSay
