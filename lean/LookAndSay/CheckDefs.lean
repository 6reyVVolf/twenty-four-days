/-
CheckDefs.lean: the two tables, decoded, and what is to be checked of each entry.
(The 7 in the names is the seven levels of the machine that this search uses.)
-/
import LookAndSay.Search
import LookAndSay.Tables

namespace LookAndSay

/-- The table of states. -/
noncomputable def T7 : Tree St := Tree.addParts decs tcParts Tree.leaf

/-- The table of good strings. -/
noncomputable def G7 : Tree (List Nat) := Tree.addParts decl gcParts Tree.leaf

/-- How many runs deep the search may go before it must meet the table again. -/
def FUEL : Nat := 30

/-- The search succeeds from the state that `c` stands for. -/
noncomputable def stateOK (c : Nat) : Bool := stOK T7 G7 FUEL (decs c)

/-- The string that `c` stands for settles into elements within fifteen days. -/
noncomputable def goodOK (c : Nat) : Bool := settle 15 (decl c)

theorem all_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by
  intro x hx; simp at hx

theorem all_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (h : P a)
    (ht : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact ht x hx

/-- To check a search from a state one first step at a time. -/
theorem allK_cds (f : Nat × Nat → Bool)
    (h0 : f (1, 1) = true) (h1 : f (1, 2) = true) (h2 : f (1, 3) = true)
    (h3 : f (2, 1) = true) (h4 : f (2, 2) = true) (h5 : f (2, 3) = true)
    (h6 : f (3, 1) = true) (h7 : f (3, 2) = true) (h8 : f (3, 3) = true) :
    allK cds f = true := by
  show cond (f (1, 1)) (cond (f (1, 2)) (cond (f (1, 3)) (cond (f (2, 1)) (cond (f (2, 2))
    (cond (f (2, 3)) (cond (f (3, 1)) (cond (f (3, 2)) (cond (f (3, 3)) true false) false) false)
    false) false) false) false) false) false = true
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]; rfl

end LookAndSay
