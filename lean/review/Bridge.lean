/-
Bridge.lean: is the rule of the other Lean proof the rule of this one?

There is an earlier Lean proof of the theorem for every string, at
github.com/MarcPotempa/conway-cosmological-lean-proof (see the README, "What came
before"). Its rule, `las`, reads a string from the right; `look` in Defs.lean reads
it from the left. The definition of `las` below is copied from that project's
Challenge.lean (revision 0399548, Apache License 2.0), with `Nat` written for `ℕ`.
Nothing else here is from that project. `las_eq_look` proves that the two rules are
one function.

After `lake build`, check with `lake env lean review/Bridge.lean`. Written in the
session of 17 December 2026 that checked the reviewers' reports.
-/
import LookAndSay.Defs

open LookAndSay

namespace Bridge

def las : List Nat → List Nat
  | [] => []
  | d :: R =>
    match las R with
    | c :: x :: rest => if x = d then (c + 1) :: x :: rest else 1 :: d :: c :: x :: rest
    | _ => [1, d]

/-- Put `c` more copies of `d` in front of a string that has already been read out. -/
def join (c d : Nat) : List Nat → List Nat
  | c' :: x :: rest => if x = d then (c + c') :: x :: rest else c :: d :: c' :: x :: rest
  | _ => [c, d]

theorem say_head (s : List Nat) : ∀ c d, ∃ c' rest, say c d s = c' :: d :: rest := by
  induction s with
  | nil => intro c d; exact ⟨c, [], rfl⟩
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h
      obtain ⟨c', rest, e⟩ := ih (c + 1) x
      exact ⟨c', rest, by simp [say, e]⟩
    · exact ⟨c, say 1 x s, by simp [say, h]⟩

theorem say_join (s : List Nat) : ∀ c d, say c d s = join c d (look s) := by
  induction s with
  | nil => intro c d; rfl
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h
      have e1 : say c x (x :: s) = say (c + 1) x s := by simp [say]
      have e2 : look (x :: s) = say 1 x s := rfl
      rw [e1, e2, ih (c + 1) x, ih 1 x]
      match look s with
      | [] => simp [join]
      | [a] => simp [join]
      | c' :: y :: rest =>
        by_cases hy : y = x
        · subst hy; simp [join]; omega
        · simp [join, hy]
    · have e1 : say c d (x :: s) = c :: d :: say 1 x s := by simp [say, h]
      have e2 : look (x :: s) = say 1 x s := rfl
      obtain ⟨c', rest, e⟩ := say_head s 1 x
      rw [e1, e2, e]
      simp [join, h]

theorem las_eq_look (s : List Nat) : las s = look s := by
  induction s with
  | nil => rfl
  | cons d R ih =>
    have e2 : look (d :: R) = say 1 d R := rfl
    rw [e2, say_join R 1 d, ← ih]
    simp only [las]
    match las R with
    | [] => simp [join]
    | [a] => simp [join]
    | c :: x :: rest =>
      by_cases hx : x = d
      · subst hx; simp [join]; omega
      · simp [join, hx]

#print axioms las_eq_look

end Bridge
