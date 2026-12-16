/-
Small.lean: a few more functions written for Lean's kernel (see Fast.lean), for the
smaller checks: day 23 of the slowest string, and that the elements are atoms.
-/
import LookAndSay.Fast

namespace LookAndSay

noncomputable def dayK (n : Nat) (s : List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) s (fun _ ih => lookK ih) n

theorem dayK_eq (n : Nat) (s : List Nat) : dayK n s = day n s := by
  induction n with
  | zero => rfl
  | succ n ih => show lookK (dayK n s) = _; rw [ih, lookK_eq]; rfl

noncomputable def anyK {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec false (fun x _ ih => cond (f x) true ih) l

theorem anyK_true {α : Type} {l : List α} {f : α → Bool} (h : anyK l f = true) :
    ∃ x ∈ l, f x = true := by
  induction l with
  | nil => exact absurd h Bool.false_ne_true
  | cons a l ih =>
    have h' : cond (f a) true (anyK l f) = true := h
    cases fa : f a with
    | true => exact ⟨a, by simp, fa⟩
    | false =>
      rw [fa] at h'
      obtain ⟨x, hx, e⟩ := ih h'
      exact ⟨x, by simp [hx], e⟩

theorem anyK_of_mem {α : Type} {l : List α} {f : α → Bool} {x : α} (hx : x ∈ l)
    (h : f x = true) : anyK l f = true := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    show cond (f a) true (anyK l f) = true
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [h]; rfl
    · rw [ih hx]; cases f a <;> rfl

theorem leqK_refl (a : List Nat) : leqK a a = true := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    show cond (x.beq x) (leqK a a) false = true
    rw [ih]; simp

noncomputable def takeK (n : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun _ ih l => List.casesOn l [] (fun x l' => x :: ih l')) n

theorem takeK_eq (n : Nat) : ∀ l, takeK n l = l.take n := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x l => show x :: takeK n l = _; rw [ih]; rfl

noncomputable def dropK (n : Nat) : List Nat → List Nat :=
  Nat.rec (motive := fun _ => List Nat → List Nat) (fun l => l)
    (fun _ ih l => List.casesOn l [] (fun _ l' => ih l')) n

theorem dropK_eq (n : Nat) : ∀ l, dropK n l = l.drop n := by
  induction n with
  | zero => intro l; rfl
  | succ n ih =>
    intro l
    cases l with
    | nil => rfl
    | cons x l => show dropK n l = _; rw [ih]; rfl

end LookAndSay
