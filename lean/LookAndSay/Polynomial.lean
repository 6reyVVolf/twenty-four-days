/-
Polynomial.lean: the growth of every string obeys Conway's polynomial.

Conway's constant, 1.303577..., is the largest root of a polynomial of degree 71.
This file shows where that polynomial sits in the strings themselves, with no real
numbers: from day 24 on, the amount by which any string grows each day obeys the
linear recurrence that the polynomial writes down. It is the gains that obey it and
not the lengths: 22 is 2 long for ever, and the polynomial's value at 1 is -6.
-/
import LookAndSay.Lengths

namespace LookAndSay

/-- Conway's polynomial, of degree 71: the coefficients of x⁰, x¹, ..., x⁷¹. Read from
the top it begins x⁷¹ - x⁶⁹ - 2x⁶⁸ - x⁶⁷ + 2x⁶⁶ + ..., and it ends ... + 3x - 6. -/
def conway : List Int := [
  -6, 3, -6, 12, -4, 7, -7, 1, 0, 5, -2, -4, -12, 2, 7, 12, -7, -10,
  -4, 3, 9, -7, 0, -8, 14, -3, 9, 2, -3, -10, -2, -6, 1, 10, -3, 1,
  7, -7, 7, -12, -5, 8, 6, 10, -8, -8, -7, -3, 9, 1, 6, 6, -2, -3,
  -10, -2, 3, 5, 2, -1, -1, -1, -1, -1, 1, 2, 2, -1, -2, -1, 0, 1
]

/-- `comb c f n = c₀ · f n + c₁ · f (n + 1) + c₂ · f (n + 2) + ⋯` -/
def comb : List Int → (Nat → Int) → Nat → Int
  | [], _, _ => 0
  | c :: cs, f, n => c * f n + comb cs f (n + 1)

/-- How much longer a string is on day `m + 1` than on day `m`. -/
def gain (m : Nat) (s : List Nat) : Int := (len (m + 1) s : Int) - (len m s : Int)

theorem comb_add (c : List Int) (f g : Nat → Int) :
    ∀ n, comb c (fun m => f m + g m) n = comb c f n + comb c g n := by
  induction c with
  | nil => intro n; rfl
  | cons a c ih =>
    intro n
    simp only [comb]
    rw [ih, Int.mul_add]
    omega

theorem comb_zero (c : List Int) : ∀ n, comb c (fun _ => 0) n = 0 := by
  induction c with
  | nil => intro n; rfl
  | cons a c ih => intro n; simp only [comb]; rw [ih]; simp

theorem comb_shift (c : List Int) (f : Nat → Int) (k : Nat) :
    ∀ n, comb c f (n + k) = comb c (fun m => f (m + k)) n := by
  induction c with
  | nil => intro n; rfl
  | cons a c ih =>
    intro n
    simp only [comb]
    rw [← ih (n + 1), Nat.add_right_comm]

/-- The table's gains obey the polynomial, for each of the ninety-four species, from
the species itself on. Lean's kernel adds up seventy-two terms for each. -/
theorem conway_species : (List.range 94).all (fun i =>
    decide (comb conway (fun m => (slen (m + 1) i : Int) - (slen m i : Int)) 0 = 0)) = true := by
  decide +kernel

theorem element_recurrence {e : List Nat} (h : Element e) :
    comb conway (fun m => gain m e) 0 = 0 := by
  obtain ⟨i, hi, _, L⟩ := element_len h
  have e1 : (fun m => gain m e) = (fun m => (slen (m + 1) i : Int) - (slen m i : Int)) := by
    funext m; unfold gain; rw [L, L]
  rw [e1]
  exact of_decide_eq_true (List.all_eq_true.mp conway_species i (List.mem_range.mpr hi))

theorem comb_tot (c : List Int) (es : List (List Nat))
    (h : ∀ e ∈ es, comb c (fun m => gain m e) 0 = 0) :
    comb c (fun m => (tot es (m + 1) : Int) - (tot es m : Int)) 0 = 0 := by
  induction es with
  | nil =>
    have e0 : (fun m => ((tot [] (m + 1) : Nat) : Int) - ((tot [] m : Nat) : Int)) = (fun _ => 0) := by
      funext m; simp [tot_nil]
    rw [e0]; exact comb_zero c 0
  | cons e es ih =>
    have e1 : (fun m => ((tot (e :: es) (m + 1) : Nat) : Int) - ((tot (e :: es) m : Nat) : Int)) =
        (fun m => gain m e + (((tot es (m + 1) : Nat) : Int) - ((tot es m : Nat) : Int))) := by
      funext m; rw [tot_cons, tot_cons]; unfold gain; omega
    rw [e1, comb_add, h e (by simp), ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- **The growth of every string obeys Conway's polynomial.** Take any finite string
of natural numbers, and let g(m) be how much longer it is on day m + 1 than on day m.
Then for every day n from 24 on,
`c₀ · g(n) + c₁ · g(n + 1) + ⋯ + c₇₁ · g(n + 71) = 0`,
where c₀, ..., c₇₁ are the coefficients of Conway's polynomial. -/
theorem gain_recurrence (u : List Nat) (n : Nat) (hn : 24 ≤ n) :
    comb conway (fun m => gain m u) n = 0 := by
  obtain ⟨es, _, F, D⟩ := len_elements u n hn
  have e0 : comb conway (fun m => gain m u) n = comb conway (fun m => gain (m + n) u) 0 := by
    have := comb_shift conway (fun m => gain m u) n 0
    simpa using this
  have e1 : (fun m => gain (m + n) u) =
      (fun m => ((tot es (m + 1) : Nat) : Int) - ((tot es m : Nat) : Int)) := by
    funext m
    unfold gain
    have h1 : m + n + 1 = m + 1 + n := by omega
    rw [h1, D, D]
  rw [e0, e1]
  exact comb_tot conway es (fun e he => element_recurrence (F e he))

/-- The first name of `gain_recurrence`, kept so that files written against it still
compile. The name says lengths and the theorem is about gains; both reviewers of
17 December 2026 found it misleading. -/
theorem length_recurrence (u : List Nat) (n : Nat) (hn : 24 ≤ n) :
    comb conway (fun m => gain m u) n = 0 := gain_recurrence u n hn

end LookAndSay
