/-
Growth.lean: how fast every string grows.

Conway's constant is 1.303577...: the factor by which a string grows each day, in
the long run. This file proves it without real numbers, as two inequalities between
whole numbers that hold for every string but the empty one and 22, from a named day
on: `(q + d) · len n ≤ q · len (n + 1)` and `q' · len (n + 1) ≤ p' · len n`.

The method. From day 24 a string is elements, each on its own, so its length is the
sum of theirs (`len_elements`). If on some day every species but hydrogen grows by a
factor between two bounds, then it does so on the next day too, because a species'
length on the next day is the sum of the lengths of what it falls into, and a sum of
quantities that each grow by a factor within the bounds grows by a factor within the
bounds. So one check of the table on one day, by Lean's kernel, holds for ever
(`inv_forever`). Hydrogen alone does not grow; a little room is kept below for it.
-/
import LookAndSay.Lengths

namespace LookAndSay

/-! ### Hydrogen does not grow -/

theorem day_22 (n : Nat) : day n [2,2] = [2,2] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [day_succ, ih]; rfl

theorem len_22 (n : Nat) : len n [2,2] = 2 := by
  unfold len; rw [day_22]; rfl

theorem slen_3 (n : Nat) : slen n 3 = 2 := by
  rw [← len_species n 3 (by decide), species_3]; exact len_22 n

/-! ### Rows of the decay table: how much hydrogen -/

/-- How often hydrogen, species 3, stands in a row; and how often anything else. -/
def cntH : List Nat → Nat
  | [] => 0
  | j :: js => (if j = 3 then 1 else 0) + cntH js

def cntN : List Nat → Nat
  | [] => 0
  | j :: js => (if j = 3 then 0 else 1) + cntN js

/-- In the row of any species but hydrogen, hydrogen is outnumbered: with h hydrogens
and k others, 2 + h ≤ 2k. (No row has more than one hydrogen, and a row with one has at
least three others.) -/
theorem rows_ok : (List.range 94).all (fun i => i == 3 ||
    decide (2 + cntH (decayRow i) ≤ 2 * cntN (decayRow i))) = true := by
  decide +kernel

theorem row_ok {i : Nat} (hi : i < 94) (h3 : i ≠ 3) :
    2 + cntH (decayRow i) ≤ 2 * cntN (decayRow i) := by
  have h := List.all_eq_true.mp rows_ok i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h h3
  · exact h

/-- Adding up a row, from below. `f` is the lengths on one day and `g` on the next. -/
theorem row_lower (q d : Nat) (f g : Nat → Nat) (js : List Nat)
    (hf3 : f 3 = 2) (hg3 : g 3 = 2)
    (h : ∀ j, j ∈ js → j ≠ 3 → (q + d) * f j + 4 * d ≤ q * g j) :
    (q + d) * (js.map f).sum + 4 * d * cntN js ≤ q * (js.map g).sum + 2 * d * cntH js := by
  induction js with
  | nil => simp [cntN, cntH]
  | cons j js ih =>
    have ih' := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons, cntN, cntH]
    by_cases hj : j = 3
    · subst hj
      rw [hf3, hg3]
      simp only [↓reduceIte]
      grind
    · have hjj := h j (List.mem_cons_self ..) hj
      simp only [hj, ↓reduceIte]
      grind

/-- Adding up a row, from above. -/
theorem row_upper (q' p' : Nat) (f g : Nat → Nat) (js : List Nat) (hq : q' ≤ p')
    (hf3 : f 3 = 2) (hg3 : g 3 = 2)
    (h : ∀ j, j ∈ js → j ≠ 3 → q' * g j ≤ p' * f j) :
    q' * (js.map g).sum ≤ p' * (js.map f).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have ih' := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons]
    by_cases hj : j = 3
    · subst hj
      rw [hf3, hg3]
      have := Nat.mul_le_mul_right 2 hq
      grind
    · have hjj := h j (List.mem_cons_self ..) hj
      grind

/-! ### One day's check holds for ever -/

/-- `Inv q d q' p' n`: on day `n` every species but hydrogen grows by a factor of at
least `(q + d)/q`, with `4d/q` digits to spare, and of at most `p'/q'`. -/
def Inv (q d q' p' n : Nat) : Prop :=
  ∀ i, i < 94 → i ≠ 3 →
    (q + d) * slen n i + 4 * d ≤ q * slen (n + 1) i ∧ q' * slen (n + 1) i ≤ p' * slen n i

theorem inv_step {q d q' p' n : Nat} (hq : q' ≤ p') (h : Inv q d q' p' n) :
    Inv q d q' p' (n + 1) := by
  intro i hi h3
  have L := row_lower q d (slen n) (slen (n + 1)) (decayRow i) (slen_3 n) (slen_3 (n + 1))
    (fun j hj hj3 => (h j (decayRow_lt hi hj) hj3).1)
  have U := row_upper q' p' (slen n) (slen (n + 1)) (decayRow i) hq (slen_3 n) (slen_3 (n + 1))
    (fun j hj hj3 => (h j (decayRow_lt hi hj) hj3).2)
  have R := row_ok hi h3
  rw [slen_succ (n + 1) i, slen_succ n i]
  refine ⟨?_, U⟩
  have R2 : 4 * d + 2 * d * cntH (decayRow i) ≤ 4 * d * cntN (decayRow i) := by
    have := Nat.mul_le_mul_left (2 * d) R
    grind
  omega

theorem inv_forever {q d q' p' N : Nat} (hq : q' ≤ p') (h : Inv q d q' p' N) :
    ∀ n, N ≤ n → Inv q d q' p' n := by
  intro n hn
  induction n with
  | zero =>
    have : N = 0 := by omega
    subst this; exact h
  | succ n ih =>
    by_cases e : N = n + 1
    · subst e; exact h
    · exact inv_step hq (ih (by omega))

/-- The check, for Lean's kernel: `Inv` on day `N`, as a computation. -/
noncomputable def invB (q d q' p' N : Nat) : Bool :=
  (List.range 94).all (fun i => i == 3 ||
    (Nat.ble ((q + d) * slen N i + 4 * d) (q * slen (N + 1) i) &&
      Nat.ble (q' * slen (N + 1) i) (p' * slen N i)))

theorem inv_of_check {q d q' p' N : Nat} (h : invB q d q' p' N = true) : Inv q d q' p' N := by
  intro i hi h3
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.ble_eq] at hh
  rcases hh with hh | hh
  · exact absurd hh h3
  · exact hh

/-! ### From species to elements to strings -/

/-- How often hydrogen stands in a list of strings; and how often anything else. -/
def cntHe : List (List Nat) → Nat
  | [] => 0
  | e :: es => (if e = [2,2] then 1 else 0) + cntHe es

def cntNe : List (List Nat) → Nat
  | [] => 0
  | e :: es => (if e = [2,2] then 0 else 1) + cntNe es

theorem tot_lower (q d : Nat) (es : List (List Nat)) (m : Nat)
    (h : ∀ e ∈ es, e ≠ [2,2] → (q + d) * len m e + 4 * d ≤ q * len (m + 1) e) :
    (q + d) * tot es m + 4 * d * cntNe es ≤ q * tot es (m + 1) + 2 * d * cntHe es := by
  induction es with
  | nil => simp [tot_nil, cntNe, cntHe]
  | cons e es ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [tot_cons, cntNe, cntHe]
    by_cases he : e = [2,2]
    · subst he
      rw [len_22, len_22]
      simp only [↓reduceIte]
      grind
    · have hee := h e (List.mem_cons_self ..) he
      simp only [he, ↓reduceIte]
      grind

theorem tot_upper (q' p' : Nat) (es : List (List Nat)) (m : Nat) (hq : q' ≤ p')
    (h : ∀ e ∈ es, e ≠ [2,2] → q' * len (m + 1) e ≤ p' * len m e) :
    q' * tot es (m + 1) ≤ p' * tot es m := by
  induction es with
  | nil => simp [tot_nil]
  | cons e es ih =>
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [tot_cons]
    by_cases he : e = [2,2]
    · subst he
      rw [len_22, len_22]
      have := Nat.mul_le_mul_right 2 hq
      grind
    · have hee := h e (List.mem_cons_self ..) he
      grind

/-! ### No two hydrogens side by side -/

/-- Four of a number running fail the test, wherever they stand. -/
theorem norun4_four (p : List Nat) (x : Nat) (s : List Nat) :
    ∀ d c, norun4 d c (p ++ x :: x :: x :: x :: s) = false := by
  induction p with
  | nil =>
    intro d c
    by_cases hx : x = d
    · subst hx
      simp [norun4]
      omega
    · simp [norun4, hx]
  | cons y p ih =>
    intro d c
    by_cases hy : y = d
    · subst hy
      simp [norun4, ih y (c + 1)]
    · simp [norun4, hy, ih y 1]

/-- No two neighbours in the list are both hydrogen. -/
def NoHH (es : List (List Nat)) : Prop :=
  ∀ a b : List (List Nat), es ≠ a ++ [2,2] :: [2,2] :: b

theorem noHH_of_norun {es : List (List Nat)} (h : norun4 0 0 es.flatten = true) : NoHH es := by
  intro a b e
  rw [e] at h
  have : (a ++ [2,2] :: [2,2] :: b).flatten = a.flatten ++ 2 :: 2 :: 2 :: 2 :: b.flatten := by
    simp
  rw [this, norun4_four] at h
  cases h

theorem noHH_tail {e : List Nat} {es : List (List Nat)} (h : NoHH (e :: es)) : NoHH es := by
  intro a b eq
  exact h (e :: a) b (by rw [eq]; rfl)

/-- Then hydrogen is outnumbered, or nearly. -/
theorem cnt_bound (es : List (List Nat)) (h : NoHH es) :
    cntHe es ≤ cntNe es + 1 ∧ (es.head? ≠ some [2,2] → cntHe es ≤ cntNe es) := by
  induction es with
  | nil => simp [cntHe, cntNe]
  | cons e es ih =>
    obtain ⟨i1, i2⟩ := ih (noHH_tail h)
    simp only [cntHe, cntNe]
    by_cases he : e = [2,2]
    · subst he
      have hd : es.head? ≠ some [2,2] := by
        intro hh
        cases es with
        | nil => simp at hh
        | cons x xs =>
          simp at hh
          subst hh
          exact h [] xs rfl
      have := i2 hd
      simp
      omega
    · simp [he]
      omega

theorem all_hydrogen (es : List (List Nat)) (h0 : cntNe es = 0) (h : NoHH es) :
    es = [] ∨ es = [[2,2]] := by
  cases es with
  | nil => exact Or.inl rfl
  | cons e es =>
    right
    simp only [cntNe] at h0
    by_cases he : e = [2,2]
    · subst he
      cases es with
      | nil => rfl
      | cons x xs =>
        simp only [cntNe] at h0
        by_cases hx : x = [2,2]
        · subst hx; exact absurd rfl (h [] xs)
        · simp [hx] at h0
    · simp [he] at h0

/-! ### Only the empty string and 22 stay as they are -/

theorem say_ge (s : List Nat) : ∀ c d, ∃ c' u, c ≤ c' ∧ say c d s = c' :: d :: u := by
  induction s with
  | nil => intro c d; exact ⟨c, [], Nat.le_refl _, rfl⟩
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h
      obtain ⟨c', u, hc, e⟩ := ih (c + 1) x
      exact ⟨c', u, by omega, by rw [say_cons_same, e]⟩
    · exact ⟨c, say 1 x s, Nat.le_refl _, say_cons_diff c s h⟩

theorem look_eq_22 {s : List Nat} (h : look s = [2,2]) : s = [2,2] := by
  cases s with
  | nil => cases h
  | cons x t =>
    rw [look_cons] at h
    obtain ⟨c1, u1, _, e1⟩ := say_ge t 1 x
    have hx : x = 2 := by
      rw [e1] at h
      injection h with _ h2
      injection h2 with h3 _
    subst hx
    cases t with
    | nil => cases h
    | cons y t' =>
      by_cases hy : y = 2
      · subst hy
        rw [say_cons_same] at h
        cases t' with
        | nil => rfl
        | cons z t'' =>
          by_cases hz : z = 2
          · subst hz
            rw [say_cons_same] at h
            obtain ⟨c3, u3, hc3, e3⟩ := say_ge t'' 3 2
            rw [e3] at h
            injection h with h1 _
            omega
          · rw [say_cons_diff _ _ hz] at h
            obtain ⟨c4, u4, _, e4⟩ := say_ge t'' 1 z
            rw [e4] at h
            injection h with _ h2
            injection h2 with _ h3
            cases h3
      · rw [say_cons_diff _ _ hy] at h
        injection h with h1 _
        cases h1

theorem day_eq_22 (n : Nat) {u : List Nat} (h : day n u = [2,2]) : u = [2,2] := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (look_eq_22 h)

theorem day_eq_nil (n : Nat) {u : List Nat} (h : day n u = []) : u = [] := by
  cases u with
  | nil => rfl
  | cons x t => exact absurd h (day_ne n _ (List.cons_ne_nil _ _))

/-! ### The theorem -/

/-- If every species but hydrogen grows within the bounds on day `N`, then every string
but the empty one and 22 grows within them from day `N + 24` on: for `n` from `N + 24`
on, day `n + 1` against day `n`. -/
theorem growth_of_inv {q d q' p' N : Nat} (hq : q' ≤ p') (hI : Inv q d q' p' N)
    (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : N + 24 ≤ n) :
    (q + d) * len n u ≤ q * len (n + 1) u ∧ q' * len (n + 1) u ≤ p' * len n u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
  obtain ⟨es, E, F, D⟩ := len_elements u 24 (Nat.le_refl _)
  have I : Inv q d q' p' m := inv_forever hq hI m (by omega)
  have el : ∀ e ∈ es, e ≠ [2,2] →
      (q + d) * len m e + 4 * d ≤ q * len (m + 1) e ∧ q' * len (m + 1) e ≤ p' * len m e := by
    intro e he hne
    obtain ⟨i, hi, h3, L⟩ := element_len (F e he)
    rw [L, L]
    exact I i hi (fun h => hne (h3 h))
  have NH : NoHH es := by
    apply noHH_of_norun
    rw [← E]
    exact look_norun (day 23 u)
  obtain ⟨C1, _⟩ := cnt_bound es NH
  have K : 1 ≤ cntNe es := by
    apply Nat.pos_of_ne_zero
    intro h0
    rcases all_hydrogen es h0 NH with e | e
    · rw [e] at E; exact hu (day_eq_nil 24 E)
    · rw [e] at E; exact h22 (day_eq_22 24 E)
  have Lw := tot_lower q d es m (fun e he hne => (el e he hne).1)
  have Up := tot_upper q' p' es m hq (fun e he hne => (el e he hne).2)
  have h1 : m + 24 + 1 = m + 1 + 24 := by omega
  rw [h1, D m, D (m + 1)]
  refine ⟨?_, Up⟩
  have C2 : 2 * d * cntHe es ≤ 4 * d * cntNe es := by
    have : cntHe es ≤ 2 * cntNe es := by omega
    have := Nat.mul_le_mul_left (2 * d) this
    grind
  omega

/-- **How fast every string grows.** Suppose the check of day `N` succeeds for the
bounds `(q + d)/q` and `p'/q'`. Then for every finite string of natural numbers but
the empty one and 22, and every day `n` from `N + 24` on, the string on day `n + 1` is
at least `(q + d)/q` times and at most `p'/q'` times as long as on day `n`. (These are
fractions when `q` and `q'` are positive, as in every use here. The type does not ask
that they be, and with all five numbers 0 it says only `0 ≤ 0`.) -/
theorem growth_bracket {q d q' p' N : Nat} (hq : q' ≤ p') (hc : invB q d q' p' N = true)
    (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : N + 24 ≤ n) :
    (q + d) * len n u ≤ q * len (n + 1) u ∧ q' * len (n + 1) u ≤ p' * len n u :=
  growth_of_inv hq (inv_of_check hc) u hu h22 n hn

end LookAndSay
