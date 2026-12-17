/-
Additional checks for 6reyVVolf/twenty-four-days, revision 5e97c60.
After 'lake build' in lean/, run 'lake env lean /path/to/ReviewChecks.lean'.
This file imports the project. It changes no project declaration.
-/
import LookAndSay

open LookAndSay

namespace ReviewChecks

/- The requested theorem types, reported directly by Lean. -/
#check LookAndSay.every_string
#check LookAndSay.witness_23_every
#check LookAndSay.element_atom
#check LookAndSay.cosmological
#check LookAndSay.exactly
#check LookAndSay.witness_23
#print axioms LookAndSay.every_string
#print axioms LookAndSay.witness_23_every
#print axioms LookAndSay.element_atom
#print axioms LookAndSay.cosmological
#print axioms LookAndSay.exactly
#print axioms LookAndSay.witness_23

/- Some edge cases. The last two concern helper arguments outside the normal calls. -/
example : Compound [] := ⟨[], rfl, by simp, fun n => day_nil n⟩
example : look [0] = [1,0] := by decide
example : look (List.replicate 12 7) = [12,7] := by decide
example : say 0 1 [] = [0,1] := rfl
example : norun4 1 4 [] = true := rfl

/-- A maximal initial run of positive length contributes exactly its count and symbol. -/
theorem maximal_run (n d : Nat) (s : List Nat) (hs : s.head? ≠ some d) :
    look (List.replicate (n+1) d ++ s) = (n+1) :: d :: look s := by
  have run : ∀ c, say c d (List.replicate n d ++ s) = (c+n) :: d :: look s := by
    induction n with
    | zero => intro c; exact say_hd s c d hs
    | succ n ih =>
      intro c
      rw [List.replicate_succ, List.cons_append, say_cons_same, ih,
        show c + 1 + n = c + (n+1) by omega]
  rw [List.replicate_succ, List.cons_append, look_cons, run, Nat.add_comm 1 n]

/-- A run of four somewhere in the given list, with no assumption on the alphabet. -/
def HasFour (u : List Nat) : Prop :=
  ∃ (p : List Nat) (x : Nat) (s : List Nat), u = p ++ x :: x :: x :: x :: s

private theorem rejects_four (p : List Nat) (x : Nat) (s : List Nat) (d c : Nat) :
    norun4 d c (p ++ x :: x :: x :: x :: s) ≠ true := by
  induction p generalizing d c with
  | nil =>
    by_cases hx : x = d
    · subst x
      simp [norun4]
      omega
    · simp [norun4, hx]
  | cons y p ih =>
    by_cases hy : y = d
    · subst y
      simp [norun4, ih d (c+1)]
    · simp [norun4, hy, ih y 1]

private theorem find_four (u : List Nat) (d c : Nat) (hc : c ≤ 3)
    (h : norun4 d c u ≠ true) : HasFour (List.replicate c d ++ u) := by
  induction u generalizing d c with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    by_cases hx : x = d
    · subst x
      by_cases h3 : c = 3
      · subst c; exact ⟨[], d, xs, rfl⟩
      have hl : c < 3 := by omega
      have h' : norun4 d (c + 1) xs ≠ true := by simpa [norun4, hl] using h
      have H := ih d (c+1) (by omega) h'
      rw [List.replicate_succ', List.append_assoc, List.singleton_append] at H
      exact H
    · have h' : norun4 x 1 xs ≠ true := by simpa [norun4, hx] using h
      obtain ⟨p, y, t, e⟩ := ih x 1 (by decide) h'
      change x :: xs = _ at e
      exact ⟨List.replicate c d ++ p, y, t, by rw [e, List.append_assoc]⟩

theorem norun4_iff (u : List Nat) : norun4 0 0 u = true ↔ ¬ HasFour u := by
  constructor
  · rintro h ⟨p,x,s,rfl⟩
    exact rejects_four p x s 0 0 h
  · intro h
    by_cases h' : norun4 0 0 u = true
    · exact h'
    exact absurd (find_four u 0 0 (by decide) h') h

/-- Requiring the alphabet at every day is equivalent to the project's seed condition. -/
theorem all_days_digits (u : List Nat) : (∀ n, ∀ x ∈ day n u, Dig x) ↔ C3 u :=
  ⟨fun h => look_dig (h 1), fun h n => (C3_day n h).1⟩

/-- The exact day on which all inputs work, including the exclusion of each earlier day. -/
theorem sharp (n : Nat) : (∀ u, CompoundE (day n u)) ↔ 24 ≤ n := by
  constructor
  · intro h
    by_cases hlt : 24 ≤ n
    · exact hlt
    exfalso
    have hw := compoundE_day (23 - n) (h slow)
    rw [← day_add, show 23 - n + n = 23 by omega] at hw
    exact witness_23_every hw
  · exact fun hn u => every_string u n hn

/-- The common elements suffice on some day precisely for the indicated seeds. -/
theorem ever_common (u : List Nat) : (∃ n, Compound (day n u)) ↔ C3 u :=
  ⟨fun ⟨n,h⟩ => only_these u n h, fun h => ⟨24, (LookAndSay.exactly u).mp h⟩⟩

/-- A seed using only 1, 2, 3 need never reach a common-element compound. -/
theorem four_ones_counterexample :
    (∀ x ∈ [1,1,1,1], Dig x) ∧ look [1,1,1,1] = [4,1] ∧
    ∀ n, ¬ Compound (day n [1,1,1,1]) := by
  exact ⟨by simp [Dig], by decide, fun n h => four_ones (only_these _ n h)⟩

private theorem short_run (u : List Nat) (d c : Nat) (h : u.length + c ≤ 3) :
    norun4 d c u = true := by
  induction u generalizing d c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    by_cases hx : x = d
    · subst x
      have hc : c < 3 := by omega
      simp [norun4, hc, ih d (c + 1) (by omega)]
    · simp [norun4, hx, ih x 1 (by omega)]

/-- Every shorter seed over the same alphabet works. -/
theorem shorter_seeds (u : List Nat) (hd : ∀ x ∈ u, Dig x) (hl : u.length < 4) :
    Compound (day 24 u) :=
  (LookAndSay.exactly u).mp ⟨hd, short_run u 0 0 (by omega)⟩

/- A collision loses two output entries. No other join can compensate for it. -/
private theorem say_length (s : List Nat) (d c k : Nat) :
    (say c d s).length = (say k d s).length := by
  induction s generalizing c k with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = d
    · subst x
      rw [say_cons_same, say_cons_same, ih (c + 1) (k + 1)]
    · rw [say_cons_diff c xs h, say_cons_diff k xs h]
      rfl

private theorem say_join (s b : List Nat) (c d : Nat) :
    (say c d (s ++ b)).length + (if b.head? = some (lastd d s) then 2 else 0)
      = (say c d s).length + (look b).length := by
  induction s generalizing c d with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      by_cases h : x = d
      · subst x
        rw [List.nil_append, say_cons_same, say_length xs d (c + 1) 1]
        simp [Nat.add_comm]
      · simp [say_cons_diff c xs h, h]
        omega
  | cons x xs ih =>
    by_cases h : x = d
    · subst x
      rw [List.cons_append, say_cons_same, say_cons_same, lastd_cons]
      exact ih _ _
    · rw [List.cons_append, say_cons_diff c _ h, say_cons_diff c xs h, lastd_cons]
      simp only [List.length_cons]
      have := ih 1 x
      omega

private theorem join_le (a b : List Nat) :
    (look (a ++ b)).length ≤ (look a).length + (look b).length := by
  cases a with
  | nil => simp
  | cons d s =>
    simp only [List.cons_append, look_cons]
    have := say_join s b 1 d
    omega

private theorem sum_bound (es : List (List Nat)) :
    (look es.flatten).length ≤ (es.map look).flatten.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons a es ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, List.length_append]
    exact Nat.le_trans (join_le a es.flatten) (Nat.add_le_add_left ih _)

private theorem collision (before after : List (List Nat)) (a b : List Nat)
    (ha : a ≠ []) (hb : b.head? = some (lst a)) :
    (look (before ++ a :: b :: after).flatten).length <
      ((before ++ a :: b :: after).map look).flatten.length := by
  induction before with
  | nil =>
    cases a with
    | nil => exact absurd rfl ha
    | cons d s =>
      have hm : (b :: after).flatten.head? = some (lastd d s) := by
        cases b with
        | nil => simp at hb
        | cons => exact hb
      have j := say_join s (b :: after).flatten 1 d
      rw [ite_eq_left hm] at j
      have k := sum_bound (b :: after)
      change (say 1 d (s ++ (b :: after).flatten)).length <
        (say 1 d s ++ ((b :: after).map look).flatten).length
      rw [List.length_append]
      omega
  | cons x xs ih =>
    rw [List.cons_append, List.flatten_cons, List.map_cons, List.flatten_cons,
        List.length_append]
    exact Nat.lt_of_le_of_lt (join_le _ _) (Nat.add_lt_add_left ih _)

/-- A fixed list of pieces that evolves independently cannot hide a boundary merge. -/
theorem neighbours {s : List Nat} {es : List (List Nat)}
    (he : ∀ n, day n s = (es.map (day n)).flatten)
    (before after : List (List Nat)) (a b : List Nat)
    (hs : es = before ++ a :: b :: after) (ha : a ≠ []) (n : Nat) :
    (day n b).head? ≠ some (lst (day n a)) := by
  intro hit
  have h : look (es.map (day n)).flatten = ((es.map (day n)).map look).flatten := by
    rw [← he n, ← day_succ, he (n+1), List.map_map]
    rfl
  rw [hs, List.map_append, List.map_cons, List.map_cons] at h
  exact (Nat.ne_of_lt (collision _ _ _ _ (day_ne n a ha) hit)) (congrArg List.length h)

/-- Item 14(a), with the corrected seed hypothesis and explicit adjacent boundaries. -/
theorem corrected_14a (u : List Nat) (hu : C3 u) (n : Nat) (hn : 24 ≤ n) :
    elems.length = 92 ∧ elems.Nodup ∧
    ∃ es : List (List Nat), day n u = es.flatten ∧
      (∀ e ∈ es, e ∈ elems ∧ Atom e) ∧
      (∀ m, day m (day n u) = (es.map (day m)).flatten) ∧
      ∀ before after a b, es = before ++ a :: b :: after →
        ∀ m, (day m b).head? ≠ some (lst (day m a)) := by
  obtain ⟨es, he, hmem, hdays⟩ := cosmological u hu n hn
  have atoms : ∀ e ∈ es, Atom e := fun e h => element_atom (Or.inl (hmem e h))
  refine ⟨ninety_two.1, elems_distinct.1, es, he, fun e h => ⟨hmem e h, atoms e h⟩,
    hdays, ?_⟩
  intro before after a b hs
  exact neighbours hdays before after a b hs (atoms a (by rw [hs]; simp)).1

#print axioms maximal_run
#print axioms norun4_iff
#print axioms all_days_digits
#print axioms sharp
#print axioms ever_common
#print axioms four_ones_counterexample
#print axioms shorter_seeds
#print axioms neighbours
#print axioms corrected_14a
end ReviewChecks
