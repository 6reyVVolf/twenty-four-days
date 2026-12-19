/-
Abundance.lean: how many atoms of each element a string holds, day by day.

From day 24 on a string is elements laid end to end (`every_string`), and each element
falls, a day on, into the elements of its row of the decay table. So the number of
atoms of each kind among the descendants of an element can be worked out from the
table alone. This file has the functions that do it, `scnt` and `stot`, and the proof
that the numbers they give are the numbers of atoms in a cutting of the real string.
-/
import LookAndSay.Growth
import LookAndSay.Species

namespace LookAndSay

/-! ### Cuttings, and counting in them -/

/-- `Cut s es`: the string `s` is the elements `es` laid end to end, and on every later
day it is what they have become, each on its own, laid end to end. It is the body of
`CompoundE s` with the list named. -/
def Cut (s : List Nat) (es : List (List Nat)) : Prop :=
  s = es.flatten ∧ (∀ e ∈ es, Element e) ∧ ∀ n, day n s = (es.map (day n)).flatten

theorem cut_compoundE {s : List Nat} {es : List (List Nat)} (h : Cut s es) : CompoundE s :=
  ⟨es, h⟩

/-- How often the string `a` stands in a list of strings. -/
def occ (a : List Nat) : List (List Nat) → Nat
  | [] => 0
  | e :: es => (if e = a then 1 else 0) + occ a es

theorem occ_append (a : List Nat) (xs ys : List (List Nat)) :
    occ a (xs ++ ys) = occ a xs + occ a ys := by
  induction xs with
  | nil => simp [occ]
  | cons x xs ih => simp only [List.cons_append, occ, ih]; omega

/-- How often the number `j` stands in a list of numbers. -/
def cntI (j : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (if k = j then 1 else 0) + cntI j ks

theorem cntI_append (j : Nat) (xs ys : List Nat) :
    cntI j (xs ++ ys) = cntI j xs + cntI j ys := by
  induction xs with
  | nil => simp [cntI]
  | cons x xs ih => simp only [List.cons_append, cntI, ih]; omega

/-! ### The numbers of atoms, from the table alone -/

/-- `scnt j n i`: how many atoms of species `j` there are among what species `i` has
become `n` days on, by the decay table. On day 0 there is the species itself; each day
after, add up the row. Written with a recursor for Lean's kernel, as `slen` is. -/
noncomputable def scnt (j : Nat) (n : Nat) : Nat → Nat :=
  Nat.rec (fun i => cond (Nat.beq i j) 1 0) (fun _ prev i => sumK prev (decayRow i)) n

/-- `stot n i`: how many atoms species `i` has become `n` days on, by the decay table. -/
noncomputable def stot (n : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 1) (fun _ prev i => sumK prev (decayRow i)) n

theorem scnt_zero (j i : Nat) : scnt j 0 i = if i = j then 1 else 0 := by
  show cond (Nat.beq i j) 1 0 = _
  by_cases h : i = j
  · subst h; simp
  · have : Nat.beq i j = false := by
      cases hb : Nat.beq i j with
      | false => rfl
      | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
    simp [this, h]

theorem scnt_succ (j n i : Nat) : scnt j (n + 1) i = ((decayRow i).map (scnt j n)).sum := by
  show sumK (scnt j n) (decayRow i) = _
  exact sumK_eq _ _

theorem stot_zero (i : Nat) : stot 0 i = 1 := rfl

theorem stot_succ (n i : Nat) : stot (n + 1) i = ((decayRow i).map (stot n)).sum := by
  show sumK (stot n) (decayRow i) = _
  exact sumK_eq _ _

/-- Hydrogen stays one atom of hydrogen. -/
theorem decayRow_3 : decayRow 3 = [3] := by decide +kernel

theorem stot_3 (n : Nat) : stot n 3 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stot_succ, decayRow_3]; simp [ih]

theorem scnt_3 (j n : Nat) : scnt j n 3 = if j = 3 then 1 else 0 := by
  induction n with
  | zero => rw [scnt_zero]; by_cases h : j = 3 <;> simp [h, eq_comm]
  | succ n ih => rw [scnt_succ, decayRow_3]; simp [ih]

/-! ### The table's numbers are the strings' -/

/-- What `cnt_species` says of one species on one day: its string that day is species
laid end to end, written by their numbers `is`; these evolve side by side for ever; and
the list has the table's numbers of each kind, and the table's length. -/
def Counted (t i : Nat) (is : List Nat) : Prop :=
  (∀ x ∈ is, x < 94) ∧ day t (species i) = (is.map species).flatten ∧
    (∀ n, day n (day t (species i)) = (is.map (fun x => day n (species x))).flatten) ∧
    (∀ j, cntI j is = scnt j t i) ∧ is.length = stot t i

/-- Species lists laid end to end. -/
theorem joinC (t : Nat) (ks : List Nat) (h : ∀ k ∈ ks, ∃ is, Counted t k is) :
    ∃ is : List Nat, (∀ x ∈ is, x < 94) ∧
      (ks.map (fun k => day t (species k))).flatten = (is.map species).flatten ∧
      (∀ n, (ks.map (fun k => day n (day t (species k)))).flatten
        = (is.map (fun x => day n (species x))).flatten) ∧
      (∀ j, cntI j is = (ks.map (scnt j t)).sum) ∧ is.length = (ks.map (stot t)).sum := by
  induction ks with
  | nil => exact ⟨[], by simp, rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨i1, L1, E1, D1, C1, T1⟩ := h k (by simp)
    obtain ⟨i2, L2, E2, D2, C2, T2⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨i1 ++ i2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact L1 x hx
      · exact L2 x hx
    · rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, E1, E2]
    · intro n
      rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, D1 n, D2 n]
    · intro j
      rw [cntI_append, C1 j, C2 j, List.map_cons, List.sum_cons]
    · rw [List.length_append, T1, T2, List.map_cons, List.sum_cons]

/-- **The table gives the true numbers of atoms.** `t` days on, species `i` is species
laid end to end which evolve side by side for ever, `scnt j t i` of them of species `j`
for each `j`, and `stot t i` in all. -/
theorem cnt_species : ∀ (t i : Nat), i < 94 → ∃ is, Counted t i is := by
  intro t
  induction t with
  | zero =>
    intro i hi
    refine ⟨[i], ?_, ?_, ?_, ?_, rfl⟩
    · intro x hx
      simp at hx
      omega
    · show species i = ([i].map species).flatten
      simp
    · intro n
      show day n (species i) = _
      simp
    · intro j
      rw [scnt_zero]
      simp [cntI]
  | succ t ih =>
    intro i hi
    obtain ⟨hf, hc⟩ := look_species hi
    obtain ⟨is, L, E, D, C, T⟩ := joinC t (decayRow i) (fun k hk => ih k (decayRow_lt hi hk))
    have e : day (t + 1) (species i) = day t ((decayRow i).map species).flatten := by
      rw [day_succ, ← day_look, hf]
    refine ⟨is, L, ?_, ?_, ?_, ?_⟩
    · rw [e, chain_split _ hc t, List.map_map]
      exact E
    · intro n
      rw [e, ← day_add, chain_split _ hc (n + t), List.map_map, ← D n]
      congr 1
      apply List.map_congr_left
      intro k _
      simp [day_add]
    · intro j
      rw [C j, scnt_succ]
    · rw [T, stot_succ]

end LookAndSay
