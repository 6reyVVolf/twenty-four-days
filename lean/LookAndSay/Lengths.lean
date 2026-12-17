/-
Lengths.lean: how long a string is, day by day.

From day 24 on a string is elements laid end to end, each evolving on its own
(`every_string`). So its length is the sum of theirs, and the length of an element
`n` days on can be worked out from a table: which elements each element falls into
a day on. This file has that table, the function `slen` that works the lengths out
from it, and the proof that they are the lengths.
-/
import LookAndSay.Main

namespace LookAndSay

/-- The length of a string `n` days on. -/
def len (n : Nat) (s : List Nat) : Nat := (day n s).length

/-- The ninety-four species: the 92 in the order of `elems`, then plutonium and
neptunium that end in 4. -/
def species (i : Nat) : List Nat := elems4.getD i []

/-- The decay table. Row `i` names, by their numbers, the species that species `i`
falls into a day on, in order. Nothing is assumed of it: `decay_ok` checks every row. -/
def decay : List (List Nat) := [
  [2],
  [6],
  [7],
  [3],
  [15],
  [16],
  [8],
  [9],
  [17],
  [18],
  [19],
  [20],
  [29],
  [32],
  [31],
  [34],
  [30],
  [38],
  [39],
  [33],
  [43],
  [4,1,5],
  [27,0],
  [21],
  [52],
  [40],
  [41],
  [42],
  [4,12],
  [45],
  [5,14],
  [51],
  [57],
  [58],
  [44],
  [49],
  [50],
  [24,4],
  [54],
  [55],
  [46],
  [47],
  [60],
  [59],
  [10,3,1,14],
  [53],
  [4,35],
  [4,36],
  [23,1,14],
  [61],
  [62],
  [13,25],
  [65],
  [68],
  [24,25],
  [24,26],
  [23,1,28],
  [66],
  [71],
  [37,1,14],
  [64],
  [69],
  [70],
  [73],
  [72],
  [24,48],
  [24,2,3,1,14],
  [23,1,9,3,1,5],
  [79],
  [77],
  [78],
  [24,56],
  [80],
  [83],
  [23,1,63],
  [22,3,1,63],
  [24,67],
  [84],
  [85],
  [24,74],
  [76,35],
  [86],
  [87],
  [37,75],
  [88],
  [89],
  [11,2,3,1,81],
  [11,2,3,1,82],
  [90],
  [91],
  [76,1,81],
  [76,1,82],
  [93],
  [11,2,3,1,92]
]

def decayRow (i : Nat) : List Nat := decay.getD i []

/-- Each row is right: a day on, species `i` cut wherever the split test allows is
the species its row names. -/
theorem decay_ok : (List.range 94).all
    (fun i => atoms (look (species i)) == (decayRow i).map species) = true := by
  decide +kernel

/-- A row names only species. -/
theorem decay_lt : (List.range 94).all
    (fun i => (decayRow i).all (fun j => decide (j < 94))) = true := by
  decide +kernel

theorem decayRow_lt {i j : Nat} (hi : i < 94) (hj : j ∈ decayRow i) : j < 94 := by
  have h := List.all_eq_true.mp decay_lt i (List.mem_range.mpr hi)
  exact of_decide_eq_true (List.all_eq_true.mp h j hj)

theorem look_species {i : Nat} (hi : i < 94) :
    look (species i) = ((decayRow i).map species).flatten ∧ Chain ((decayRow i).map species) := by
  have h := List.all_eq_true.mp decay_ok i (List.mem_range.mpr hi)
  have e : atoms (look (species i)) = (decayRow i).map species := by simpa using h
  obtain ⟨hf, hc⟩ := atoms_ok (look (species i))
  rw [e] at hf hc
  exact ⟨hf.symm, hc⟩

/-- A species' length a day later is the sum of the lengths of what it falls into. -/
theorem len_succ_species {i : Nat} (hi : i < 94) (n : Nat) :
    len (n + 1) (species i) = ((decayRow i).map (fun j => len n (species j))).sum := by
  obtain ⟨hf, hc⟩ := look_species hi
  unfold len
  rw [day_succ, ← day_look, hf, chain_split _ hc n, List.length_flatten, List.map_map,
    List.map_map]
  rfl

/-! ### The lengths, from the table alone -/

/-- `sumK f js = f j₁ + f j₂ + ⋯`, written with a recursor for Lean's kernel. -/
noncomputable def sumK (f : Nat → Nat) (js : List Nat) : Nat :=
  List.rec 0 (fun j _ ih => Nat.add (f j) ih) js

theorem sumK_eq (f : Nat → Nat) (js : List Nat) : sumK f js = (js.map f).sum := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    show Nat.add (f j) (sumK f js) = _
    rw [ih, List.map_cons, List.sum_cons]; rfl

/-- `slen n i`: the length of species `i`, `n` days on, worked out from the decay
table. Day 0 is the species itself; each day after, add up the row. It is written
with a recursor so that Lean's kernel can run it for hundreds of days. -/
noncomputable def slen (n : Nat) : Nat → Nat :=
  Nat.rec (fun i => (species i).length) (fun _ prev i => sumK prev (decayRow i)) n

theorem slen_zero (i : Nat) : slen 0 i = (species i).length := rfl

theorem slen_succ (n i : Nat) : slen (n + 1) i = ((decayRow i).map (slen n)).sum := by
  show sumK (slen n) (decayRow i) = _
  exact sumK_eq _ _

/-- The table gives the true lengths. -/
theorem len_species : ∀ n i, i < 94 → len n (species i) = slen n i := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    rw [len_succ_species hi n, slen_succ]
    congr 1
    apply List.map_congr_left
    intro j hj
    exact ih j (decayRow_lt hi hj)

/-! ### From elements to species -/

theorem elems4_length : elems4.length = 94 := by decide +kernel

theorem mem_getD {α : Type} (l : List α) (d : α) {x : α} (h : x ∈ l) :
    ∃ i, i < l.length ∧ l.getD i d = x := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨i, hi, e⟩ := ih h
      exact ⟨i + 1, by simpa using hi, by simpa using e⟩

theorem species_3 : species 3 = [2,2] := by decide +kernel
theorem species_92 : species 92 = Pu 4 := by decide +kernel
theorem species_93 : species 93 = Np 4 := by decide +kernel

/-- Every element has, day by day, the lengths of one of the ninety-four species: its
own if it is one of the 92, plutonium's or neptunium's if it is transuranic. Only
hydrogen has the number 3. -/
theorem element_len {e : List Nat} (h : Element e) :
    ∃ i, i < 94 ∧ (i = 3 → e = [2,2]) ∧ ∀ n, len n e = slen n i := by
  rcases h with he | ⟨m, hm, rfl | rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_getD elems4 [] (List.mem_append_left _ he : e ∈ elems4)
    rw [elems4_length] at hi
    refine ⟨i, hi, ?_, fun n => len_species n i hi⟩
    intro h3; subst h3; exact species_3
  · refine ⟨92, by decide, fun h => absurd h (by decide), fun n => ?_⟩
    have e : len n (Pu m) = len n (species 92) := by
      rw [species_92]
      show (day n (Pu m)).length = (day n (Pu 4)).length
      rw [← Pu_sub m, day_sub m n (Pu 4) hm (elems4_D4 Pu4_mem), List.length_map]
    rw [e]; exact len_species n 92 (by decide)
  · refine ⟨93, by decide, fun h => absurd h (by decide), fun n => ?_⟩
    have e : len n (Np m) = len n (species 93) := by
      rw [species_93]
      show (day n (Np m)).length = (day n (Np 4)).length
      rw [← Np_sub m, day_sub m n (Np 4) hm (elems4_D4 Np4_mem), List.length_map]
    rw [e]; exact len_species n 93 (by decide)

/-! ### From strings to elements -/

/-- The lengths of a list of strings, `m` days on, added up. -/
def tot (es : List (List Nat)) (m : Nat) : Nat := (es.map (len m)).sum

theorem tot_nil (m : Nat) : tot [] m = 0 := rfl

theorem tot_cons (e : List Nat) (es : List (List Nat)) (m : Nat) :
    tot (e :: es) m = len m e + tot es m := by
  simp [tot]

/-- From day 24 on a string is a list of elements, and for ever after its length is
the sum of theirs. -/
theorem len_elements (u : List Nat) (n : Nat) (hn : 24 ≤ n) :
    ∃ es : List (List Nat), day n u = es.flatten ∧ (∀ e ∈ es, Element e) ∧
      ∀ m, len (m + n) u = tot es m := by
  obtain ⟨es, E, F, D⟩ := every_string u n hn
  refine ⟨es, E, F, fun m => ?_⟩
  unfold len tot
  rw [day_add, D m, List.length_flatten, List.map_map]
  rfl

end LookAndSay
