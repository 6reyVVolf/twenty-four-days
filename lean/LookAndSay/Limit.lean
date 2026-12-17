/-
Limit.lean: the growth of every string has a limit.

`Constant.lean` pins the factor by which a string grows to as many places as one
checks. This file proves that it can be pinned to any precision whatever: for every
positive `k` there are a day and a fraction `P/Q` such that from that day on every string but
the empty one and 22 grows, each day, by a factor between `P/Q` and `P/Q + 1/k`.
That is what it means for the factor to converge, said in whole numbers.

The argument. Call hydrogen-free species `i`'s factor on day `n` its length on day
`n + 1` over its length on day `n`, and suppose all these factors lie between `lo` and
`hi`. Look at one species, the pivot (holmium, number 24). Its factor lies in the lower
half of the bracket or in the upper half. Every species falls, sixteen days on, into a
list of species with the pivot among them, and a sum takes a share of each part's
factor. So sixteen days later no species' factor can sit at the far end of the
bracket: the bracket can be cut down at that end by a fixed fraction of its width.
The fraction is tiny, for it depends on how small the pivot's share can be, but it
is the same at every stage; so the width goes to nothing.
-/
import LookAndSay.Growth

namespace LookAndSay

/-! ### Paths down the decay table -/

noncomputable def someK (f : Nat → Bool) (js : List Nat) : Bool :=
  List.rec false (fun j _ ih => f j || ih) js

theorem someK_true {f : Nat → Bool} {js : List Nat} (h : someK f js = true) :
    ∃ k, k ∈ js ∧ f k = true := by
  induction js with
  | nil => cases h
  | cons j js ih =>
    have h' : (f j || someK f js) = true := h
    rcases Bool.or_eq_true _ _ ▸ h' with h1 | h1
    · exact ⟨j, List.mem_cons_self .., h1⟩
    · obtain ⟨k, hk, hf⟩ := ih h1
      exact ⟨k, List.mem_cons_of_mem _ hk, hf⟩

/-- `path j t i`: some chain of `t` steps down the decay table leads from species `i`
to species `j`. Written with a recursor for Lean's kernel. -/
noncomputable def path (j t : Nat) : Nat → Bool :=
  Nat.rec (fun i => Nat.beq i j) (fun _ prev i => someK prev (decayRow i)) t

theorem path_zero (j i : Nat) : path j 0 i = Nat.beq i j := rfl

theorem path_succ (j t i : Nat) : path j (t + 1) i = someK (path j t) (decayRow i) := rfl

theorem decayRow_3 : decayRow 3 = [3] := by decide +kernel

/-- From hydrogen every path leads to hydrogen. -/
theorem path_from_3 (j : Nat) : ∀ t, path j t 3 = true → j = 3 := by
  intro t
  induction t with
  | zero =>
    intro h
    rw [path_zero] at h
    exact (Nat.eq_of_beq_eq_true h).symm
  | succ t ih =>
    intro h
    rw [path_succ, decayRow_3] at h
    obtain ⟨k, hk, hf⟩ := someK_true h
    simp at hk
    subst hk
    exact ih hf

theorem mem_le_sum (f : Nat → Nat) {js : List Nat} {k : Nat} (h : k ∈ js) :
    f k ≤ (js.map f).sum := by
  induction js with
  | nil => cases h
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Along a path a species is at least as long as what the path leads to was. -/
theorem slen_path (j : Nat) : ∀ t i n, path j t i = true → slen n j ≤ slen (n + t) i := by
  intro t
  induction t with
  | zero =>
    intro i n h
    rw [path_zero] at h
    rw [Nat.eq_of_beq_eq_true h]
    exact Nat.le_refl _
  | succ t ih =>
    intro i n h
    rw [path_succ] at h
    obtain ⟨k, hk, hf⟩ := someK_true h
    have h1 := ih k n hf
    have h2 : slen (n + t) k ≤ slen (n + t + 1) i := by
      rw [slen_succ]; exact mem_le_sum _ hk
    exact Nat.le_trans h1 h2

/-- Every species but hydrogen leads to the pivot, number 24, in exactly sixteen days. -/
theorem to_pivot : (List.range 94).all (fun i => i == 3 || path 24 16 i) = true := by
  decide +kernel

/-- The pivot leads to each of the 92 in exactly forty days. -/
theorem from_pivot : (List.range 92).all (fun j => path j 40 24) = true := by
  decide +kernel

/-! ### Plutonium and neptunium are as long as lithium and helium -/

theorem decayRow_92 : decayRow 92 = [93] := by decide +kernel
theorem decayRow_93 : decayRow 93 = [11, 2, 3, 1, 92] := by decide +kernel
theorem decayRow_81 : decayRow 81 = [86] := by decide +kernel
theorem decayRow_86 : decayRow 86 = [11, 2, 3, 1, 81] := by decide +kernel

/-- Species 81 is lithium and 86 is helium: plutonium and neptunium with 2 at the end.
Day by day they are as long as plutonium and neptunium with 4 there. -/
theorem slen_isotopes : ∀ n, slen n 92 = slen n 81 ∧ slen n 93 = slen n 86 := by
  intro n
  induction n with
  | zero => exact ⟨by decide +kernel, by decide +kernel⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [slen_succ, slen_succ, decayRow_92, decayRow_81]; simp [h2]
    · rw [slen_succ, slen_succ, decayRow_93, decayRow_86]; simp [h1]

/-! ### Rough bounds: no species outruns the pivot by more than a fixed factor -/

/-- All ninety-four lengths on day `m`, added up. -/
noncomputable def total (m : Nat) : Nat := ((List.range 94).map (slen m)).sum

theorem slen_le_total {i : Nat} (hi : i < 94) (m : Nat) : slen m i ≤ total m :=
  mem_le_sum _ (List.mem_range.mpr hi)

theorem sum_le_bound (f : Nat → Nat) (B : Nat) (js : List Nat) (h : ∀ j ∈ js, f j ≤ B) :
    (js.map f).sum ≤ js.length * B := by
  induction js with
  | nil => simp
  | cons j js ih =>
    have h1 := h j (List.mem_cons_self ..)
    have h2 := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- No species falls into more than six. -/
theorem rows_short : (List.range 94).all (fun i => decide ((decayRow i).length ≤ 6)) = true := by
  decide +kernel

theorem slen_succ_le {i : Nat} (hi : i < 94) (m : Nat) : slen (m + 1) i ≤ 6 * total m := by
  rw [slen_succ]
  have hl : (decayRow i).length ≤ 6 :=
    of_decide_eq_true (List.all_eq_true.mp rows_short i (List.mem_range.mpr hi))
  have h := sum_le_bound (slen m) (total m) (decayRow i)
    (fun j hj => slen_le_total (decayRow_lt hi hj) m)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ hl)

theorem total_succ_le (m : Nat) : total (m + 1) ≤ 564 * total m := by
  have h := sum_le_bound (slen (m + 1)) (6 * total m) (List.range 94)
    (fun j hj => slen_succ_le (List.mem_range.mp hj) m)
  rw [List.length_range] at h
  have e : total (m + 1) = ((List.range 94).map (slen (m + 1))).sum := rfl
  omega

theorem total_add_le (m : Nat) : ∀ t, total (m + t) ≤ 564 ^ t * total m := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : total (m + (t + 1)) ≤ 564 * total (m + t) := total_succ_le (m + t)
    have h2 : 564 * total (m + t) ≤ 564 * (564 ^ t * total m) := Nat.mul_le_mul_left _ ih
    have e : 564 * (564 ^ t * total m) = 564 ^ (t + 1) * total m := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm 564]
    omega

/-- Forty days on, the pivot is at least as long as any species was. -/
theorem le_pivot {j : Nat} (hj : j < 94) (n : Nat) : slen n j ≤ slen (n + 40) 24 := by
  by_cases h92 : j < 92
  · exact slen_path j 40 24 n (List.all_eq_true.mp from_pivot j (List.mem_range.mpr h92))
  · have hh : j = 92 ∨ j = 93 := by omega
    rcases hh with rfl | rfl
    · rw [(slen_isotopes n).1]
      exact slen_path 81 40 24 n (List.all_eq_true.mp from_pivot 81 (List.mem_range.mpr (by decide)))
    · rw [(slen_isotopes n).2]
      exact slen_path 86 40 24 n (List.all_eq_true.mp from_pivot 86 (List.mem_range.mpr (by decide)))

/-- The fixed factor. It is very large and it does not matter how large. -/
def factK : Nat := 94 * 564 ^ 56

theorem factK_pos : 1 ≤ factK := by decide +kernel

/-- Sixteen days after day `n + 40`, no species is more than `factK` times as long as the
pivot was on day `n + 40`. -/
theorem le_K_pivot {i : Nat} (hi : i < 94) (n : Nat) :
    slen (n + 40 + 16) i ≤ factK * slen (n + 40) 24 := by
  have h1 : slen (n + 40 + 16) i ≤ total (n + 56) := slen_le_total hi (n + 56)
  have h2 : total (n + 56) ≤ 564 ^ 56 * total n := total_add_le n 56
  have h3 : total n ≤ 94 * slen (n + 40) 24 := by
    have h := sum_le_bound (slen n) (slen (n + 40) 24) (List.range 94)
      (fun j hj => le_pivot (List.mem_range.mp hj) n)
    rw [List.length_range] at h
    exact h
  have h4 : 564 ^ 56 * total n ≤ 564 ^ 56 * (94 * slen (n + 40) 24) := Nat.mul_le_mul_left _ h3
  have e : 564 ^ 56 * (94 * slen (n + 40) 24) = factK * slen (n + 40) 24 := by
    unfold factK; rw [← Nat.mul_assoc, Nat.mul_comm (564 ^ 56) 94]
  omega

/-- One less than four times `factK`. -/
def factC : Nat := 4 * factK - 1

theorem factC_spec : 4 * factK = factC + 1 := by decide +kernel

theorem factC_pos : 1 ≤ factC := by decide +kernel

theorem le_C_pivot {i : Nat} (hi : i < 94) (n : Nat) :
    4 * slen (n + 40 + 16) i ≤ (factC + 1) * slen (n + 40) 24 := by
  have h := le_K_pivot hi n
  have e : 4 * (factK * slen (n + 40) 24) = (factC + 1) * slen (n + 40) 24 := by
    rw [← Nat.mul_assoc, factC_spec]
  omega

/-! ### A bracket, and how it narrows -/

/-- `Br Q d W n`: on day `n` every species but hydrogen grows by a factor between
`(Q + d)/Q` and `(Q + d + W)/Q`. The bracket is `W/Q` wide. -/
def Br (Q d W n : Nat) : Prop := Inv Q d Q (Q + d + W) n

theorem br_forever {Q d W N : Nat} (h : Br Q d W N) : ∀ n, N ≤ n → Br Q d W n :=
  inv_forever (by omega) h

/-- Within a bracket above 1, a species gets longer every day. -/
theorem br_grows {Q d W n i : Nat} (h : Br Q d W n) (hd : 1 ≤ d) (hi : i < 94) (h3 : i ≠ 3) :
    slen n i + 1 ≤ slen (n + 1) i := by
  have h1 := (h i hi h3).1
  rcases Nat.lt_or_ge (slen n i) (slen (n + 1) i) with hlt | hge
  · exact hlt
  · have a1 := Nat.mul_le_mul_left Q hge
    have a2 : Q * slen n i ≤ (Q + d) * slen n i := Nat.mul_le_mul_right _ (by omega)
    omega

theorem br_large {Q d W N i : Nat} (h : Br Q d W N) (hd : 1 ≤ d) (hi : i < 94) (h3 : i ≠ 3) :
    ∀ m, m ≤ slen (N + m) i := by
  intro m
  induction m with
  | zero => omega
  | succ m ih =>
    have g := br_grows (br_forever h (N + m) (by omega)) hd hi h3
    have e : N + (m + 1) = N + m + 1 := rfl
    rw [e]
    omega

theorem cntH_append (s t : List Nat) : cntH (s ++ t) = cntH s + cntH t := by
  induction s with
  | nil => simp [cntH]
  | cons j s ih => simp only [List.cons_append, cntH, ih]; omega

theorem cntN_append (s t : List Nat) : cntN (s ++ t) = cntN s + cntN t := by
  induction s with
  | nil => simp [cntN]
  | cons j s ih => simp only [List.cons_append, cntN, ih]; omega

/-- A row with one species that is not hydrogen taken out. -/
theorem rest_ok {i k : Nat} (hi : i < 94) (h3 : i ≠ 3) (hk3 : k ≠ 3) {s t : List Nat}
    (e : decayRow i = s ++ k :: t) : cntH (s ++ t) ≤ 2 * cntN (s ++ t) := by
  have R := row_ok hi h3
  rw [e, cntH_append, cntN_append] at R
  simp only [cntH, cntN, hk3, ↓reduceIte] at R
  rw [cntH_append, cntN_append]
  omega

theorem split_sum (f : Nat → Nat) (s t : List Nat) (k : Nat) :
    ((s ++ k :: t).map f).sum = f k + ((s ++ t).map f).sum := by
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

/-- How far a species sits above the lower end of the bracket: at least as far, a day
later, as anything it falls into did. (Written without subtraction.) -/
theorem step_L {Q d W m i k : Nat} (h : Br Q d W m) (hi : i < 94) (h3 : i ≠ 3)
    (hk : k ∈ decayRow i) (hk3 : k ≠ 3) :
    (Q + d) * slen (m + 1) i + Q * slen (m + 1) k ≤ Q * slen (m + 1 + 1) i + (Q + d) * slen m k := by
  obtain ⟨s, t, e⟩ := List.append_of_mem hk
  have R := rest_ok hi h3 hk3 e
  have hmem : ∀ j, j ∈ s ++ t → j ∈ decayRow i := by
    intro j hj
    rw [e]
    rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ hj
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  have L := row_lower Q d (slen m) (slen (m + 1)) (s ++ t) (slen_3 m) (slen_3 (m + 1))
    (fun j hj hj3 => (h j (decayRow_lt hi (hmem j hj)) hj3).1)
  have Cc : 2 * d * cntH (s ++ t) ≤ 4 * d * cntN (s ++ t) := by
    have := Nat.mul_le_mul_left (2 * d) R
    grind
  rw [slen_succ (m + 1) i, slen_succ m i, e, split_sum, split_sum]
  grind

/-- The same for the upper end. -/
theorem step_U {Q d W m i k : Nat} (h : Br Q d W m) (hi : i < 94)
    (hk : k ∈ decayRow i) :
    Q * slen (m + 1 + 1) i + (Q + d + W) * slen m k ≤
      (Q + d + W) * slen (m + 1) i + Q * slen (m + 1) k := by
  obtain ⟨s, t, e⟩ := List.append_of_mem hk
  have hmem : ∀ j, j ∈ s ++ t → j ∈ decayRow i := by
    intro j hj
    rw [e]
    rcases List.mem_append.mp hj with hj | hj
    · exact List.mem_append_left _ hj
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hj)
  have U := row_upper Q (Q + d + W) (slen m) (slen (m + 1)) (s ++ t) (by omega)
    (slen_3 m) (slen_3 (m + 1))
    (fun j hj hj3 => (h j (decayRow_lt hi (hmem j hj)) hj3).2)
  rw [slen_succ (m + 1) i, slen_succ m i, e, split_sum, split_sum]
  grind

/-- Along a path to the pivot: a species sits at least as far above the lower end as
the pivot did when the path set out. -/
theorem path_L {Q d W n : Nat} (h : Br Q d W n) :
    ∀ t i, i < 94 → i ≠ 3 → path 24 t i = true →
      (Q + d) * slen (n + t) i + Q * slen (n + 1) 24 ≤
        Q * slen (n + t + 1) i + (Q + d) * slen n 24 := by
  intro t
  induction t with
  | zero =>
    intro i _ _ hp
    rw [path_zero] at hp
    rw [Nat.eq_of_beq_eq_true hp]
    show (Q + d) * slen n 24 + Q * slen (n + 1) 24 ≤ Q * slen (n + 1) 24 + (Q + d) * slen n 24
    omega
  | succ t ih =>
    intro i hi h3 hp
    rw [path_succ] at hp
    obtain ⟨k, hk, hf⟩ := someK_true hp
    have hk3 : k ≠ 3 := by
      intro e
      subst e
      exact absurd (path_from_3 24 t hf) (by decide)
    have s1 := step_L (br_forever h (n + t) (by omega)) hi h3 hk hk3
    have s2 := ih k (decayRow_lt hi hk) hk3 hf
    show (Q + d) * slen (n + t + 1) i + Q * slen (n + 1) 24 ≤
      Q * slen (n + t + 1 + 1) i + (Q + d) * slen n 24
    omega

/-- And at least as far below the upper end. -/
theorem path_U {Q d W n : Nat} (h : Br Q d W n) :
    ∀ t i, i < 94 → i ≠ 3 → path 24 t i = true →
      Q * slen (n + t + 1) i + (Q + d + W) * slen n 24 ≤
        (Q + d + W) * slen (n + t) i + Q * slen (n + 1) 24 := by
  intro t
  induction t with
  | zero =>
    intro i _ _ hp
    rw [path_zero] at hp
    rw [Nat.eq_of_beq_eq_true hp]
    show Q * slen (n + 1) 24 + (Q + d + W) * slen n 24 ≤
      (Q + d + W) * slen n 24 + Q * slen (n + 1) 24
    omega
  | succ t ih =>
    intro i hi h3 hp
    rw [path_succ] at hp
    obtain ⟨k, hk, hf⟩ := someK_true hp
    have hk3 : k ≠ 3 := by
      intro e
      subst e
      exact absurd (path_from_3 24 t hf) (by decide)
    have s1 := step_U (br_forever h (n + t) (by omega)) hi hk
    have s2 := ih k (decayRow_lt hi hk) hk3 hf
    show Q * slen (n + t + 1 + 1) i + (Q + d + W) * slen n 24 ≤
      (Q + d + W) * slen (n + t + 1) i + Q * slen (n + 1) 24
    omega

/-! ### One stage -/

/-- The arithmetic of a stage when the pivot is in the upper half: the lower end rises.
`b`, `b'` are the pivot's lengths on the day and the next; `x`, `x'` are any
species' lengths sixteen days later and the day after that. -/
theorem stage_lower (c Q d W b b' x x' : Nat) (hW : 1 ≤ W)
    (hL : (2 * Q + 2 * d + W) * b + 4 * d ≤ 2 * (Q * b'))
    (pl : (Q + d) * x + Q * b' ≤ Q * x' + (Q + d) * b)
    (xK : 4 * x ≤ (c + 1) * b) (xb : 2 * (c + 1) * d + 4 ≤ x) :
    ((c + 1) * Q + ((c + 1) * d + W)) * x + 4 * ((c + 1) * d + W) ≤ (c + 1) * Q * x' := by
  have A : 2 * ((Q + d) * x) + W * b + 4 * d ≤ 2 * (Q * x') := by grind
  have A2 := Nat.mul_le_mul_left (c + 1) A
  have B := Nat.mul_le_mul_left W xK
  have Cc := Nat.mul_le_mul_left W xb
  have D : 2 * (c + 1) * d ≤ W * (2 * (c + 1) * d) := Nat.le_mul_of_pos_left _ hW
  grind

/-- The arithmetic of a stage when the pivot is in the lower half: the upper end falls. -/
theorem stage_upper (c Q d W b b' x x' : Nat) (hW : 1 ≤ W)
    (hU : 2 * (Q * b') ≤ (2 * Q + 2 * d + W) * b + 4 * d)
    (pu : Q * x' + (Q + d + W) * b ≤ (Q + d + W) * x + Q * b')
    (xK : 4 * x ≤ (c + 1) * b) (xb : 2 * (c + 1) * d + 4 ≤ x) :
    (c + 1) * Q * x' ≤ ((c + 1) * Q + (c + 1) * d + c * W) * x := by
  have A : 2 * (Q * x') + W * b ≤ 2 * ((Q + d + W) * x) + 4 * d := by grind
  have A2 := Nat.mul_le_mul_left (c + 1) A
  have B := Nat.mul_le_mul_left W xK
  have Cc := Nat.mul_le_mul_left W xb
  have D : 2 * (c + 1) * d ≤ W * (2 * (c + 1) * d) := Nat.le_mul_of_pos_left _ hW
  grind

/-- **One stage.** A bracket that holds from some day on can be replaced by one
narrower by the factor `factC/(factC + 1)` that holds from some later day on. -/
theorem stage {Q d W N : Nat} (h : Br Q d W N) (hd : 1 ≤ d) (hW : 1 ≤ W) :
    ∃ d₂ N₂, Br ((factC + 1) * Q) d₂ (factC * W) N₂ ∧ 1 ≤ d₂ := by
  have hB : Br Q d W (N + (2 * (factC + 1) * d + 4) + 40) := br_forever h _ (by omega)
  have hp := hB 24 (by decide) (by decide)
  have big : ∀ i, i < 94 → i ≠ 3 →
      2 * (factC + 1) * d + 4 ≤ slen (N + (2 * (factC + 1) * d + 4) + 40 + 16) i := by
    intro i hi h3
    have g := br_large h hd hi h3 (2 * (factC + 1) * d + 4 + 40 + 16)
    have e : N + (2 * (factC + 1) * d + 4 + 40 + 16) = N + (2 * (factC + 1) * d + 4) + 40 + 16 := by omega
    rw [e] at g
    omega
  rcases Nat.le_total ((2 * Q + 2 * d + W) * slen (N + (2 * (factC + 1) * d + 4) + 40) 24 + 4 * d)
      (2 * (Q * slen (N + (2 * (factC + 1) * d + 4) + 40 + 1) 24)) with hL | hU
  · refine ⟨(factC + 1) * d + W, N + (2 * (factC + 1) * d + 4) + 40 + 16, ?_, by omega⟩
    intro i hi h3
    have xK := le_C_pivot hi (N + (2 * (factC + 1) * d + 4))
    have pl := path_L hB 16 i hi h3 (by
      have := List.all_eq_true.mp to_pivot i (List.mem_range.mpr hi)
      simpa [h3] using this)
    have iv := br_forever h (N + (2 * (factC + 1) * d + 4) + 40 + 16) (by omega) i hi h3
    refine ⟨stage_lower factC Q d W _ _ _ _ hW hL pl xK (big i hi h3), ?_⟩
    have := Nat.mul_le_mul_left (factC + 1) iv.2
    grind
  · refine ⟨(factC + 1) * d, N + (2 * (factC + 1) * d + 4) + 40 + 16, ?_, Nat.mul_pos (by omega) hd⟩
    intro i hi h3
    have xK := le_C_pivot hi (N + (2 * (factC + 1) * d + 4))
    have pu := path_U hB 16 i hi h3 (by
      have := List.all_eq_true.mp to_pivot i (List.mem_range.mpr hi)
      simpa [h3] using this)
    have iv := br_forever h (N + (2 * (factC + 1) * d + 4) + 40 + 16) (by omega) i hi h3
    refine ⟨?_, ?_⟩
    · have := Nat.mul_le_mul_left (factC + 1) iv.1
      grind
    · have := stage_upper factC Q d W _ _ _ _ hW hU pu xK (big i hi h3)
      grind

/-! ### Stage after stage -/

theorem stages {Q d W N : Nat} (h : Br Q d W N) (hd : 1 ≤ d) (hW : 1 ≤ W) :
    ∀ s, ∃ d' N', Br ((factC + 1) ^ s * Q) d' (factC ^ s * W) N' ∧ 1 ≤ d' := by
  intro s
  induction s with
  | zero => exact ⟨d, N, by simpa using h, hd⟩
  | succ s ih =>
    obtain ⟨d', N', hb, hd'⟩ := ih
    have hW' : 1 ≤ factC ^ s * W := Nat.mul_pos (Nat.pow_pos factC_pos) hW
    obtain ⟨d₂, N₂, hb₂, hd₂⟩ := stage hb hd' hW'
    refine ⟨d₂, N₂, ?_, hd₂⟩
    have e1 : (factC + 1) * ((factC + 1) ^ s * Q) = (factC + 1) ^ (s + 1) * Q := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (factC + 1)]
    have e2 : factC * (factC ^ s * W) = factC ^ (s + 1) * W := by
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm factC]
    rw [e1, e2] at hb₂
    exact hb₂

/-- `(1 + 1/c)^s ≥ 1 + s/c`, in whole numbers. -/
theorem bernoulli (c : Nat) : ∀ s, c ^ s * (c + s) ≤ (c + 1) ^ s * c := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := Nat.mul_le_mul_left (c + 1) ih
    rw [Nat.pow_succ, Nat.pow_succ]
    grind

/-- After `k · factC` stages the bracket is narrower than `1/k`. -/
theorem narrow (k : Nat) : k * factC ^ (k * factC) ≤ (factC + 1) ^ (k * factC) := by
  have h := bernoulli factC (k * factC)
  have e : factC ^ (k * factC) * (factC + k * factC) = (factC ^ (k * factC) * (1 + k)) * factC := by grind
  rw [e] at h
  have h2 := Nat.le_of_mul_le_mul_right h factC_pos
  have h3 : k * factC ^ (k * factC) ≤ factC ^ (k * factC) * (1 + k) := by grind
  exact Nat.le_trans h3 h2

/-- **The growth of every string has a limit.** For every positive `k` there are a day `N` and
a fraction `P/Q` such that, for every finite string of natural numbers but the empty
one and 22, and every day `n` from `N` on, the string on day `n + 1` is at least `P/Q`
times and at most `P/Q + 1/k` times as long as on day `n`. (The type lets `k` be 0; then
the second inequality says nothing.) -/
theorem growth_limit (k : Nat) : ∃ N Q P : Nat, 0 < Q ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
      P * len n u ≤ Q * len (n + 1) u ∧ k * (Q * len (n + 1) u) ≤ (k * P + Q) * len n u := by
  have base : Br 1000 303 1 55 := inv_of_check (by decide +kernel)
  obtain ⟨d, N, hb, _⟩ := stages base (by decide) (by decide) (k * factC)
  refine ⟨N + 24, (factC + 1) ^ (k * factC) * 1000, (factC + 1) ^ (k * factC) * 1000 + d,
    Nat.mul_pos (Nat.pow_pos (by omega)) (by decide), ?_⟩
  intro u hu h22 n hn
  have g := growth_of_inv (by omega) hb u hu h22 n hn
  refine ⟨g.1, ?_⟩
  have kW : k * (factC ^ (k * factC) * 1) ≤ (factC + 1) ^ (k * factC) * 1000 := by
    have := narrow k
    rw [Nat.mul_one]
    omega
  have g2 := Nat.mul_le_mul_left k g.2
  have g3 := Nat.mul_le_mul_right (len n u) kW
  grind

end LookAndSay
