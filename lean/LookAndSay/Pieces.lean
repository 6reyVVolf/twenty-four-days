/-
Pieces.lean: the pieces of a two-day-old string, and writing another number for 4.

Cut the runs of a two-day-old string after each digit that is not 1, 2 or 3. Which
number other than 1, 2 and 3 ends a piece makes no difference to the rule, so the
search writes 4 for it.
-/
import LookAndSay.Grammar

namespace LookAndSay

/-! ### Pieces -/

/-- The seeds of the search: runs that obey the grammar, with digits 1, 2 and 3,
and at the very end perhaps one run whose digit is 4. -/
def accW (p dp : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (c, d) :: rs =>
    okc p c && cond (d.beq 4) rs.isEmpty (small d && !(d.beq dp) && accW (nxt p c) d rs)

@[simp] theorem accW_nil (p dp : Nat) : accW p dp [] = true := rfl
theorem accW_cons (p dp c d : Nat) (rs : List (Nat × Nat)) :
    accW p dp ((c, d) :: rs) =
      (okc p c && cond (d.beq 4) rs.isEmpty (small d && !(d.beq dp) && accW (nxt p c) d rs)) :=
  rfl

theorem small_4 {d : Nat} (h : small d = true) : d ≠ 4 := by
  have := (small_dig d).mp h
  unfold Dig at this; omega

theorem accW_acc (rs : List (Nat × Nat)) : ∀ p dp, accW p dp rs = true → acc p dp rs = true := by
  induction rs with
  | nil => intro p dp _; rfl
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro p dp h
    rw [accW_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    rw [acc_cons, h1]
    by_cases hd : d = 4
    · subst hd
      simp at h
      subst h
      simp [dif, small]
    · have hd' : d.beq 4 = false := by simpa using hd
      rw [hd'] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨⟨_, h2⟩, h3⟩ := h
      have hdif : dif d dp = true := by simp [dif, h2]
      rw [hdif, ih _ _ h3]; rfl

theorem accW_0 (rs : List (Nat × Nat)) (p dp : Nat) (h : accW p dp rs = true) :
    accW p 0 rs = true := by
  cases rs with
  | nil => rfl
  | cons r rs =>
    obtain ⟨c, d⟩ := r
    rw [accW_cons] at h ⊢
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    rw [h1]
    by_cases hd : d = 4
    · subst hd; simpa using h
    · have hd' : d.beq 4 = false := by simpa using hd
      rw [hd'] at h ⊢
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨⟨h2, _⟩, h3⟩ := h
      have h0 : d ≠ 0 := by
        have := (small_dig d).mp h2
        unfold Dig at this; omega
      simp [h2, h3, h0]

def smalls (w : List (Nat × Nat)) : Prop := ∀ r ∈ w, small r.2 = true

theorem small_split (rs : List (Nat × Nat)) :
    smalls rs ∨ ∃ w c M rest, rs = w ++ (c, M) :: rest ∧ smalls w ∧ small M = false := by
  induction rs with
  | nil => exact Or.inl (by intro r hr; simp at hr)
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    cases sd : small d with
    | true =>
      rcases ih with h | ⟨w, c', M, rest, e, hw, hM⟩
      · left
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sd
        · exact h r hr
      · right
        refine ⟨(c, d) :: w, c', M, rest, by rw [e]; rfl, ?_, hM⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact sd
        · exact hw r hr
    | false =>
      exact Or.inr ⟨[], c, d, rs, rfl, by intro r hr; simp at hr, sd⟩

theorem acc_small (rs : List (Nat × Nat)) : ∀ p dp, smalls rs → acc p dp rs = true →
    accW p dp rs = true := by
  induction rs with
  | nil => intro p dp _ _; rfl
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro p dp hs h
    have hd : small d = true := hs (c, d) (by simp)
    have hs' : smalls rs := fun r hr => hs r (by simp [hr])
    rw [acc_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hd4 : d.beq 4 = false := by simpa using small_4 hd
    have h2' : (!(d.beq dp)) = true := by simpa [dif, hd] using h2
    rw [accW_cons, h1, hd4, hd, h2', ih _ _ hs' h3]
    rfl

/-- `sub M`: write `M` for 4. -/
def sub (M x : Nat) : Nat := if x = 4 then M else x

theorem sub_dig (M : Nat) {c : Nat} (h : Dig c) : sub M c = c := by
  unfold Dig at h; unfold sub
  have : c ≠ 4 := by omega
  simp [this]

/-- The first piece of runs that obey the grammar: up to the first digit `M` that is
not 1, 2 or 3. With 4 for `M` it is a seed of the search, and what follows it
obeys the grammar again. -/
theorem acc_piece (w : List (Nat × Nat)) : ∀ p dp c M rest, (p = 0 ∨ p = 1) → smalls w →
    small M = false → acc p dp (w ++ (c, M) :: rest) = true →
    accW p dp (w ++ [(c, 4)]) = true ∧
    (flat (w ++ [(c, 4)])).map (sub M) = flat (w ++ [(c, M)]) ∧
    Dig c ∧
    ∃ p', (p' = 0 ∨ p' = 1) ∧ acc p' M rest = true := by
  induction w with
  | nil =>
    intro p dp c M rest hp _ _ h
    rw [List.nil_append, acc_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, _⟩, h3⟩ := h
    have dc := okc_dig h1
    refine ⟨by simp [accW_cons, h1], ?_, dc, nxt p c, nxt_01 p c hp, h3⟩
    have h4 : c ≠ 4 := by unfold Dig at dc; omega
    simp [sub, h4]
  | cons r w ih =>
    obtain ⟨c1, d1⟩ := r
    intro p dp c M rest hp hs hM h
    have hd : small d1 = true := hs (c1, d1) (by simp)
    have hs' : smalls w := fun r hr => hs r (by simp [hr])
    rw [List.cons_append, acc_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨a, b, dc, c'⟩ := ih (nxt p c1) d1 c M rest (nxt_01 p c1 hp) hs' hM h3
    refine ⟨?_, ?_, dc, c'⟩
    · have hd4 : d1.beq 4 = false := by simpa using small_4 hd
      have h2' : (!(d1.beq dp)) = true := by simpa [dif, hd] using h2
      rw [List.cons_append, accW_cons, h1, hd4, hd, h2', a]
      rfl
    · rw [List.cons_append, flat_cons, List.cons_append, flat_cons, List.map_cons, List.map_cons, b,
        sub_dig M (okc_dig h1), sub_dig M ((small_dig d1).mp hd)]

/-! ### Writing another number for 4 -/

def D4d (x : Nat) : Prop := x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4

/-- Strings of 1s, 2s, 3s and 4s in which no digit comes four times running. -/
def D4 (s : List Nat) : Prop := (∀ x ∈ s, D4d x) ∧ norun4 0 0 s = true

theorem sub_inj {M x y : Nat} (hM : ¬ Dig M) (hx : D4d x) (hy : D4d y)
    (h : sub M x = sub M y) : x = y := by
  unfold Dig at hM; unfold D4d at hx hy; unfold sub at h
  by_cases h1 : x = 4 <;> by_cases h2 : y = 4 <;> simp [h1, h2] at h <;> omega

theorem sub_le (M : Nat) {c : Nat} (h : c ≤ 3) : sub M c = c := by
  unfold sub
  have : c ≠ 4 := by omega
  simp [this]

theorem say_sub (M : Nat) (s : List Nat) : ∀ c d, ¬ Dig M → c ≤ 3 → D4d d →
    (∀ x ∈ s, D4d x) → norun4 d c s = true →
    say c (sub M d) (s.map (sub M)) = (say c d s).map (sub M) := by
  induction s with
  | nil => intro c d _ hc _ _ _; simp [sub_le M hc]
  | cons x s ih =>
    intro c d hM hc hd hs hn
    have hx : D4d x := hs x (by simp)
    have hs' : ∀ y ∈ s, D4d y := fun y hy => hs y (by simp [hy])
    by_cases hxd : x = d
    · subst hxd
      simp [norun4] at hn
      rw [List.map_cons, say_cons_same, say_cons_same]
      exact ih (c + 1) x hM (by omega) hd hs' hn.2
    · have hne : sub M x ≠ sub M d := fun e => hxd (sub_inj hM hx hd e)
      simp [norun4, hxd] at hn
      rw [List.map_cons, say_cons_diff c _ hne, say_cons_diff c _ hxd,
        ih 1 x hM (by omega) hx hs' hn]
      simp [sub_le M hc]

theorem look_sub (M : Nat) (s : List Nat) (hM : ¬ Dig M) (h : D4 s) :
    look (s.map (sub M)) = (look s).map (sub M) := by
  obtain ⟨hs, hn⟩ := h
  cases s with
  | nil => rfl
  | cons x s =>
    exact say_sub M s 1 x hM (by omega) (hs x (by simp)) (fun y hy => hs y (by simp [hy]))
      (norun4_tl x s hn)

theorem say_d4 (s : List Nat) : ∀ c d, 1 ≤ c → c ≤ 3 → D4d d → (∀ x ∈ s, D4d x) →
    norun4 d c s = true → ∀ y ∈ say c d s, D4d y := by
  induction s with
  | nil =>
    intro c d h1 h3 hd _ _ y hy
    simp at hy
    rcases hy with rfl | rfl
    · unfold D4d; omega
    · exact hd
  | cons x s ih =>
    intro c d h1 h3 hd hs hn
    have hx : D4d x := hs x (by simp)
    have hs' : ∀ y ∈ s, D4d y := fun y hy => hs y (by simp [hy])
    by_cases hxd : x = d
    · subst hxd
      simp [norun4] at hn
      rw [say_cons_same]
      exact ih (c + 1) x (by omega) (by omega) hd hs' hn.2
    · simp [norun4, hxd] at hn
      rw [say_cons_diff c s hxd]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · unfold D4d; omega
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hd
        · exact ih 1 x (by omega) (by omega) hx hs' hn y hy

theorem look_D4 {s : List Nat} (h : D4 s) : D4 (look s) := by
  obtain ⟨hs, hn⟩ := h
  refine ⟨?_, look_norun s⟩
  cases s with
  | nil => intro x hx; simp at hx
  | cons x s =>
    exact say_d4 s 1 x (by omega) (by omega) (hs x (by simp)) (fun y hy => hs y (by simp [hy]))
      (norun4_tl x s hn)

theorem day_D4 (n : Nat) {s : List Nat} (h : D4 s) : D4 (day n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact look_D4 ih

/-- Look-and-say does not care which number other than 1, 2 and 3 stands for 4. -/
theorem day_sub (M n : Nat) (s : List Nat) (hM : ¬ Dig M) (h : D4 s) :
    day n (s.map (sub M)) = (day n s).map (sub M) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [day_succ, day_succ, ih, look_sub M _ hM (day_D4 n h)]

theorem accW_d4 (rs : List (Nat × Nat)) : ∀ p dp, accW p dp rs = true →
    ∀ x ∈ flat rs, D4d x := by
  induction rs with
  | nil => intro p dp _ x hx; simp at hx
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro p dp h
    rw [accW_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    have dc := okc_dig h1
    have hc : D4d c := by unfold Dig at dc; unfold D4d; omega
    by_cases hd : d = 4
    · subst hd
      simp at h
      subst h
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hc
      · unfold D4d; omega
    · have hd' : d.beq 4 = false := by simpa using hd
      rw [hd'] at h
      simp only [Bool.cond_false, Bool.and_eq_true] at h
      obtain ⟨⟨h2, _⟩, h3⟩ := h
      have dd := (small_dig d).mp h2
      intro x hx
      rw [flat_cons] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · rcases List.mem_cons.mp hx with rfl | hx
        · unfold Dig at dd; unfold D4d; omega
        · exact ih _ _ h3 x hx

theorem accW_D4 (rs : List (Nat × Nat)) (p : Nat) (h : accW p 0 rs = true) : D4 (flat rs) :=
  ⟨accW_d4 rs p 0 h, acc_norun rs p 0 0 (by omega) (accW_acc rs p 0 h)⟩

end LookAndSay
