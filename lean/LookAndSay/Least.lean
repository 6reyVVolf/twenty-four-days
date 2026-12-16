/-
Least.lean: twenty-three days are not enough, and the strings that become
compounds of the 92 alone.
-/
import LookAndSay.Main
import LookAndSay.Small

namespace LookAndSay

/-! ### Twenty-three days are not enough -/

/-- The slowest string there is. -/
def slow : List Nat := [3,3,3,2,2,2,1,1,2]

/-- `fits e s r`: `e` is a beginning of `s`, and what is left after it is marked good
in `r`, a list of marks for `s` and each of its tails. -/
noncomputable def fits (e : List Nat) : List Nat → List Bool → Bool :=
  List.rec (motive := fun _ => List Nat → List Bool → Bool)
    (fun _ r => List.casesOn r false (fun b _ => b))
    (fun x _ ih s r =>
      List.casesOn s false
        (fun y s' => cond (x.beq y) (ih s' (List.casesOn r [] (fun _ r' => r'))) false)) e

/-- For `s` and each of its tails: can it be written as elements laid end to end?
(Whether they would then split from one another is not asked.) -/
noncomputable def oks (s : List Nat) : List Bool :=
  List.rec (motive := fun _ => List Bool) [true]
    (fun x s' ih => anyK elems (fun e => fits e (x :: s') (false :: ih)) :: ih) s

/-- The mark for the whole string. -/
def okHead (r : List Bool) : Bool := List.casesOn r false (fun b _ => b)

theorem oks_cons (x : Nat) (s : List Nat) :
    oks (x :: s) = anyK elems (fun e => fits e (x :: s) (false :: oks s)) :: oks s := rfl

theorem fits_app (e : List Nat) : ∀ rest, fits e (e ++ rest) (oks (e ++ rest)) = okHead (oks rest) := by
  induction e with
  | nil => intro rest; rfl
  | cons y e ih =>
    intro rest
    show cond (y.beq y) (fits e (e ++ rest) (List.casesOn (oks (y :: (e ++ rest))) [] (fun _ r' => r')))
      false = _
    rw [oks_cons]
    show cond (y.beq y) (fits e (e ++ rest) (oks (e ++ rest))) false = _
    rw [ih]; simp

theorem oks_complete (es : List (List Nat)) (h : ∀ e ∈ es, e ∈ elems) :
    okHead (oks es.flatten) = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih (fun x hx => h x (by simp [hx]))
    cases e with
    | nil => simpa using ih'
    | cons x e =>
      have he : (x :: e) ∈ elems := h _ (by simp)
      show okHead (oks (x :: (e ++ es.flatten))) = true
      rw [oks_cons]
      show anyK elems (fun e0 => fits e0 (x :: (e ++ es.flatten)) (false :: oks (e ++ es.flatten)))
        = true
      apply anyK_of_mem he
      show cond (x.beq x) (fits e (e ++ es.flatten) (oks (e ++ es.flatten))) false = true
      rw [fits_app, ih']; simp

theorem slow23_no : okHead (oks (dayK 23 slow)) = false := by decide +kernel

/-- The string 333222112, twenty-three days on, cannot be written as elements laid
end to end at all, whether or not they would then split from one another. -/
theorem witness_23 :
    ¬ ∃ es : List (List Nat), day 23 slow = es.flatten ∧ ∀ e ∈ es, e ∈ elems := by
  rintro ⟨es, E, F⟩
  have h := oks_complete es F
  rw [← E, ← dayK_eq, slow23_no] at h
  exact Bool.false_ne_true h

theorem slow23_dig : allK (dayK 23 slow) digb = true := by decide +kernel

theorem in_Pu (m : Nat) : m ∈ Pu m := by simp [Pu]
theorem in_Np (m : Nat) : m ∈ Np m := by simp [Np]

/-- A compound whose numbers are all 1, 2 or 3 is a compound of the 92 alone. -/
theorem compoundE_dig {s : List Nat} (h : CompoundE s) (hd : ∀ x ∈ s, Dig x) : Compound s := by
  obtain ⟨es, E, F, D⟩ := h
  refine ⟨es, E, ?_, D⟩
  intro e he
  have hm : ∀ m, m ∈ e → Dig m := fun m hm =>
    hd m (by rw [E]; exact List.mem_flatten.mpr ⟨e, he, hm⟩)
  rcases F e he with h | ⟨m, hm', rfl | rfl⟩
  · exact h
  · exact absurd (hm m (in_Pu m)) hm'
  · exact absurd (hm m (in_Np m)) hm'

/-- Twenty-three days are not enough: 333222112 is no compound on day 23, with the
transuranic elements allowed or not. -/
theorem witness_23_every : ¬ CompoundE (day 23 slow) := by
  intro h
  have hd : ∀ x ∈ day 23 slow, Dig x := by
    intro x hx
    rw [← dayK_eq] at hx
    exact digb_dig (allK_true slow23_dig x hx)
  obtain ⟨es, E, F, _⟩ := compoundE_dig h hd
  exact witness_23 ⟨es, E, F⟩

/-- So 24 is the least number of days that will do for every string. -/
theorem twenty_three_every : ∃ u, ¬ CompoundE (day 23 u) := ⟨slow, witness_23_every⟩

/-! ### Strings of 1s, 2s and 3s with no digit four times running -/

theorem say_dig3 (s : List Nat) : ∀ c d, 1 ≤ c → c ≤ 3 → Dig d → (∀ x ∈ s, Dig x) →
    norun4 d c s = true → ∀ y ∈ say c d s, Dig y := by
  induction s with
  | nil =>
    intro c d h1 h3 hd _ _ y hy
    simp at hy
    rcases hy with rfl | rfl
    · unfold Dig; omega
    · exact hd
  | cons x s ih =>
    intro c d h1 h3 hd hs hn
    have hx : Dig x := hs x (by simp)
    have hs' : ∀ y ∈ s, Dig y := fun y hy => hs y (by simp [hy])
    by_cases hxd : x = d
    · subst hxd
      simp [norun4] at hn
      rw [say_cons_same]
      exact ih (c + 1) x (by omega) (by omega) hd hs' hn.2
    · simp [norun4, hxd] at hn
      rw [say_cons_diff c s hxd]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · unfold Dig; omega
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hd
        · exact ih 1 x (by omega) (by omega) hx hs' hn y hy

/-- Such strings stay such strings. -/
theorem C3_look {u : List Nat} (h : C3 u) : C3 (look u) := by
  obtain ⟨hs, hn⟩ := h
  refine ⟨?_, look_norun u⟩
  cases u with
  | nil => intro x hx; simp at hx
  | cons x u =>
    exact say_dig3 u 1 x (by omega) (by omega) (hs x (by simp)) (fun y hy => hs y (by simp [hy]))
      (norun4_tl x u hn)

theorem C3_day (n : Nat) {u : List Nat} (h : C3 u) : C3 (day n u) := by
  induction n with
  | zero => exact h
  | succ n ih => exact C3_look ih

/-- The common-element case: a string of 1s, 2s and 3s in which no digit comes four
times running is, from day 24 on, a compound of the 92 elements alone. -/
theorem cosmological (u : List Nat) (h : C3 u) (n : Nat) (hn : 24 ≤ n) : Compound (day n u) :=
  compoundE_dig (every_string u n hn) (C3_day n h).1

theorem slow_C3 : C3 slow := by
  refine ⟨?_, by decide⟩
  intro x hx
  simp [slow] at hx
  unfold Dig; omega

theorem twenty_three : ∃ u, C3 u ∧ ¬ Compound (day 23 u) := by
  refine ⟨slow, slow_C3, ?_⟩
  rintro ⟨es, E, F, _⟩
  exact witness_23 ⟨es, E, F⟩

/-! ### The theorem's strings are the only ones -/

theorem compound_dig {s : List Nat} (h : Compound s) : ∀ x ∈ s, Dig x := by
  obtain ⟨es, rfl, F, _⟩ := h
  intro x hx
  obtain ⟨e, he, hx⟩ := List.mem_flatten.mp hx
  exact elems_all_dig (F e he) x hx

/-- If a string's next day has only the digits 1, 2 and 3, the string had only those
digits and no run of four: its digits and its counts are all still there. -/
theorem say_dig (s : List Nat) : ∀ c d, (∀ y ∈ say c d s, Dig y) →
    c ≤ 3 ∧ Dig d ∧ (∀ x ∈ s, Dig x) ∧ norun4 d c s = true := by
  induction s with
  | nil =>
    intro c d h
    have hc : Dig c := h c (by simp)
    have hd : Dig d := h d (by simp)
    refine ⟨by unfold Dig at hc; omega, hd, by intro x hx; simp at hx, rfl⟩
  | cons x s ih =>
    intro c d h
    by_cases hx : x = d
    · subst hx
      rw [say_cons_same] at h
      obtain ⟨a, b, c', d'⟩ := ih (c + 1) x h
      refine ⟨by omega, b, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact b
        · exact c' y hy
      · have hc3 : c < 3 := by omega
        simp [norun4, hc3, d']
    · rw [say_cons_diff c s hx] at h
      have hc : Dig c := h c (by simp)
      have hd : Dig d := h d (by simp)
      obtain ⟨_, b, c', d'⟩ := ih 1 x (fun y hy => h y (by simp [hy]))
      refine ⟨by unfold Dig at hc; omega, hd, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact b
        · exact c' y hy
      · simp [norun4, hx, d']

theorem look_dig {s : List Nat} (h : ∀ y ∈ look s, Dig y) : C3 s := by
  cases s with
  | nil => exact ⟨by intro x hx; simp at hx, rfl⟩
  | cons x s =>
    obtain ⟨_, b, c, d⟩ := say_dig s 1 x h
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact b
      · exact c y hy
    · have hx0 : x ≠ 0 := by unfold Dig at b; omega
      simp [norun4, hx0, d]

theorem C3_back (n : Nat) : ∀ u, C3 (day n u) → C3 u := by
  induction n with
  | zero => intro u h; exact h
  | succ n ih => intro u h; exact ih u (look_dig h.1)

theorem compound_C3 {s : List Nat} (h : Compound s) : C3 s :=
  look_dig (compound_dig (compound_look h))

/-- A string that is a compound of the 92 on any day at all is one of the theorem's
strings. -/
theorem only_these (u : List Nat) (n : Nat) (h : Compound (day n u)) : C3 u :=
  C3_back n u (compound_C3 h)

/-- So: a string is a compound of the 92 elements on day 24 exactly when it is a
string of 1s, 2s and 3s with no digit four times running. -/
theorem exactly (u : List Nat) : C3 u ↔ Compound (day 24 u) :=
  ⟨fun h => cosmological u h 24 (Nat.le_refl _), only_these u 24⟩

end LookAndSay
