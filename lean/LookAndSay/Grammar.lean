/-
Grammar.lean: what any string at all looks like one day and two days on.

A day on, no number comes four times running. So two days on every count is 1, 2
or 3, a number other than 1, 2 and 3 stands alone and splits for ever from what
follows it, and between two such numbers the runs obey a small grammar.
-/
import LookAndSay.Machine

namespace LookAndSay

/-! ### A day on, no number comes four times running -/

theorem norun4_0 (d : Nat) (s : List Nat) : norun4 d 0 s = norun4 0 0 s := by
  cases s with
  | nil => rfl
  | cons y s =>
    by_cases h1 : y = d
    · subst h1
      by_cases h2 : y = 0
      · subst h2; rfl
      · simp [norun4, h2]
    · by_cases h2 : y = 0
      · subst h2; simp [norun4, h1]
      · simp [norun4, h1, h2]

/-- What `say` says begins with a count; `x` is the number before it, seen `k` times. -/
theorem say_norun (s : List Nat) : ∀ c d x k, x ≠ d → k ≤ 2 →
    norun4 x k (say c d s) = true := by
  induction s with
  | nil =>
    intro c d x k hx hk
    have hk3 : k < 3 := by omega
    by_cases hc : c = x
    · subst hc; simp [norun4, hk3, Ne.symm hx]
    · by_cases hd : d = c <;> simp [norun4, hc, hd]
  | cons y s ih =>
    intro c d x k hx hk
    have hk3 : k < 3 := by omega
    by_cases hy : y = d
    · subst hy; rw [say_cons_same]; exact ih _ _ _ _ hx hk
    · rw [say_cons_diff c s hy]
      by_cases hc : c = x
      · subst hc
        have h1 := ih 1 y d 1 (Ne.symm hy) (by omega)
        simp [norun4, hk3, Ne.symm hx, h1]
      · by_cases hd : d = c
        · subst hd
          have h1 := ih 1 y d 2 (Ne.symm hy) (by omega)
          simp [norun4, hc, h1]
        · have h1 := ih 1 y d 1 (Ne.symm hy) (by omega)
          simp [norun4, hc, hd, h1]

/-- One part of Conway's One-Day Theorem: whatever the string, a day on no number
comes four times running. -/
theorem look_norun (s : List Nat) : norun4 0 0 (look s) = true := by
  cases s with
  | nil => rfl
  | cons x s =>
    rw [look_cons, ← norun4_0 (x + 1)]
    exact say_norun s 1 x (x + 1) 0 (by omega) (by omega)

theorem say_count (s : List Nat) : ∀ c d, 1 ≤ c → c ≤ 3 → norun4 d c s = true →
    ∃ c' t, say c d s = c' :: t ∧ 1 ≤ c' ∧ c' ≤ 3 := by
  induction s with
  | nil => intro c d h1 h3 _; exact ⟨c, [d], rfl, h1, h3⟩
  | cons y s ih =>
    intro c d h1 h3 hn
    by_cases hy : y = d
    · subst hy
      simp [norun4] at hn
      rw [say_cons_same]
      exact ih (c + 1) y (by omega) (by omega) hn.2
    · exact ⟨c, d :: say 1 y s, say_cons_diff c s hy, h1, h3⟩

theorem norun4_tl (x : Nat) (s : List Nat) (h : norun4 0 0 (x :: s) = true) :
    norun4 x 1 s = true := by
  by_cases hx : x = 0
  · subst hx; simpa [norun4] using h
  · simpa [norun4, hx] using h

/-- If no number comes four times running, the next day begins with 1, 2 or 3. -/
theorem look_count (s : List Nat) (h : norun4 0 0 s = true) (hs : s ≠ []) :
    ∃ c t, look s = c :: t ∧ 1 ≤ c ∧ c ≤ 3 := by
  cases s with
  | nil => exact absurd rfl hs
  | cons x s => exact say_count s 1 x (by omega) (by omega) (norun4_tl x s h)

def small (x : Nat) : Bool := x.beq 1 || x.beq 2 || x.beq 3

theorem small_dig (x : Nat) : small x = true ↔ Dig x := by
  simp [small, Dig, or_assoc]

theorem small_not {x : Nat} (h : small x = false) : ¬ Dig x := by
  intro d; rw [← small_dig] at d; rw [h] at d; exact Bool.false_ne_true d

/-- A number other than 1, 2 and 3 is never said as a count. So a string that ends
in one splits for ever from whatever follows it, from the second day on. -/
theorem never_big {M : Nat} {b : List Nat} (hM : ¬ Dig M) (hb : norun4 0 0 b = true)
    (hh : b.head? ≠ some M) : Never M b := by
  intro n
  cases n with
  | zero => exact hh
  | succ n =>
    have hr : norun4 0 0 (day n b) = true := by
      cases n with
      | zero => exact hb
      | succ n => exact look_norun _
    rw [day_succ]
    cases e : day n b with
    | nil => simp
    | cons y t =>
      rw [e] at hr
      obtain ⟨c, t', ec, h1, h3⟩ := look_count (y :: t) hr (by simp)
      rw [ec]
      intro f
      have : c = M := by simpa using f
      subst this
      apply hM
      unfold Dig; omega

/-! ### A string as runs -/

/-- The pairs (count, digit) that `say` says. -/
def rl (c d : Nat) : List Nat → List (Nat × Nat)
  | [] => [(c, d)]
  | x :: s => if x = d then rl (c + 1) d s else (c, d) :: rl 1 x s

def runs : List Nat → List (Nat × Nat)
  | [] => []
  | x :: s => rl 1 x s

def flat : List (Nat × Nat) → List Nat
  | [] => []
  | (c, d) :: rs => c :: d :: flat rs

@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_cons (c d : Nat) (rs : List (Nat × Nat)) :
    flat ((c, d) :: rs) = c :: d :: flat rs := rfl

theorem rl_cons_same (c d : Nat) (s : List Nat) : rl c d (d :: s) = rl (c + 1) d s := by
  simp [rl]

theorem rl_cons_diff {x d : Nat} (c : Nat) (s : List Nat) (h : x ≠ d) :
    rl c d (x :: s) = (c, d) :: rl 1 x s := by
  simp [rl, h]

theorem say_flat (s : List Nat) : ∀ c d, say c d s = flat (rl c d s) := by
  induction s with
  | nil => intro c d; rfl
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h; rw [say_cons_same, rl_cons_same]; exact ih _ _
    · rw [say_cons_diff c s h, rl_cons_diff c s h, flat_cons, ih]

theorem look_flat (s : List Nat) : look s = flat (runs s) := by
  cases s with
  | nil => rfl
  | cons x s => exact say_flat s 1 x

theorem flat_app (a b : List (Nat × Nat)) : flat (a ++ b) = flat a ++ flat b := by
  induction a with
  | nil => rfl
  | cons r a ih => obtain ⟨c, d⟩ := r; simp [ih]

/-- `alt d rs`: the digits of `rs` differ from each to the next, and the first from `d`. -/
def alt (d : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (_, x) :: rs => x ≠ d ∧ alt x rs

theorem rl_alt (s : List Nat) : ∀ c d, ∃ c' rs, rl c d s = (c', d) :: rs ∧ alt d rs := by
  induction s with
  | nil => intro c d; exact ⟨c, [], rfl, trivial⟩
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h; rw [rl_cons_same]; exact ih _ _
    · obtain ⟨c', rs, e, a⟩ := ih 1 x
      exact ⟨c, (c', x) :: rs, by rw [rl_cons_diff c s h, e], h, a⟩

/-! ### What a string looks like two days on -/

/- A day-old string is pairs (count, digit) whose digits differ from each to the
next. Read it as runs again. The grammar below is what those runs obey. Its state
is `p` and `dp`. `p = 1`: the next run starts at a count of the day-old string;
`p = 0`: at a digit. `dp` is the digit of the run before. A run is 1, 2 or 3 long,
and a run of 3 starts at a count: count, digit, count. A digit that is 1, 2 or 3
differs from the digit before. Two digits that are neither 1, 2 nor 3 are not told
apart. -/

def okc (p c : Nat) : Bool := c.beq 1 || c.beq 2 || (c.beq 3 && p.beq 1)
def nxt (p c : Nat) : Nat := cond ((c % 2).beq 1) (1 - p) p
def dif (d dp : Nat) : Bool := !(small d) || !(d.beq dp)

def acc (p dp : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (c, d) :: rs => okc p c && dif d dp && acc (nxt p c) d rs

@[simp] theorem acc_nil (p dp : Nat) : acc p dp [] = true := rfl
theorem acc_cons (p dp c d : Nat) (rs : List (Nat × Nat)) :
    acc p dp ((c, d) :: rs) = (okc p c && dif d dp && acc (nxt p c) d rs) := rfl

theorem dif_ne {d dp : Nat} (h : d ≠ dp) : dif d dp = true := by
  simp [dif, h]

theorem dif_0 (d : Nat) : dif d 0 = true := by
  by_cases h : d = 0
  · subst h; rfl
  · simp [dif, h]

theorem okc_dig {p c : Nat} (h : okc p c = true) : Dig c := by
  simp [okc] at h
  unfold Dig; omega

theorem nxt_01 (p c : Nat) (h : p = 0 ∨ p = 1) : nxt p c = 0 ∨ nxt p c = 1 := by
  unfold nxt
  cases (c % 2).beq 1 <;> simp <;> omega

/-- `(c, d)` is the run in hand: `c = 1` and it began at a digit, or `c = 2` and it
began at a count. -/
theorem rl_acc (ps : List (Nat × Nat)) : ∀ c d p dp, alt d ps →
    (c = 1 ∧ p = 0) ∨ (c = 2 ∧ p = 1) → dif d dp = true →
    acc p dp (rl c d (flat ps)) = true := by
  induction ps with
  | nil =>
    intro c d p dp _ hc hd
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [rl, acc_cons, hd, okc]
  | cons r ps ih =>
    obtain ⟨a, b⟩ := r
    intro c d p dp ha hc hd
    obtain ⟨hb, ha⟩ := ha
    rw [flat_cons]
    by_cases had : a = d
    · -- the count a carries the run on; the digit b ends it
      subst had
      rw [rl_cons_same, rl_cons_diff _ _ hb, acc_cons, hd]
      have h1 := ih 1 b 0 a ha (Or.inl ⟨rfl, rfl⟩) (dif_ne hb)
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa [okc, nxt] using h1
    · rw [rl_cons_diff _ _ had, acc_cons, hd]
      have hp : okc p c = true ∧ nxt p c = 1 := by
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
      rw [hp.1, hp.2]
      by_cases hba : b = a
      · subst hba
        rw [rl_cons_same]
        simpa using ih 2 b 1 d ha (Or.inr ⟨rfl, rfl⟩) (dif_ne had)
      · rw [rl_cons_diff _ _ hba, acc_cons, dif_ne had]
        have h1 := ih 1 b 0 a ha (Or.inl ⟨rfl, rfl⟩) (dif_ne hba)
        simpa [okc, nxt] using h1

/-- Two days on, the runs of any string at all obey the grammar. -/
theorem day2_acc (u : List Nat) : acc 1 0 (runs (look u)) = true := by
  rw [look_flat]
  cases u with
  | nil => rfl
  | cons x u =>
    obtain ⟨c', ps, e, a⟩ := rl_alt u 1 x
    show acc 1 0 (runs (flat (rl 1 x u))) = true
    rw [e, flat_cons]
    show acc 1 0 (rl 1 c' (x :: flat ps)) = true
    by_cases hx : x = c'
    · subst hx
      rw [rl_cons_same]
      exact rl_acc ps 2 x 1 0 a (Or.inr ⟨rfl, rfl⟩) (dif_0 _)
    · rw [rl_cons_diff _ _ hx, acc_cons, dif_0]
      have h1 := rl_acc ps 1 x 0 c' a (Or.inl ⟨rfl, rfl⟩) (dif_ne hx)
      simpa [okc, nxt] using h1

/-- Runs that obey the grammar never put a number four times running. -/
theorem acc_norun (rs : List (Nat × Nat)) : ∀ p dp k, k ≤ 2 → acc p dp rs = true →
    norun4 dp k (flat rs) = true := by
  induction rs with
  | nil => intro p dp k _ _; rfl
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro p dp k hk h
    rw [acc_cons] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have dc := okc_dig h1
    have hk3 : k < 3 := by omega
    rw [flat_cons]
    by_cases hc : c = dp
    · subst hc
      have hd : d ≠ c := by
        intro e; subst e
        have hs : small d = true := (small_dig d).mpr dc
        simp [dif, hs] at h2
      have := ih _ d 1 (by omega) h3
      simp [norun4, hk3, hd, this]
    · by_cases hd : d = c
      · subst hd
        have := ih _ d 2 (by omega) h3
        simp [norun4, hc, this]
      · have := ih _ d 1 (by omega) h3
        simp [norun4, hc, hd, this]

end LookAndSay
