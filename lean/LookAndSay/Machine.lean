/-
Machine.lean: a machine that does several days at once, a digit at a time.
One level holds the run it is in the middle of, and says "count, digit" when the
run ends. What one level says is fed to the next.
-/
import LookAndSay.Split

namespace LookAndSay

/-- One level holds `c` copies of `d` (`c = 0`: nothing yet). Feed it `x`:
the new state, and what it says. -/
def feed1 (st : Nat × Nat) (x : Nat) : (Nat × Nat) × List Nat :=
  cond (st.1.beq 0) ((1, x), [])
    (cond (x.beq st.2) ((st.1 + 1, st.2), []) ((1, x), [st.1, st.2]))

def feeds1 (st : Nat × Nat) : List Nat → (Nat × Nat) × List Nat
  | [] => (st, [])
  | x :: xs =>
    ((feeds1 (feed1 st x).1 xs).1, (feed1 st x).2 ++ (feeds1 (feed1 st x).1 xs).2)

def flush1 (st : Nat × Nat) : List Nat := cond (st.1.beq 0) [] [st.1, st.2]

theorem feed1_same (c d : Nat) (h : c ≠ 0) : feed1 (c, d) d = ((c + 1, d), []) := by
  have h' : c.beq 0 = false := by simpa using h
  simp [feed1, h']

theorem feed1_diff (c d x : Nat) (h : c ≠ 0) (hx : x ≠ d) :
    feed1 (c, d) x = ((1, x), [c, d]) := by
  have h' : c.beq 0 = false := by simpa using h
  have hx' : x.beq d = false := by simpa using hx
  simp [feed1, h', hx']

theorem feed1_fst_same (c d : Nat) : (feed1 (c, d) d).1 = (c + 1, d) := by
  by_cases h : c = 0
  · subst h; rfl
  · rw [feed1_same c d h]

theorem feed1_fst_diff (c d x : Nat) (hx : x ≠ d) : (feed1 (c, d) x).1 = (1, x) := by
  by_cases h : c = 0
  · subst h; rfl
  · rw [feed1_diff c d x h hx]

@[simp] theorem feeds1_nil (st : Nat × Nat) : feeds1 st [] = (st, []) := rfl

theorem feeds1_cons (st : Nat × Nat) (x : Nat) (xs : List Nat) :
    feeds1 st (x :: xs) =
      ((feeds1 (feed1 st x).1 xs).1, (feed1 st x).2 ++ (feeds1 (feed1 st x).1 xs).2) := rfl

theorem feeds1_say (xs : List Nat) : ∀ c d rest, c ≠ 0 →
    say c d (xs ++ rest)
      = (feeds1 (c, d) xs).2 ++ say (feeds1 (c, d) xs).1.1 (feeds1 (c, d) xs).1.2 rest
    ∧ (feeds1 (c, d) xs).1.1 ≠ 0 := by
  induction xs with
  | nil => intro c d rest hc; exact ⟨rfl, hc⟩
  | cons x xs ih =>
    intro c d rest hc
    by_cases hx : x = d
    · subst hx
      rw [feeds1_cons, feed1_same c x hc, List.cons_append, say_cons_same]
      simpa using ih (c + 1) x rest (by omega)
    · rw [feeds1_cons, feed1_diff c d x hc hx, List.cons_append, say_cons_diff c _ hx]
      obtain ⟨a, b⟩ := ih 1 x rest (by omega)
      exact ⟨by simp [a], b⟩

/-- One level, fed a whole string and then emptied, has said the string. -/
theorem feeds1_look (xs : List Nat) :
    look xs = (feeds1 (0, 0) xs).2 ++ flush1 (feeds1 (0, 0) xs).1 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨a, b⟩ := feeds1_say xs 1 x [] (by omega)
    rw [List.append_nil] at a
    have e : feed1 (0, 0) x = ((1, x), []) := rfl
    rw [look_cons, a, feeds1_cons, e]
    have hb : (feeds1 (1, x) xs).1.1.beq 0 = false := by simpa using b
    simp [flush1, hb]

theorem feeds1_app (xs : List Nat) : ∀ (st : Nat × Nat) (ys : List Nat),
    feeds1 st (xs ++ ys)
      = ((feeds1 (feeds1 st xs).1 ys).1, (feeds1 st xs).2 ++ (feeds1 (feeds1 st xs).1 ys).2) := by
  induction xs with
  | nil => intro st ys; simp
  | cons x xs ih =>
    intro st ys
    rw [List.cons_append, feeds1_cons, ih, feeds1_cons]
    simp

/-- The levels, lowest first: what one level says is fed to the next. -/
def feedL : List (Nat × Nat) → List Nat → List (Nat × Nat) × List Nat
  | [], xs => ([], xs)
  | st :: rest, xs =>
    ((feeds1 st xs).1 :: (feedL rest (feeds1 st xs).2).1, (feedL rest (feeds1 st xs).2).2)

@[simp] theorem feedL_nil (xs : List Nat) : feedL [] xs = ([], xs) := rfl

theorem feedL_cons (st : Nat × Nat) (rest : List (Nat × Nat)) (xs : List Nat) :
    feedL (st :: rest) xs =
      ((feeds1 st xs).1 :: (feedL rest (feeds1 st xs).2).1, (feedL rest (feeds1 st xs).2).2) := rfl

theorem feedL_app (sts : List (Nat × Nat)) : ∀ xs ys,
    feedL sts (xs ++ ys)
      = ((feedL (feedL sts xs).1 ys).1, (feedL sts xs).2 ++ (feedL (feedL sts xs).1 ys).2) := by
  induction sts with
  | nil => intro xs ys; rfl
  | cons st rest ih =>
    intro xs ys
    rw [feedL_cons, feeds1_app, ih]
    simp [feedL_cons]

theorem feedL_len (sts : List (Nat × Nat)) : ∀ xs, (feedL sts xs).1.length = sts.length := by
  induction sts with
  | nil => intro xs; rfl
  | cons st rest ih => intro xs; simp [feedL_cons, ih]

/-- Feed the last of the input, then empty every level in turn. -/
def flushA : List (Nat × Nat) → List Nat → List Nat
  | [], inp => inp
  | st :: rest, inp => flushA rest ((feeds1 st inp).2 ++ flush1 (feeds1 st inp).1)

@[simp] theorem flushA_nil (inp : List Nat) : flushA [] inp = inp := rfl

theorem flushA_cons' (st : Nat × Nat) (rest : List (Nat × Nat)) (inp : List Nat) :
    flushA (st :: rest) inp = flushA rest ((feeds1 st inp).2 ++ flush1 (feeds1 st inp).1) := rfl

theorem flushA_feed (n : Nat) : ∀ (sts : List (Nat × Nat)) (inp : List Nat), sts.length = n →
    flushA sts inp = (feedL sts inp).2 ++ flushA (feedL sts inp).1 [] := by
  induction n with
  | zero =>
    intro sts inp h
    have : sts = [] := List.length_eq_zero_iff.mp h
    subst this; simp
  | succ n ih =>
    intro sts inp h
    match sts, h with
    | st :: rest, h =>
      have hl : rest.length = n := by simpa using h
      rw [flushA_cons', ih rest _ hl, feedL_app, feedL_cons, flushA_cons']
      simp only [feeds1_nil, List.nil_append]
      rw [ih (feedL rest (feeds1 st inp).2).1 (flush1 (feeds1 st inp).1)
            (by rw [feedL_len]; exact hl)]
      simp

/-- `k` levels, fed a string and emptied, have said it `k` times over. -/
theorem machine_day (k : Nat) : ∀ u, flushA (List.replicate k (0, 0)) u = day k u := by
  induction k with
  | zero => intro u; rfl
  | succ k ih =>
    intro u
    rw [List.replicate_succ, flushA_cons', ← feeds1_look, ih, day_look]
    rfl

theorem flushA_app (sts : List (Nat × Nat)) (xs w : List Nat) :
    flushA sts (xs ++ w) = (feedL sts xs).2 ++ flushA (feedL sts xs).1 w := by
  rw [flushA_feed sts.length sts (xs ++ w) rfl, feedL_app,
    flushA_feed sts.length (feedL sts xs).1 w (feedL_len sts xs)]
  simp

end LookAndSay
