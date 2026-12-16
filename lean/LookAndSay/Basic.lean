/-
Basic.lean: first facts about the rule, and what it means for a string to split.
-/
import LookAndSay.Defs

namespace LookAndSay

@[simp] theorem say_nil (c d : Nat) : say c d [] = [c, d] := rfl

theorem say_cons_same (c d : Nat) (s : List Nat) : say c d (d :: s) = say (c + 1) d s := by
  simp [say]

theorem say_cons_diff {x d : Nat} (c : Nat) (s : List Nat) (h : x ≠ d) :
    say c d (x :: s) = c :: d :: say 1 x s := by
  simp [say, h]

@[simp] theorem look_nil : look [] = [] := rfl
@[simp] theorem look_cons (x : Nat) (s : List Nat) : look (x :: s) = say 1 x s := rfl
@[simp] theorem day_zero (s : List Nat) : day 0 s = s := rfl
theorem day_succ (n : Nat) (s : List Nat) : day (n + 1) s = look (day n s) := rfl

theorem day_nil (n : Nat) : day n [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [day_succ, ih]; rfl

theorem day_look (n : Nat) (s : List Nat) : day n (look s) = look (day n s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [day_succ, day_succ, ih]

theorem day_add (m n : Nat) (s : List Nat) : day (m + n) s = day m (day n s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : m + 1 + n = (m + n) + 1 := by omega
    rw [e, day_succ, day_succ, ih]

theorem say_shape (s : List Nat) : ∀ c d, ∃ c' u, say c d s = c' :: d :: u := by
  induction s with
  | nil => intro c d; exact ⟨c, [], rfl⟩
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h; rw [say_cons_same]; exact ih _ _
    · exact ⟨c, say 1 x s, say_cons_diff c s h⟩

theorem say_hd (t : List Nat) (c d : Nat) (h : t.head? ≠ some d) :
    say c d t = c :: d :: look t := by
  cases t with
  | nil => rfl
  | cons x t =>
    have hx : x ≠ d := by intro e; apply h; simp [e]
    rw [say_cons_diff c t hx]; rfl

/-- The last digit of `d :: s`. -/
def lastd (d : Nat) : List Nat → Nat
  | [] => d
  | x :: s => lastd x s

/-- The last digit of a string (0 for the empty string). -/
def lst : List Nat → Nat
  | [] => 0
  | x :: a => lastd x a

@[simp] theorem lastd_nil (d : Nat) : lastd d [] = d := rfl
@[simp] theorem lastd_cons (d x : Nat) (s : List Nat) : lastd d (x :: s) = lastd x s := rfl
@[simp] theorem lst_nil : lst [] = 0 := rfl
@[simp] theorem lst_cons (x : Nat) (a : List Nat) : lst (x :: a) = lastd x a := rfl

theorem say_lst (s : List Nat) : ∀ c d, lst (say c d s) = lastd d s := by
  induction s with
  | nil => intro c d; rfl
  | cons x s ih =>
    intro c d
    by_cases h : x = d
    · subst h; rw [say_cons_same]; exact ih _ _
    · rw [say_cons_diff c s h]
      obtain ⟨c', u, e⟩ := say_shape s 1 x
      have h1 := ih 1 x
      rw [e] at h1 ⊢
      simpa using h1

theorem lastd_snoc (l : List Nat) : ∀ d x, lastd d (l ++ [x]) = x := by
  induction l with
  | nil => intro d x; rfl
  | cons a l ih => intro d x; exact ih a x

theorem lst_snoc (l : List Nat) (x : Nat) : lst (l ++ [x]) = x := by
  cases l with
  | nil => rfl
  | cons a l => exact lastd_snoc l a x

theorem say_app (s : List Nat) : ∀ c d x t,
    lastd d s ≠ x → say c d (s ++ x :: t) = say c d s ++ say 1 x t := by
  induction s with
  | nil =>
    intro c d x t h
    have hx : x ≠ d := fun e => h (by simp [e])
    simp [say, hx]
  | cons a s ih =>
    intro c d x t h
    by_cases ha : a = d
    · subst ha
      rw [List.cons_append, say_cons_same, say_cons_same]
      exact ih _ _ _ _ h
    · rw [List.cons_append, say_cons_diff c _ ha, say_cons_diff c _ ha, ih 1 a x t h]
      rfl

/-- Where two neighbours differ, the two sides are read out separately. -/
theorem look_app (a : List Nat) (x : Nat) (b : List Nat) (ha : a ≠ []) (h : lst a ≠ x) :
    look (a ++ x :: b) = look a ++ look (x :: b) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons y a => exact say_app a 1 y x b h

theorem look_ne (a : List Nat) (ha : a ≠ []) : look a ≠ [] := by
  cases a with
  | nil => exact absurd rfl ha
  | cons y a =>
    obtain ⟨c, u, e⟩ := say_shape a 1 y
    rw [look_cons, e]; exact List.cons_ne_nil _ _

theorem lst_look (a : List Nat) : lst (look a) = lst a := by
  cases a with
  | nil => rfl
  | cons y a => exact say_lst a 1 y

theorem day_ne (n : Nat) (a : List Nat) (ha : a ≠ []) : day n a ≠ [] := by
  induction n with
  | zero => exact ha
  | succ n ih => exact look_ne _ ih

theorem lst_day (n : Nat) (a : List Nat) : lst (day n a) = lst a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [day_succ, lst_look, ih]

/-! ### Splitting -/

/-- `Never d r`: no descendant of `r` ever begins with `d`. -/
def Never (d : Nat) (r : List Nat) : Prop := ∀ n, (day n r).head? ≠ some d

theorem never_nil (d : Nat) : Never d [] := by
  intro n; rw [day_nil]; simp

/-- If no descendant of `b` ever begins with the last digit of `a`, then `a ++ b`
evolves as `a` and `b` do, side by side, for ever. -/
theorem split_forever (a b : List Nat) (ha : a ≠ []) (hn : Never (lst a) b) :
    ∀ n, day n (a ++ b) = day n a ++ day n b := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [day_succ, day_succ, day_succ, ih]
    have h := hn n
    cases hb : day n b with
    | nil => simp
    | cons x b' =>
      rw [hb] at h
      apply look_app _ _ _ (day_ne n a ha)
      rw [lst_day]
      intro e; apply h; simp [e]

/-- A list of pieces, each split for ever from everything after it. -/
def Chain : List (List Nat) → Prop
  | [] => True
  | a :: rest => a ≠ [] ∧ Never (lst a) rest.flatten ∧ Chain rest

theorem chain_split (ps : List (List Nat)) (h : Chain ps) :
    ∀ n, day n ps.flatten = (ps.map (day n)).flatten := by
  induction ps with
  | nil => intro n; simpa using day_nil n
  | cons a ps ih =>
    intro n
    obtain ⟨ha, hn, hc⟩ := h
    rw [List.flatten_cons, split_forever a _ ha hn, ih hc]
    simp

/-! ### Compounds, of whatever elements -/

theorem compoundP_mono {P Q : List Nat → Prop} {s : List Nat}
    (h : ∀ e, P e → Q e) : CompoundP P s → CompoundP Q s := by
  rintro ⟨es, e, f, d⟩
  exact ⟨es, e, fun x hx => h x (f x hx), d⟩

theorem joinP_witness (P : List Nat → Prop) (ps : List (List Nat))
    (h : ∀ p ∈ ps, CompoundP P p) :
    ∃ es : List (List Nat), ps.flatten = es.flatten ∧ (∀ e ∈ es, P e) ∧
      ∀ n, (ps.map (day n)).flatten = (es.map (day n)).flatten := by
  induction ps with
  | nil => exact ⟨[], rfl, by simp, fun n => rfl⟩
  | cons p ps ih =>
    obtain ⟨e1, E1, F1, D1⟩ := h p (by simp)
    obtain ⟨e2, E2, F2, D2⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨e1 ++ e2, ?_, ?_, ?_⟩
    · simp [E2, ← E1]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact F1 e he
      · exact F2 e he
    · intro n
      simp [D2, ← D1]

theorem joinP (P : List Nat → Prop) (ps : List (List Nat))
    (h : ∀ p ∈ ps, CompoundP P p)
    (d : ∀ n, day n ps.flatten = (ps.map (day n)).flatten) :
    CompoundP P ps.flatten := by
  obtain ⟨es, E, F, D⟩ := joinP_witness P ps h
  exact ⟨es, E, F, fun n => by rw [d, D]⟩

/-- Pieces that split for ever from one another, each a compound `k` days on:
the whole is a compound `k` days on. -/
theorem chain_compound (P : List Nat → Prop) (ps : List (List Nat)) (k : Nat)
    (hc : Chain ps) (h : ∀ p ∈ ps, CompoundP P (day k p)) :
    CompoundP P (day k ps.flatten) := by
  rw [chain_split ps hc k]
  apply joinP
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact h p hp
  · intro m
    rw [← chain_split ps hc k, ← day_add, chain_split ps hc (m + k), List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [day_add]

end LookAndSay
