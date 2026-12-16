/-
Split.lean: how a string can begin for ever (the part of Conway's Starting Theorem
that is needed), a test for a split that looks only at a few digits, and cutting a
string wherever the test allows.
-/
import LookAndSay.Basic

namespace LookAndSay

/-! ### How a string can begin, for ever -/

def PA (r : List Nat) : Prop := ∃ x t, r = 1 :: x :: t ∧ x ≠ 1 ∧ t.head? ≠ some x
def PB (r : List Nat) : Prop := ∃ t, r = 1 :: 1 :: 1 :: t ∧ t.head? ≠ some 1
/-- The first run of `t` has length 1 or 2, or `t` is empty. -/
def Short (t : List Nat) : Prop :=
  t = [] ∨ (∃ x u, t = x :: u ∧ u.head? ≠ some x) ∨ (∃ x u, t = x :: x :: u ∧ u.head? ≠ some x)
def PC (r : List Nat) : Prop := ∃ t, r = 3 :: t ∧ t.head? ≠ some 3 ∧ Short t
def Cyc (r : List Nat) : Prop := PA r ∨ PB r ∨ PC r

theorem PA_PB {r : List Nat} : PA r → PB (look r) := by
  rintro ⟨x, t, rfl, hx, ht⟩
  refine ⟨x :: look t, ?_, by simpa using hx⟩
  rw [look_cons, say_cons_diff 1 t hx, say_hd t 1 x ht]

theorem PB_PC {r : List Nat} : PB r → PC (look r) := by
  rintro ⟨t, rfl, ht⟩
  refine ⟨1 :: look t, ?_, by simp, ?_⟩
  · rw [look_cons, say_cons_same, say_cons_same]
    exact say_hd t 3 1 ht
  · cases t with
    | nil => exact Or.inr (Or.inl ⟨1, [], rfl, by simp⟩)
    | cons y t =>
      obtain ⟨c, u, e⟩ := say_shape t 1 y
      have hy : y ≠ 1 := by intro e'; apply ht; simp [e']
      rw [look_cons, e]
      by_cases hc : c = 1
      · subst hc; exact Or.inr (Or.inr ⟨1, y :: u, rfl, by simpa using hy⟩)
      · exact Or.inr (Or.inl ⟨1, c :: y :: u, rfl, by simpa using hc⟩)

theorem PC_PA {r : List Nat} : PC r → PA (look r) := by
  rintro ⟨t, rfl, h3, hs⟩
  refine ⟨3, look t, ?_, by decide, ?_⟩
  · rw [look_cons]; exact say_hd t 1 3 h3
  · rcases hs with rfl | ⟨x, u, rfl, hu⟩ | ⟨x, u, rfl, hu⟩
    · simp
    · rw [look_cons, say_hd u 1 x hu]; simp
    · rw [look_cons, say_cons_same]
      have := say_hd u 2 x hu
      rw [this]; simp

theorem cyc_look {r : List Nat} : Cyc r → Cyc (look r) := by
  rintro (h | h | h)
  · exact Or.inr (Or.inl (PA_PB h))
  · exact Or.inr (Or.inr (PB_PC h))
  · exact Or.inl (PC_PA h)

theorem cyc_day {r : List Nat} (n : Nat) (h : Cyc r) : Cyc (day n r) := by
  induction n with
  | zero => exact h
  | succ n ih => exact cyc_look ih

theorem cyc_hd {r : List Nat} : Cyc r → r.head? = some 1 ∨ r.head? = some 3 := by
  rintro (⟨x, t, rfl, _⟩ | ⟨t, rfl, _⟩ | ⟨t, rfl, _⟩) <;> simp

/-- Such a string begins with 1, 1, 3, 1, 1, 3, ... and never with 2. -/
theorem cyc_never {r : List Nat} (h : Cyc r) : Never 2 r := by
  intro n
  rcases cyc_hd (cyc_day n h) with e | e <;> rw [e] <;> simp

/-- 22 followed by nothing, or by such a string, begins with 22 for ever. -/
theorem twos_day {t : List Nat} (h : t = [] ∨ Cyc t) :
    ∀ n, day n (2 :: 2 :: t) = 2 :: 2 :: day n t := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [day_succ, day_succ, ih, look_cons, say_cons_same]
    apply say_hd
    rcases h with rfl | h
    · rw [day_nil]; simp
    · exact cyc_never h n

theorem twos_never {t : List Nat} {d : Nat} (h : t = [] ∨ Cyc t) (hd : d ≠ 2) :
    Never d (2 :: 2 :: t) := by
  intro n
  rw [twos_day h]
  simpa using fun e => hd e.symm

/-! ### The test for a split -/

/- The tests see only a first part `q` of the right-hand side. `fin` says that `q` is
all of it; otherwise more may follow, and the test must hold whatever follows. -/

def nohd (x : Nat) (t : List Nat) (fin : Bool) : Bool :=
  match t with
  | [] => fin
  | y :: _ => !(y.beq x)

def isA (q : List Nat) (fin : Bool) : Bool :=
  match q with
  | a :: x :: t => a.beq 1 && !(x.beq 1) && nohd x t fin
  | _ => false

def isB (q : List Nat) (fin : Bool) : Bool :=
  match q with
  | a :: b :: c :: t => a.beq 1 && b.beq 1 && c.beq 1 && nohd 1 t fin
  | _ => false

def isShort (t : List Nat) (fin : Bool) : Bool :=
  match t with
  | [] => fin
  | x :: u =>
    nohd x u fin ||
      (match u with
       | y :: v => y.beq x && nohd x v fin
       | [] => false)

def isC (q : List Nat) (fin : Bool) : Bool :=
  match q with
  | a :: t => a.beq 3 && nohd 3 t fin && isShort t fin
  | [] => false

def isCyc (q : List Nat) (fin : Bool) : Bool := isA q fin || isB q fin || isC q fin

/-- `cutB d q fin`: a string ending in `d` splits from a string beginning with `q`.
After a 2: the right side begins 1X, 111 or 3X as above. After any other digit: the
right side is 22, alone or followed by such a string. -/
def cutB (d : Nat) (q : List Nat) (fin : Bool) : Bool :=
  match q with
  | [] => fin
  | a :: q' =>
    cond (d.beq 2) (isCyc (a :: q') fin)
      (match q' with
       | b :: t =>
         a.beq 2 && b.beq 2 &&
           (match t with
            | [] => fin
            | _ :: _ => isCyc t fin)
       | [] => false)

@[simp] theorem nbeq_true (a b : Nat) : (a.beq b = true) ↔ a = b := by
  simp

@[simp] theorem nbeq_false (a b : Nat) : (a.beq b = false) ↔ a ≠ b := by
  rw [← Bool.not_eq_true, nbeq_true]

theorem nohd_sound {x : Nat} {t : List Nat} {fin : Bool} {rest : List Nat}
    (h : nohd x t fin = true) (f : fin = true → rest = []) : (t ++ rest).head? ≠ some x := by
  cases t with
  | nil => simp [nohd] at h; simp [f h]
  | cons y t => simp [nohd] at h; simpa using h

theorem isA_sound {q : List Nat} {fin : Bool} {rest : List Nat}
    (h : isA q fin = true) (f : fin = true → rest = []) : PA (q ++ rest) := by
  match q, h with
  | a :: x :: t, h =>
    simp [isA] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    exact ⟨x, t ++ rest, rfl, h2, nohd_sound h3 f⟩

theorem isB_sound {q : List Nat} {fin : Bool} {rest : List Nat}
    (h : isB q fin = true) (f : fin = true → rest = []) : PB (q ++ rest) := by
  match q, h with
  | a :: b :: c :: t, h =>
    simp [isB] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h4⟩ := h
    exact ⟨t ++ rest, rfl, nohd_sound h4 f⟩

theorem isShort_sound {t : List Nat} {fin : Bool} {rest : List Nat}
    (h : isShort t fin = true) (f : fin = true → rest = []) : Short (t ++ rest) := by
  cases t with
  | nil => simp [isShort] at h; exact Or.inl (by simp [f h])
  | cons x u =>
    simp only [isShort, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr (Or.inl ⟨x, u ++ rest, rfl, nohd_sound h f⟩)
    · cases u with
      | nil => simp at h
      | cons y v =>
        simp at h
        obtain ⟨rfl, h2⟩ := h
        exact Or.inr (Or.inr ⟨y, v ++ rest, rfl, nohd_sound h2 f⟩)

theorem isC_sound {q : List Nat} {fin : Bool} {rest : List Nat}
    (h : isC q fin = true) (f : fin = true → rest = []) : PC (q ++ rest) := by
  cases q with
  | nil => simp [isC] at h
  | cons a t =>
    simp [isC] at h
    obtain ⟨⟨rfl, h2⟩, h3⟩ := h
    exact ⟨t ++ rest, rfl, nohd_sound h2 f, isShort_sound h3 f⟩

theorem isCyc_sound {q : List Nat} {fin : Bool} {rest : List Nat}
    (h : isCyc q fin = true) (f : fin = true → rest = []) : Cyc (q ++ rest) := by
  simp only [isCyc, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact Or.inl (isA_sound h f)
  · exact Or.inr (Or.inl (isB_sound h f))
  · exact Or.inr (Or.inr (isC_sound h f))

theorem cutB_sound {d : Nat} {q : List Nat} {fin : Bool} {rest : List Nat}
    (h : cutB d q fin = true) (f : fin = true → rest = []) : Never d (q ++ rest) := by
  cases q with
  | nil => simp [cutB] at h; rw [f h]; exact never_nil d
  | cons a q =>
    by_cases hd : d = 2
    · subst hd
      simp [cutB] at h
      exact cyc_never (isCyc_sound h f)
    · have hd' : d.beq 2 = false := by simpa using hd
      cases q with
      | nil => simp [cutB, hd'] at h
      | cons b t =>
        simp only [cutB, hd', Bool.cond_false, Bool.and_eq_true, nbeq_true] at h
        obtain ⟨⟨rfl, rfl⟩, h3⟩ := h
        apply twos_never _ hd
        cases t with
        | nil => exact Or.inl (by simpa using f h3)
        | cons c t => exact Or.inr (isCyc_sound h3 f)

/-! ### Cutting a string -/

/-- Cut a string, all of it known, at every place the test allows. `cur` is the piece
in hand, last digit first. -/
def pieces (cur : List Nat) : List Nat → List (List Nat)
  | [] => [cur.reverse]
  | x :: q =>
    if cutB (cur.headD 0) (x :: q) true then cur.reverse :: pieces [x] q
    else pieces (x :: cur) q

def atoms : List Nat → List (List Nat)
  | [] => []
  | x :: q => pieces [x] q

theorem lst_rev (l : List Nat) (h : l ≠ []) : lst l.reverse = l.headD 0 := by
  cases l with
  | nil => exact absurd rfl h
  | cons x l => simp [lst_snoc]

theorem pieces_ok (q : List Nat) : ∀ cur, cur ≠ [] →
    (pieces cur q).flatten = cur.reverse ++ q ∧ Chain (pieces cur q) := by
  induction q with
  | nil =>
    intro cur hc
    exact ⟨by simp [pieces], by simpa using hc, never_nil _, trivial⟩
  | cons x q ih =>
    intro cur hc
    by_cases e : cutB (cur.headD 0) (x :: q) true = true
    · obtain ⟨h1, h2⟩ := ih [x] (by simp)
      simp only [pieces, e, ite_true]
      refine ⟨by simp [h1], by simpa using hc, ?_, h2⟩
      rw [h1, lst_rev cur hc]
      have := cutB_sound (rest := []) e (fun _ => rfl)
      simpa using this
    · obtain ⟨h1, h2⟩ := ih (x :: cur) (by simp)
      simp only [pieces, e]
      exact ⟨by simp [h1], h2⟩

theorem atoms_ok (s : List Nat) : (atoms s).flatten = s ∧ Chain (atoms s) := by
  cases s with
  | nil => exact ⟨rfl, trivial⟩
  | cons x q => simpa [atoms] using pieces_ok q [x] (by simp)

/-- Cut a string of which more may follow, at every place the test already allows.
The pieces cut off, and what is left. -/
def strip (cur : List Nat) : List Nat → List (List Nat) × List Nat
  | [] => ([], cur.reverse)
  | x :: q =>
    if cutB (cur.headD 0) (x :: q) false then (cur.reverse :: (strip [x] q).1, (strip [x] q).2)
    else strip (x :: cur) q

def stripAll : List Nat → List (List Nat) × List Nat
  | [] => ([], [])
  | x :: q => strip [x] q

/-- Pieces, each split for ever from all that follows, `R` included. -/
def ChainR : List (List Nat) → List Nat → Prop
  | [], _ => True
  | a :: rest, R => a ≠ [] ∧ Never (lst a) (rest.flatten ++ R) ∧ ChainR rest R

theorem chainR_app (ps1 ps2 : List (List Nat)) (h : ChainR ps1 ps2.flatten) (h2 : Chain ps2) :
    Chain (ps1 ++ ps2) := by
  induction ps1 with
  | nil => exact h2
  | cons a ps1 ih =>
    obtain ⟨ha, hb, hc⟩ := h
    exact ⟨ha, by simpa using hb, ih hc⟩

theorem strip_ok (q : List Nat) : ∀ cur, cur ≠ [] →
    (strip cur q).1.flatten ++ (strip cur q).2 = cur.reverse ++ q ∧
    ∀ rest, ChainR (strip cur q).1 ((strip cur q).2 ++ rest) := by
  induction q with
  | nil =>
    intro cur _
    exact ⟨by simp [strip], fun _ => trivial⟩
  | cons x q ih =>
    intro cur hc
    by_cases e : cutB (cur.headD 0) (x :: q) false = true
    · obtain ⟨h1, h2⟩ := ih [x] (by simp)
      simp only [strip, e, ite_true]
      refine ⟨by simpa using h1, fun rest => ⟨by simpa using hc, ?_, h2 rest⟩⟩
      rw [lst_rev cur hc, ← List.append_assoc, h1]
      have := cutB_sound (rest := rest) e (by simp)
      simpa using this
    · obtain ⟨h1, h2⟩ := ih (x :: cur) (by simp)
      simp only [strip, e]
      exact ⟨by simpa using h1, h2⟩

theorem stripAll_ok (b : List Nat) :
    (stripAll b).1.flatten ++ (stripAll b).2 = b ∧
    ∀ rest, ChainR (stripAll b).1 ((stripAll b).2 ++ rest) := by
  cases b with
  | nil => exact ⟨rfl, fun _ => trivial⟩
  | cons x q => simpa [stripAll] using strip_ok q [x] (by simp)

end LookAndSay
