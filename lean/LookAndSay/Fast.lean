/-
Fast.lean: the same functions again, written for Lean's kernel.

The two tables of the search are checked by the kernel itself, by evaluation, with
no compiled code trusted. The kernel evaluates a function written with a recursor
several times faster, and in much less memory, than the same function written by
pattern matching. So each function that the kernel must run many thousands of
times is written here a second time, with `List.rec` or `casesOn`, and proved
equal to the plain one. Nothing else in the development depends on how these are
written.
-/
import LookAndSay.Machine

namespace LookAndSay

/-! ### Lists -/

noncomputable def appK {α : Type} (a b : List α) : List α :=
  List.rec b (fun x _ ih => x :: ih) a

theorem appK_eq {α : Type} (a b : List α) : appK a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih => show x :: appK a b = _; rw [ih]; rfl

noncomputable def revAppK {α : Type} (a : List α) : List α → List α :=
  List.rec (motive := fun _ => List α → List α) (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc)) a

theorem revAppK_eq {α : Type} (a : List α) : ∀ acc, revAppK a acc = a.reverse ++ acc := by
  induction a with
  | nil => intro acc; rfl
  | cons x a ih => intro acc; show revAppK a (x :: acc) = _; rw [ih]; simp

noncomputable def revK {α : Type} (a : List α) : List α := revAppK a []

theorem revK_eq {α : Type} (a : List α) : revK a = a.reverse := by
  simp [revK, revAppK_eq]

noncomputable def allK {α : Type} (l : List α) (f : α → Bool) : Bool :=
  List.rec true (fun x _ ih => cond (f x) ih false) l

theorem allK_nil {α : Type} (f : α → Bool) : allK [] f = true := rfl
theorem allK_cons {α : Type} (x : α) (l : List α) (f : α → Bool) :
    allK (x :: l) f = cond (f x) (allK l f) false := rfl

theorem allK_true {α : Type} {l : List α} {f : α → Bool} (h : allK l f = true) :
    ∀ x ∈ l, f x = true := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a l ih =>
    rw [allK_cons] at h
    cases fa : f a with
    | false => rw [fa] at h; simp at h
    | true =>
      rw [fa] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fa
      · exact ih h x hx

/-- Are two strings the same? -/
noncomputable def leqK (a : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun b => List.casesOn b true (fun _ _ => false))
    (fun x _ ih b => List.casesOn b false (fun y b' => cond (x.beq y) (ih b') false)) a

theorem leqK_true (a : List Nat) : ∀ b, leqK a b = true → a = b := by
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y b => exact absurd h (by simp [leqK])
  | cons x a ih =>
    intro b h
    cases b with
    | nil => exact absurd h (by simp [leqK])
    | cons y b =>
      have h' : cond (x.beq y) (leqK a b) false = true := h
      cases e : x.beq y with
      | false => rw [e] at h'; simp at h'
      | true =>
        rw [e] at h'
        have : x = y := by simpa using e
        rw [this, ih b h']

/-- Are two lists of levels the same? -/
noncomputable def steqK (a : List (Nat × Nat)) : List (Nat × Nat) → Bool :=
  List.rec (motive := fun _ => List (Nat × Nat) → Bool)
    (fun b => List.casesOn b true (fun _ _ => false))
    (fun x _ ih b =>
      List.casesOn b false
        (fun y b' => cond (x.1.beq y.1) (cond (x.2.beq y.2) (ih b') false) false)) a

theorem steqK_true (a : List (Nat × Nat)) : ∀ b, steqK a b = true → a = b := by
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons y b => exact absurd h (by simp [steqK])
  | cons x a ih =>
    intro b h
    cases b with
    | nil => exact absurd h (by simp [steqK])
    | cons y b =>
      have h' : cond (x.1.beq y.1) (cond (x.2.beq y.2) (steqK a b) false) false = true := h
      cases e1 : x.1.beq y.1 with
      | false => rw [e1] at h'; simp at h'
      | true =>
        rw [e1] at h'
        cases e2 : x.2.beq y.2 with
        | false => rw [e2] at h'; simp at h'
        | true =>
          rw [e2] at h'
          have h1 : x.1 = y.1 := by simpa using e1
          have h2 : x.2 = y.2 := by simpa using e2
          have : x = y := Prod.ext h1 h2
          rw [this, ih b h']

/-! ### The rule -/

noncomputable def sayK (s : List Nat) : Nat → Nat → List Nat :=
  List.rec (motive := fun _ => Nat → Nat → List Nat) (fun c d => [c, d])
    (fun x _ ih c d => cond (x.beq d) (ih (c + 1) d) (c :: d :: ih 1 x)) s

theorem sayK_eq (s : List Nat) : ∀ c d, sayK s c d = say c d s := by
  induction s with
  | nil => intro c d; rfl
  | cons x s ih =>
    intro c d
    show cond (x.beq d) (sayK s (c + 1) d) (c :: d :: sayK s 1 x) = _
    rw [ih, ih]
    by_cases h : x = d
    · subst h; simp [say_cons_same]
    · have h' : x.beq d = false := by simpa using h
      rw [h', say_cons_diff c s h]; rfl

noncomputable def lookK (s : List Nat) : List Nat :=
  List.casesOn s [] (fun x s' => sayK s' 1 x)

theorem lookK_eq (s : List Nat) : lookK s = look s := by
  cases s with
  | nil => rfl
  | cons x s => exact sayK_eq s 1 x

/-! ### The machine -/

/-- Feed `xs` to a level that holds `c` copies of `d`, then empty it: all it says. -/
noncomputable def drainK (xs : List Nat) : Nat → Nat → List Nat :=
  List.rec (motive := fun _ => Nat → Nat → List Nat)
    (fun c d => cond (c.beq 0) [] [c, d])
    (fun x _ ih c d =>
      cond (c.beq 0) (ih 1 x) (cond (x.beq d) (ih (c + 1) d) (c :: d :: ih 1 x))) xs

theorem drainK_eq (xs : List Nat) : ∀ c d,
    drainK xs c d = (feeds1 (c, d) xs).2 ++ flush1 (feeds1 (c, d) xs).1 := by
  induction xs with
  | nil => intro c d; rfl
  | cons x xs ih =>
    intro c d
    show cond (c.beq 0) (drainK xs 1 x)
      (cond (x.beq d) (drainK xs (c + 1) d) (c :: d :: drainK xs 1 x)) = _
    rw [feeds1_cons, ih, ih]
    by_cases hc : c = 0
    · subst hc; rfl
    · have hc' : c.beq 0 = false := by simpa using hc
      rw [hc']
      by_cases hx : x = d
      · subst hx; rw [feed1_same c x hc]; simp
      · have hx' : x.beq d = false := by simpa using hx
        rw [hx', feed1_diff c d x hc hx]; simp

/-- Feed `xs` to a level that holds `c` copies of `d`: its new state, and what it says. -/
noncomputable def feeds1K (xs : List Nat) : Nat → Nat → (Nat × Nat) × List Nat :=
  List.rec (motive := fun _ => Nat → Nat → (Nat × Nat) × List Nat)
    (fun c d => ((c, d), []))
    (fun x _ ih c d =>
      cond (c.beq 0) (ih 1 x)
        (cond (x.beq d) (ih (c + 1) d)
          (Prod.casesOn (motive := fun _ => (Nat × Nat) × List Nat) (ih 1 x)
            (fun st o => (st, c :: d :: o))))) xs

theorem feeds1K_eq (xs : List Nat) : ∀ c d, feeds1K xs c d = feeds1 (c, d) xs := by
  induction xs with
  | nil => intro c d; rfl
  | cons x xs ih =>
    intro c d
    show cond (c.beq 0) (feeds1K xs 1 x)
      (cond (x.beq d) (feeds1K xs (c + 1) d)
        ((feeds1K xs 1 x).1, c :: d :: (feeds1K xs 1 x).2)) = _
    rw [feeds1_cons, ih, ih]
    by_cases hc : c = 0
    · subst hc; rfl
    · have hc' : c.beq 0 = false := by simpa using hc
      rw [hc']
      by_cases hx : x = d
      · subst hx; rw [feed1_same c x hc]; simp
      · have hx' : x.beq d = false := by simpa using hx
        rw [hx', feed1_diff c d x hc hx]; simp

noncomputable def feedLK (sts : List (Nat × Nat)) : List Nat → List (Nat × Nat) × List Nat :=
  List.rec (motive := fun _ => List Nat → List (Nat × Nat) × List Nat)
    (fun xs => ([], xs))
    (fun st _ ih xs =>
      Prod.casesOn (motive := fun _ => List (Nat × Nat) × List Nat) (feeds1K xs st.1 st.2)
        (fun st1 o1 =>
          Prod.casesOn (motive := fun _ => List (Nat × Nat) × List Nat) (ih o1)
            (fun sts2 o2 => (st1 :: sts2, o2)))) sts

theorem feedLK_eq (sts : List (Nat × Nat)) : ∀ xs, feedLK sts xs = feedL sts xs := by
  induction sts with
  | nil => intro xs; rfl
  | cons st rest ih =>
    intro xs
    show ((feeds1K xs st.1 st.2).1 :: (feedLK rest (feeds1K xs st.1 st.2).2).1,
      (feedLK rest (feeds1K xs st.1 st.2).2).2) = _
    rw [feeds1K_eq, ih, feedL_cons]

noncomputable def flushAK (sts : List (Nat × Nat)) : List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun inp => inp)
    (fun st _ ih inp => ih (drainK inp st.1 st.2)) sts

theorem flushAK_eq (sts : List (Nat × Nat)) : ∀ inp, flushAK sts inp = flushA sts inp := by
  induction sts with
  | nil => intro inp; rfl
  | cons st rest ih =>
    intro inp
    show flushAK rest (drainK inp st.1 st.2) = _
    rw [ih, drainK_eq, flushA_cons']

/-! ### The test for a split -/

def nohdK (x : Nat) (t : List Nat) (fin : Bool) : Bool :=
  List.casesOn t fin (fun y _ => cond (y.beq x) false true)

def shortK (t : List Nat) (fin : Bool) : Bool :=
  List.casesOn t fin (fun x u =>
    List.casesOn u fin (fun y v => cond (y.beq x) (nohdK x v fin) true))

def cycK (q : List Nat) (fin : Bool) : Bool :=
  List.casesOn q false (fun a q1 =>
    cond (a.beq 1)
      (List.casesOn q1 false (fun x t =>
        cond (x.beq 1)
          (List.casesOn t false (fun c t' => cond (c.beq 1) (nohdK 1 t' fin) false))
          (nohdK x t fin)))
      (cond (a.beq 3) (cond (nohdK 3 q1 fin) (shortK q1 fin) false) false))

def cutBK (d : Nat) (q : List Nat) (fin : Bool) : Bool :=
  List.casesOn q fin (fun a q1 =>
    cond (d.beq 2) (cycK q fin)
      (cond (a.beq 2)
        (List.casesOn q1 false (fun b t =>
          cond (b.beq 2) (List.casesOn t fin (fun _ _ => cycK t fin)) false))
        false))

theorem nohdK_eq (x : Nat) (t : List Nat) (fin : Bool) : nohdK x t fin = nohd x t fin := by
  cases t with
  | nil => rfl
  | cons y t => show cond (y.beq x) false true = !(y.beq x); cases y.beq x <;> rfl

theorem shortK_eq (t : List Nat) (fin : Bool) : shortK t fin = isShort t fin := by
  cases t with
  | nil => rfl
  | cons x u =>
    cases u with
    | nil => show fin = (nohd x [] fin || false); simp [nohd]
    | cons y v =>
      show cond (y.beq x) (nohdK x v fin) true = (nohd x (y :: v) fin || (y.beq x && nohd x v fin))
      rw [nohdK_eq]
      show _ = ((!(y.beq x)) || (y.beq x && nohd x v fin))
      cases y.beq x <;> simp

theorem cycK_eq (q : List Nat) (fin : Bool) : cycK q fin = isCyc q fin := by
  have e13 : Nat.beq 1 3 = false := rfl
  cases q with
  | nil => rfl
  | cons a q1 =>
    by_cases h1 : a = 1
    · subst h1
      cases q1 with
      | nil => rfl
      | cons x t =>
        cases t with
        | nil =>
          show cond (x.beq 1) false fin =
            (Nat.beq 1 1 && !(x.beq 1) && fin || false || Nat.beq 1 3 && nohd 3 [x] fin && isShort [x] fin)
          rw [e13]
          cases x.beq 1 <;> cases fin <;> rfl
        | cons c t' =>
          show cond (x.beq 1) (cond (c.beq 1) (nohdK 1 t' fin) false) (nohdK x (c :: t') fin) =
            (Nat.beq 1 1 && !(x.beq 1) && nohd x (c :: t') fin ||
              Nat.beq 1 1 && x.beq 1 && c.beq 1 && nohd 1 t' fin ||
              Nat.beq 1 3 && nohd 3 (x :: c :: t') fin && isShort (x :: c :: t') fin)
          rw [e13, nohdK_eq, nohdK_eq]
          generalize nohd 1 t' fin = n1
          generalize nohd x (c :: t') fin = n2
          cases x.beq 1 <;> cases c.beq 1 <;> cases n1 <;> cases n2 <;> rfl
    · have h1' : a.beq 1 = false := by simpa using h1
      have key : isCyc (a :: q1) fin = (a.beq 3 && nohd 3 q1 fin && isShort q1 fin) := by
        cases q1 with
        | nil =>
          show (false || false || a.beq 3 && nohd 3 [] fin && isShort [] fin) = _
          rfl
        | cons x t =>
          cases t with
          | nil =>
            show (a.beq 1 && !(x.beq 1) && nohd x [] fin || false ||
              a.beq 3 && nohd 3 [x] fin && isShort [x] fin) = _
            rw [h1']; rfl
          | cons c t' =>
            show (a.beq 1 && !(x.beq 1) && nohd x (c :: t') fin ||
              a.beq 1 && x.beq 1 && c.beq 1 && nohd 1 t' fin ||
              a.beq 3 && nohd 3 (x :: c :: t') fin && isShort (x :: c :: t') fin) = _
            rw [h1']; rfl
      rw [key]
      show cond (a.beq 1)
          (List.casesOn q1 false (fun x t =>
            cond (x.beq 1)
              (List.casesOn t false (fun c t' => cond (c.beq 1) (nohdK 1 t' fin) false))
              (nohdK x t fin)))
          (cond (a.beq 3) (cond (nohdK 3 q1 fin) (shortK q1 fin) false) false) = _
      rw [h1', nohdK_eq, shortK_eq]
      generalize nohd 3 q1 fin = n
      generalize isShort q1 fin = sh
      cases a.beq 3 <;> cases n <;> cases sh <;> rfl

theorem cutBK_eq (d : Nat) (q : List Nat) (fin : Bool) : cutBK d q fin = cutB d q fin := by
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, t'⟩⟩⟩
  · rfl
  · show cond (d.beq 2) (cycK [a] fin) (cond (a.beq 2) false false) =
      cond (d.beq 2) (isCyc [a] fin) false
    rw [cycK_eq]
    cases d.beq 2 <;> cases a.beq 2 <;> rfl
  · show cond (d.beq 2) (cycK [a, b] fin) (cond (a.beq 2) (cond (b.beq 2) fin false) false) =
      cond (d.beq 2) (isCyc [a, b] fin) (a.beq 2 && b.beq 2 && fin)
    rw [cycK_eq]
    cases d.beq 2 <;> cases a.beq 2 <;> cases b.beq 2 <;> rfl
  · show cond (d.beq 2) (cycK (a :: b :: c :: t') fin)
        (cond (a.beq 2) (cond (b.beq 2) (cycK (c :: t') fin) false) false) =
      cond (d.beq 2) (isCyc (a :: b :: c :: t') fin)
        (a.beq 2 && b.beq 2 && isCyc (c :: t') fin)
    rw [cycK_eq, cycK_eq]
    cases d.beq 2 <;> cases a.beq 2 <;> cases b.beq 2 <;> rfl

/-! ### Cutting -/

noncomputable def piecesK (q : List Nat) : List Nat → List (List Nat) :=
  List.rec (motive := fun _ => List Nat → List (List Nat))
    (fun cur => [revK cur])
    (fun x q ih cur =>
      cond (cutBK (cur.headD 0) (x :: q) true) (revK cur :: ih [x]) (ih (x :: cur))) q

theorem piecesK_eq (q : List Nat) : ∀ cur, piecesK q cur = pieces cur q := by
  induction q with
  | nil => intro cur; show [revK cur] = _; rw [revK_eq]; rfl
  | cons x q ih =>
    intro cur
    show cond (cutBK (cur.headD 0) (x :: q) true) (revK cur :: piecesK q [x])
      (piecesK q (x :: cur)) = _
    rw [cutBK_eq, revK_eq, ih, ih]
    simp only [pieces]
    cases cutB (cur.headD 0) (x :: q) true <;> simp

noncomputable def atomsK (s : List Nat) : List (List Nat) :=
  List.casesOn s [] (fun x q => piecesK q [x])

theorem atomsK_eq (s : List Nat) : atomsK s = atoms s := by
  cases s with
  | nil => rfl
  | cons x q => exact piecesK_eq q [x]

noncomputable def stripK (q : List Nat) : List Nat → List (List Nat) × List Nat :=
  List.rec (motive := fun _ => List Nat → List (List Nat) × List Nat)
    (fun cur => ([], revK cur))
    (fun x q ih cur =>
      cond (cutBK (cur.headD 0) (x :: q) false)
        (Prod.casesOn (motive := fun _ => List (List Nat) × List Nat) (ih [x])
          (fun ps left => (revK cur :: ps, left)))
        (ih (x :: cur))) q

theorem stripK_eq (q : List Nat) : ∀ cur, stripK q cur = strip cur q := by
  induction q with
  | nil => intro cur; show ([], revK cur) = _; rw [revK_eq]; rfl
  | cons x q ih =>
    intro cur
    show cond (cutBK (cur.headD 0) (x :: q) false)
      (revK cur :: (stripK q [x]).1, (stripK q [x]).2) (stripK q (x :: cur)) = _
    rw [cutBK_eq, revK_eq, ih, ih]
    simp only [strip]
    cases cutB (cur.headD 0) (x :: q) false <;> simp

noncomputable def stripAllK (b : List Nat) : List (List Nat) × List Nat :=
  List.casesOn b ([], []) (fun x q => stripK q [x])

theorem stripAllK_eq (b : List Nat) : stripAllK b = stripAll b := by
  cases b with
  | nil => rfl
  | cons x q => exact stripK_eq q [x]

end LookAndSay
