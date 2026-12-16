/-
Search.lean: the search over pieces of two-day-old strings, and the proof of what
it means when the search succeeds. The two tables are parameters here; nothing is
assumed of them but what is checked.

The functions here are run by Lean's kernel, so they are written with recursors
(see Fast.lean). Each is followed by the facts about it that the proofs use.
-/
import LookAndSay.Elements
import LookAndSay.Fast

namespace LookAndSay

/-! ### A search tree, to look things up by number -/

inductive Tree (α : Type) where
  | leaf : Tree α
  | node (l : Tree α) (k : Nat) (v : α) (r : Tree α) : Tree α

namespace Tree

variable {α β : Type}

noncomputable def find (t : Tree α) (x : Nat) : Option α :=
  Tree.rec (motive := fun _ => Option α) none
    (fun _ k v _ ihl ihr => cond (x.blt k) ihl (cond (k.blt x) ihr (some v))) t

theorem find_node (l : Tree α) (k : Nat) (v : α) (r : Tree α) (x : Nat) :
    (node l k v r).find x = cond (x.blt k) (l.find x) (cond (k.blt x) (r.find x) (some v)) :=
  rfl

noncomputable def insert (t : Tree α) : Nat → α → Tree α :=
  Tree.rec (motive := fun _ => Nat → α → Tree α) (fun x a => node leaf x a leaf)
    (fun l k v r ihl ihr x a =>
      cond (x.blt k) (node (ihl x a) k v r)
        (cond (k.blt x) (node l k v (ihr x a)) (node l k v r))) t

theorem insert_leaf (x : Nat) (a : α) : (leaf : Tree α).insert x a = node leaf x a leaf := rfl

theorem insert_node (l : Tree α) (k : Nat) (v : α) (r : Tree α) (x : Nat) (a : α) :
    (node l k v r).insert x a =
      cond (x.blt k) (node (l.insert x a) k v r)
        (cond (k.blt x) (node l k v (r.insert x a)) (node l k v r)) := rfl

/-- Everything stored in the tree. -/
def toList : Tree α → List α
  | leaf => []
  | node l _ v r => l.toList ++ v :: r.toList

theorem find_mem {t : Tree α} {x : Nat} {v : α} (h : t.find x = some v) : v ∈ t.toList := by
  induction t with
  | leaf => exact absurd h (by simp [find])
  | node l k w r ihl ihr =>
    rw [find_node] at h
    simp only [toList, List.mem_append, List.mem_cons]
    cases h1 : x.blt k with
    | true => rw [h1] at h; exact Or.inl (ihl h)
    | false =>
      rw [h1] at h
      cases h2 : k.blt x with
      | true => rw [h2] at h; exact Or.inr (Or.inr (ihr h))
      | false =>
        rw [h2] at h
        simp at h
        exact Or.inr (Or.inl h.symm)

theorem mem_insert {t : Tree α} {x : Nat} {a v : α} (h : v ∈ (t.insert x a).toList) :
    v = a ∨ v ∈ t.toList := by
  induction t with
  | leaf => rw [insert_leaf] at h; simp [toList] at h; exact Or.inl h
  | node l k w r ihl ihr =>
    rw [insert_node] at h
    simp only [toList, List.mem_append, List.mem_cons]
    cases h1 : x.blt k with
    | true =>
      rw [h1] at h
      simp only [Bool.cond_true, toList, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · rcases ihl h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    | false =>
      rw [h1] at h
      cases h2 : k.blt x with
      | true =>
        rw [h2] at h
        simp only [Bool.cond_true, Bool.cond_false, toList, List.mem_append, List.mem_cons] at h
        rcases h with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases ihr h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr h))
      | false =>
        rw [h2] at h
        simp only [Bool.cond_false, toList, List.mem_append, List.mem_cons] at h
        exact Or.inr h

/-- Put each `x` of a list into a tree, as `f x` under the number `key x`. -/
noncomputable def addAll (key : β → Nat) (f : β → α) (xs : List β) : Tree α → Tree α :=
  List.rec (motive := fun _ => Tree α → Tree α) (fun t => t)
    (fun x _ ih t => ih (t.insert (key x) (f x))) xs

theorem mem_addAll (key : β → Nat) (f : β → α) (xs : List β) : ∀ (t : Tree α) (v : α),
    v ∈ (addAll key f xs t).toList → v ∈ t.toList ∨ ∃ x ∈ xs, v = f x := by
  induction xs with
  | nil => intro t v h; exact Or.inl h
  | cons x xs ih =>
    intro t v h
    have h' : v ∈ (addAll key f xs (t.insert (key x) (f x))).toList := h
    rcases ih _ v h' with h | ⟨y, hy, e⟩
    · rcases mem_insert h with h | h
      · exact Or.inr ⟨x, by simp, h⟩
      · exact Or.inl h
    · exact Or.inr ⟨y, by simp [hy], e⟩

/-- The same for a list of lists of numbers, each number stored with what it decodes to. -/
noncomputable def addParts (f : Nat → α) (parts : List (List Nat)) : Tree α → Tree α :=
  List.rec (motive := fun _ => Tree α → Tree α) (fun t => t)
    (fun part _ ih t => ih (addAll (fun c => c) f part t)) parts

theorem mem_addParts (f : Nat → α) (parts : List (List Nat)) : ∀ (t : Tree α) (v : α),
    v ∈ (addParts f parts t).toList →
      v ∈ t.toList ∨ ∃ part ∈ parts, ∃ c ∈ part, v = f c := by
  induction parts with
  | nil => intro t v h; exact Or.inl h
  | cons part parts ih =>
    intro t v h
    have h' : v ∈ (addParts f parts (addAll (fun c => c) f part t)).toList := h
    rcases ih _ v h' with h | ⟨q, hq, c, hc, e⟩
    · rcases mem_addAll _ f part t v h with h | ⟨c, hc, e⟩
      · exact Or.inl h
      · exact Or.inr ⟨part, by simp, c, hc, e⟩
    · exact Or.inr ⟨q, by simp [hq], c, hc, e⟩

end Tree

/-! ### Numbers for strings and for states -/

/- Nothing is assumed of these numbers, and nothing is proved of them. A table stores
each thing whole and compares it on the way out, so a bad number can only make a
check fail. -/

/-- A state of the search: the grammar's `(p, dp)`, then seven levels of the machine,
and the digits said by the top level but not yet cut off. -/
abbrev St := List (Nat × Nat) × List Nat

/-- A string as a number: its digits in base 8, after a leading 1. -/
noncomputable def encl (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun acc => acc)
    (fun x _ ih acc => ih (acc * 8 + x)) l 1

noncomputable def flatK (rs : List (Nat × Nat)) : List Nat :=
  List.rec [] (fun r _ ih => r.1 :: r.2 :: ih) rs

noncomputable def encs (sts : List (Nat × Nat)) (l : List Nat) : Nat :=
  encl (appK (flatK sts) l)

noncomputable def digits8 (fuel : Nat) : Nat → List Nat → List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ acc => acc)
    (fun _ ih n acc => cond (n.ble 1) acc (ih (n / 8) (n % 8 :: acc))) fuel

/-- The string that a number stands for. -/
noncomputable def decl (n : Nat) : List Nat := digits8 200 n []

noncomputable def unflat (k : Nat) : List Nat → St :=
  Nat.rec (motive := fun _ => List Nat → St) (fun l => ([], l))
    (fun _ ih l =>
      List.casesOn (motive := fun _ => St) l ([], l) (fun c l1 =>
        List.casesOn (motive := fun _ => St) l1 ([], l) (fun d l2 =>
          Prod.casesOn (motive := fun _ => St) (ih l2) (fun a b => ((c, d) :: a, b))))) k

/-- The state that a number stands for. -/
noncomputable def decs (n : Nat) : St := unflat 8 (decl n)

/-! ### Good strings, and the table of states -/

noncomputable def isGood (G : Tree (List Nat)) (a : List Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (G.find (encl a)) false (fun b => leqK a b)

noncomputable def allGood (G : Tree (List Nat)) (ps : List (List Nat)) : Bool :=
  allK ps (isGood G)

theorem isGood_mem {G : Tree (List Nat)} {a : List Nat} (h : isGood G a = true) :
    a ∈ G.toList := by
  unfold isGood at h
  cases f : G.find (encl a) with
  | none => rw [f] at h; exact absurd h Bool.false_ne_true
  | some b =>
    rw [f] at h
    have : a = b := leqK_true a b h
    subst this
    exact Tree.find_mem f

noncomputable def inTbl (T : Tree St) (sts : List (Nat × Nat)) (left : List Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (T.find (encs sts left)) false
    (fun e => cond (steqK sts e.1) (leqK left e.2) false)

theorem inTbl_mem {T : Tree St} {sts : List (Nat × Nat)} {left : List Nat}
    (h : inTbl T sts left = true) : (sts, left) ∈ T.toList := by
  unfold inTbl at h
  cases f : T.find (encs sts left) with
  | none => rw [f] at h; exact absurd h Bool.false_ne_true
  | some e =>
    rw [f] at h
    obtain ⟨e1, e2⟩ := e
    have h' : cond (steqK sts e1) (leqK left e2) false = true := h
    cases s1 : steqK sts e1 with
    | false => rw [s1] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [s1] at h'
      have a1 := steqK_true sts e1 s1
      have a2 := leqK_true left e2 h'
      subst a1; subst a2
      exact Tree.find_mem f

/-- A string cut into good strings, each split for ever from the rest. -/
def Decomp (G : Tree (List Nat)) (w : List Nat) : Prop :=
  ∃ ps : List (List Nat), w = ps.flatten ∧ Chain ps ∧ ∀ a ∈ ps, isGood G a = true

theorem atoms_decomp {G : Tree (List Nat)} {s : List Nat} (h : allGood G (atoms s) = true) :
    Decomp G s := by
  obtain ⟨h1, h2⟩ := atoms_ok s
  exact ⟨atoms s, h1.symm, h2, allK_true h⟩

/-! ### The search -/

/-- The runs a seed can go on with: count and digit both 1, 2 or 3. -/
def cds : List (Nat × Nat) := [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]

theorem in_cds {c d : Nat} (hc : Dig c) (hd : Dig d) : (c, d) ∈ cds := by
  unfold Dig at hc hd
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> simp [cds]

theorem in_123 {c : Nat} (hc : Dig c) : c ∈ [1, 2, 3] := by
  unfold Dig at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- If the seed ends here, what is still to come must cut into good strings. The
same if it ends with one more run whose digit is 4. -/
noncomputable def endsK (G : Tree (List Nat)) (p : Nat) (lv : List (Nat × Nat))
    (buf : List Nat) : Bool :=
  cond (allGood G (atomsK (appK buf (flushAK lv []))))
    (allK [1, 2, 3] fun c =>
      cond (okc p c) (allGood G (atomsK (appK buf (flushAK lv [c, 4])))) true)
    false

theorem endsK_end {G : Tree (List Nat)} {p : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : endsK G p lv buf = true) : allGood G (atoms (buf ++ flushA lv [])) = true := by
  unfold endsK at h
  rw [atomsK_eq, appK_eq, flushAK_eq] at h
  cases e : allGood G (atoms (buf ++ flushA lv [])) with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true => rfl

theorem endsK_end4 {G : Tree (List Nat)} {p : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : endsK G p lv buf = true) {c : Nat} (hc : okc p c = true) :
    allGood G (atoms (buf ++ flushA lv [c, 4])) = true := by
  unfold endsK at h
  cases e : allGood G (atomsK (appK buf (flushAK lv []))) with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true =>
    rw [e] at h
    simp only [Bool.cond_true] at h
    have h2 := allK_true h c (in_123 (okc_dig hc))
    simp only [hc, Bool.cond_true] at h2
    rw [atomsK_eq, appK_eq, flushAK_eq] at h2
    exact h2

/-- If the seed goes on by a run `(c, d)`: either the new output can be cut, the
pieces are good and the state left is in the table; or go one run further, with
`rec`. -/
noncomputable def stepK (T : Tree St) (G : Tree (List Nat))
    (rec : Nat → Nat → List (Nat × Nat) → List Nat → Bool)
    (p dp : Nat) (lv : List (Nat × Nat)) (buf : List Nat) (cd : Nat × Nat) : Bool :=
  cond (okc p cd.1 && !(cd.2.beq dp))
    (Prod.casesOn (motive := fun _ => Bool) (feedLK lv [cd.1, cd.2]) fun lv' out =>
      Prod.casesOn (motive := fun _ => Bool) (stripAllK (appK buf out)) fun ps left =>
        List.casesOn (motive := fun _ => Bool) ps (rec (nxt p cd.1) cd.2 lv' left)
          (fun _ _ => cond (allGood G ps) (inTbl T ((nxt p cd.1, cd.2) :: lv') left) false))
    true

theorem stepK_true {T : Tree St} {G : Tree (List Nat)}
    {rec : Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat} {c d : Nat}
    (h : stepK T G rec p dp lv buf (c, d) = true) (hc : okc p c = true) (hne : d ≠ dp) :
    ((stripAll (buf ++ (feedL lv [c, d]).2)).1 = [] ∧
      rec (nxt p c) d (feedL lv [c, d]).1 (buf ++ (feedL lv [c, d]).2) = true) ∨
    ((stripAll (buf ++ (feedL lv [c, d]).2)).1 ≠ [] ∧
      allGood G (stripAll (buf ++ (feedL lv [c, d]).2)).1 = true ∧
      inTbl T ((nxt p c, d) :: (feedL lv [c, d]).1)
        (stripAll (buf ++ (feedL lv [c, d]).2)).2 = true) := by
  have hne' : d.beq dp = false := by simpa using hne
  have h' : cond (okc p c && !(d.beq dp))
      (List.casesOn (motive := fun _ => Bool) (stripAllK (appK buf (feedLK lv [c, d]).2)).1
        (rec (nxt p c) d (feedLK lv [c, d]).1 (stripAllK (appK buf (feedLK lv [c, d]).2)).2)
        (fun _ _ => cond (allGood G (stripAllK (appK buf (feedLK lv [c, d]).2)).1)
          (inTbl T ((nxt p c, d) :: (feedLK lv [c, d]).1)
            (stripAllK (appK buf (feedLK lv [c, d]).2)).2) false))
      true = true := h
  rw [hc, hne', feedLK_eq, appK_eq, stripAllK_eq] at h'
  have S1 := (stripAll_ok (buf ++ (feedL lv [c, d]).2)).1
  generalize stripAll (buf ++ (feedL lv [c, d]).2) = s at h' S1 ⊢
  obtain ⟨ps, left⟩ := s
  cases ps with
  | nil =>
    have e : left = buf ++ (feedL lv [c, d]).2 := by simpa using S1
    subst e
    exact Or.inl ⟨rfl, h'⟩
  | cons q ps =>
    have h'' : cond (allGood G (q :: ps))
        (inTbl T ((nxt p c, d) :: (feedL lv [c, d]).1) left) false = true := h'
    cases g : allGood G (q :: ps) with
    | false => rw [g] at h''; exact absurd h'' Bool.false_ne_true
    | true => rw [g] at h''; exact Or.inr ⟨by simp, rfl, h''⟩

noncomputable def walkBody (T : Tree St) (G : Tree (List Nat))
    (rec : Nat → Nat → List (Nat × Nat) → List Nat → Bool)
    (p dp : Nat) (lv : List (Nat × Nat)) (buf : List Nat) : Bool :=
  cond (endsK G p lv buf) (allK cds (stepK T G rec p dp lv buf)) false

theorem walkBody_ends {T : Tree St} {G : Tree (List Nat)}
    {rec : Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : walkBody T G rec p dp lv buf = true) : endsK G p lv buf = true := by
  unfold walkBody at h
  cases e : endsK G p lv buf with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true => rfl

theorem walkBody_step {T : Tree St} {G : Tree (List Nat)}
    {rec : Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : walkBody T G rec p dp lv buf = true) {c d : Nat} (hc : Dig c) (hd : Dig d) :
    stepK T G rec p dp lv buf (c, d) = true := by
  unfold walkBody at h
  rw [walkBody_ends h] at h
  simp only [Bool.cond_true] at h
  exact allK_true h (c, d) (in_cds hc hd)

/-- The search, `fuel` runs deep. -/
noncomputable def walk7 (T : Tree St) (G : Tree (List Nat)) (fuel : Nat) :
    Nat → Nat → List (Nat × Nat) → List Nat → Bool :=
  Nat.rec (walkBody T G (fun _ _ _ _ => false)) (fun _ ih => walkBody T G ih) fuel

theorem walk7_rec (T : Tree St) (G : Tree (List Nat)) (fuel : Nat) :
    ∃ rec, walk7 T G fuel = walkBody T G rec ∧
      ∀ p dp lv buf, rec p dp lv buf = true → ∃ f, walk7 T G f p dp lv buf = true := by
  cases fuel with
  | zero => exact ⟨fun _ _ _ _ => false, rfl, fun _ _ _ _ h => absurd h Bool.false_ne_true⟩
  | succ f => exact ⟨walk7 T G f, rfl, fun _ _ _ _ h => ⟨f, h⟩⟩

theorem walk7_sound (T : Tree St) (G : Tree (List Nat)) (rs : List (Nat × Nat)) :
    ∀ fuel p dp lv buf, walk7 T G fuel p dp lv buf = true → accW p dp rs = true →
    (∀ rs2 p2 dp2 lv2 l2, rs2.length < rs.length → ((p2, dp2) :: lv2, l2) ∈ T.toList →
        accW p2 dp2 rs2 = true → Decomp G (l2 ++ flushA lv2 (flat rs2))) →
    Decomp G (buf ++ flushA lv (flat rs)) := by
  induction rs with
  | nil =>
    intro fuel p dp lv buf h _ _
    obtain ⟨rec, e, _⟩ := walk7_rec T G fuel
    rw [e] at h
    exact atoms_decomp (endsK_end (walkBody_ends h))
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro fuel p dp lv buf h hA hO
    obtain ⟨rec, e, hrec⟩ := walk7_rec T G fuel
    rw [e] at h
    rw [accW_cons] at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨hc, hA⟩ := hA
    by_cases hd4 : d = 4
    · -- the last run, whose digit is 4
      subst hd4
      simp at hA
      subst hA
      exact atoms_decomp (endsK_end4 (walkBody_ends h) hc)
    · have hd4' : d.beq 4 = false := by simpa using hd4
      rw [hd4'] at hA
      simp only [Bool.cond_false, Bool.and_eq_true] at hA
      obtain ⟨⟨hs, hdp⟩, hA3⟩ := hA
      have hne : d ≠ dp := by simpa using hdp
      have hflat : buf ++ flushA lv (flat ((c, d) :: rs)) =
          (buf ++ (feedL lv [c, d]).2) ++ flushA (feedL lv [c, d]).1 (flat rs) := by
        rw [flat_cons]
        have : c :: d :: flat rs = [c, d] ++ flat rs := rfl
        rw [this, flushA_app, List.append_assoc]
      rw [hflat]
      rcases stepK_true (walkBody_step h (okc_dig hc) ((small_dig d).mp hs)) hc hne with
        ⟨_, hr⟩ | ⟨_, hg, ht⟩
      · obtain ⟨f, hf⟩ := hrec _ _ _ _ hr
        apply ih f _ _ _ _ hf hA3
        intro rs2 p2 dp2 lv2 l2 hl hin hacc
        exact hO rs2 p2 dp2 lv2 l2 (by simp; omega) hin hacc
      · obtain ⟨ps2, E2, C2, F2⟩ :=
          hO rs _ _ _ _ (by simp) (inTbl_mem ht) hA3
        obtain ⟨S1, S2⟩ := stripAll_ok (buf ++ (feedL lv [c, d]).2)
        refine ⟨(stripAll (buf ++ (feedL lv [c, d]).2)).1 ++ ps2, ?_, ?_, ?_⟩
        · rw [List.flatten_append, ← E2, ← List.append_assoc, S1]
        · apply chainR_app _ _ _ C2
          rw [← E2]; exact S2 _
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact allK_true hg a ha
          · exact F2 a ha

noncomputable def stOK (T : Tree St) (G : Tree (List Nat)) (fuel : Nat) (e : St) : Bool :=
  List.casesOn (motive := fun _ => Bool) e.1 false
    (fun pd lv => walk7 T G fuel pd.1 pd.2 lv e.2)

/-- If the search succeeds from every state in the table, then from any state in
the table, fed any seed the grammar allows, the machine's output cuts into good
strings. -/
theorem all_decomp7 (T : Tree St) (G : Tree (List Nat)) (fuel : Nat)
    (tableOK : ∀ e ∈ T.toList, stOK T G fuel e = true) (n : Nat) :
    ∀ rs p dp lv l, rs.length ≤ n → ((p, dp) :: lv, l) ∈ T.toList → accW p dp rs = true →
    Decomp G (l ++ flushA lv (flat rs)) := by
  induction n with
  | zero =>
    intro rs p dp lv l hl hin hA
    apply walk7_sound T G rs fuel p dp lv l (tableOK _ hin) hA
    intro rs2 _ _ _ _ hl2; omega
  | succ n ih =>
    intro rs p dp lv l hl hin hA
    apply walk7_sound T G rs fuel p dp lv l (tableOK _ hin) hA
    intro rs2 p2 dp2 lv2 l2 hl2 hin2 hA2
    exact ih rs2 p2 dp2 lv2 l2 (by omega) hin2 hA2

/-! ### Good strings become compounds -/

theorem single_compound {P : List Nat → Prop} {e : List Nat} (h : P e) : CompoundP P e :=
  ⟨[e], by simp, by simpa using h, fun n => by simp⟩

/-- The 92 and the two that end in 4, in a tree. -/
noncomputable def E4 : Tree (List Nat) := Tree.addAll encl (fun e => e) elems4 Tree.leaf

noncomputable def isElemT (a : List Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (E4.find (encl a)) false (fun b => leqK a b)

theorem isElemT_mem {a : List Nat} (h : isElemT a = true) : a ∈ elems4 := by
  have h1 : a ∈ E4.toList := isGood_mem (G := E4) h
  rcases Tree.mem_addAll encl (fun e => e) elems4 Tree.leaf a h1 with h2 | ⟨x, hx, e⟩
  · simp [Tree.toList] at h2
  · subst e; exact hx

/-- `settle n s`: cut `s` wherever the test allows; each piece is an element, or its
next day settles in `n - 1` days. -/
noncomputable def settle (n : Nat) : List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Bool) (fun s => allK (atomsK s) isElemT)
    (fun _ ih s => allK (atomsK s) (fun p => cond (isElemT p) true (ih (lookK p)))) n

theorem settle_sound : ∀ (n : Nat) (s : List Nat), settle n s = true → Compound4 (day n s) := by
  intro n
  induction n with
  | zero =>
    intro s h
    have h' : allK (atomsK s) isElemT = true := h
    rw [atomsK_eq] at h'
    obtain ⟨h1, h2⟩ := atoms_ok s
    refine ⟨atoms s, h1.symm, fun e he => isElemT_mem (allK_true h' e he), ?_⟩
    intro m
    have := chain_split _ h2 m
    rw [h1] at this; exact this
  | succ n ih =>
    intro s h
    have h' : allK (atomsK s) (fun p => cond (isElemT p) true (settle n (lookK p))) = true := h
    rw [atomsK_eq] at h'
    obtain ⟨h1, h2⟩ := atoms_ok s
    have := chain_compound (fun e => e ∈ elems4) (atoms s) (n + 1) h2 (by
      intro p hp
      have hp' := allK_true h' p hp
      cases e : isElemT p with
      | true => exact compound4_day (n + 1) (single_compound (isElemT_mem e))
      | false =>
        simp only [e, Bool.cond_false] at hp'
        rw [lookK_eq] at hp'
        rw [day_succ, ← day_look]; exact ih _ hp')
    rw [h1] at this; exact this

end LookAndSay
