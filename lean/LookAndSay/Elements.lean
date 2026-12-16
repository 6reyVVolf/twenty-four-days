/-
Elements.lean: the periodic table. Each element, a day on, is a compound of
elements; so a compound stays a compound.
-/
import LookAndSay.Pieces

namespace LookAndSay

/-- For the search: the 92, and the two transuranic elements that end in 4. -/
def elems4 : List (List Nat) := elems ++ [Pu 4, Np 4]

def isElem (a : List Nat) : Bool := elems.any (fun e => a == e)
def isElem4 (a : List Nat) : Bool := elems4.any (fun e => a == e)

theorem isElem_mem {a : List Nat} (h : isElem a = true) : a ∈ elems := by
  simp only [isElem, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact hb

theorem isElem4_mem {a : List Nat} (h : isElem4 a = true) : a ∈ elems4 := by
  simp only [isElem4, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨b, hb, rfl⟩ := h
  exact hb

/-- A compound of the 92 and the two that end in 4. -/
def Compound4 (s : List Nat) : Prop := CompoundP (fun e => e ∈ elems4) s

def compoundB (s : List Nat) : Bool := (atoms s).all isElem
def compoundB4 (s : List Nat) : Bool := (atoms s).all isElem4

/-- Cut a string wherever the test allows. If every piece passes a test that is
sound for `P`, the string is a `P`-compound. -/
theorem atoms_compound {P : List Nat → Prop} {f : List Nat → Bool}
    (hf : ∀ a, f a = true → P a) {s : List Nat} (h : (atoms s).all f = true) :
    CompoundP P s := by
  obtain ⟨h1, h2⟩ := atoms_ok s
  refine ⟨atoms s, h1.symm, ?_, ?_⟩
  · intro e he; exact hf e (List.all_eq_true.mp h e he)
  · intro n
    have := chain_split _ h2 n
    rw [h1] at this; exact this

theorem compoundB_sound {s : List Nat} (h : compoundB s = true) : Compound s :=
  atoms_compound (fun _ => isElem_mem) h

theorem compoundB4_sound {s : List Nat} (h : compoundB4 s = true) : Compound4 s :=
  atoms_compound (fun _ => isElem4_mem) h

/-- If each `P`-string, a day on, is a `P`-compound, then `P`-compounds stay
`P`-compounds. -/
theorem compoundP_look {P : List Nat → Prop} (hd : ∀ e, P e → CompoundP P (look e))
    {s : List Nat} (h : CompoundP P s) : CompoundP P (look s) := by
  obtain ⟨es, _, F, D⟩ := h
  have e1 : day 1 = look := funext fun s => rfl
  have L1 : look s = (es.map look).flatten := by
    have := D 1
    rw [e1] at this; exact this
  rw [L1]
  apply joinP
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact hd e (F e he)
  · intro n
    rw [← L1, day_look, ← day_succ, D (n + 1), List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp [day_succ, day_look]

theorem compoundP_day {P : List Nat → Prop} (hd : ∀ e, P e → CompoundP P (look e))
    {s : List Nat} (n : Nat) (h : CompoundP P s) : CompoundP P (day n s) := by
  induction n with
  | zero => exact h
  | succ n ih => exact compoundP_look hd ih

/-! ### The periodic table -/

/-- The periodic table: each of the 92, a day on, is a compound of the 92. -/
theorem elems_decay : elems.all (fun e => compoundB (look e)) = true := by
  decide +kernel

/-- The same with the two rows Conway adds, for the number 4. -/
theorem elems4_decay : elems4.all (fun e => compoundB4 (look e)) = true := by
  decide +kernel

theorem compound_look {s : List Nat} (h : Compound s) : Compound (look s) :=
  compoundP_look (fun e he => compoundB_sound (List.all_eq_true.mp elems_decay e he)) h

theorem compound_day {s : List Nat} (n : Nat) (h : Compound s) : Compound (day n s) :=
  compoundP_day (fun e he => compoundB_sound (List.all_eq_true.mp elems_decay e he)) n h

theorem compound4_day {s : List Nat} (n : Nat) (h : Compound4 s) : Compound4 (day n s) :=
  compoundP_day (fun e he => compoundB4_sound (List.all_eq_true.mp elems4_decay e he)) n h

/-! ### With another number for 4 -/

def digb (x : Nat) : Bool := x.beq 1 || x.beq 2 || x.beq 3
def d4b (x : Nat) : Bool := x.beq 1 || x.beq 2 || x.beq 3 || x.beq 4

theorem digb_dig {x : Nat} (h : digb x = true) : Dig x := by
  simp [digb] at h; unfold Dig; omega

theorem d4b_d4 {x : Nat} (h : d4b x = true) : D4d x := by
  simp [d4b] at h; unfold D4d; omega

theorem elems_dig : elems.all (fun e => e.all digb) = true := by
  decide +kernel

theorem elems4_ok : elems4.all (fun e => e.all d4b && norun4 0 0 e) = true := by
  decide +kernel

theorem elems_all_dig {e : List Nat} (he : e ∈ elems) : ∀ x ∈ e, Dig x := by
  intro x hx
  exact digb_dig (List.all_eq_true.mp (List.all_eq_true.mp elems_dig e he) x hx)

theorem elems4_D4 {e : List Nat} (he : e ∈ elems4) : D4 e := by
  have h := List.all_eq_true.mp elems4_ok e he
  simp only [Bool.and_eq_true] at h
  exact ⟨fun x hx => d4b_d4 (List.all_eq_true.mp h.1 x hx), h.2⟩

theorem map_sub_id (M : Nat) (e : List Nat) (h : ∀ x ∈ e, Dig x) : e.map (sub M) = e := by
  induction e with
  | nil => rfl
  | cons x e ih =>
    rw [List.map_cons, sub_dig M (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]

theorem not_dig_4 : ¬ Dig 4 := by unfold Dig; omega

theorem Pu_sub (M : Nat) : (Pu 4).map (sub M) = Pu M := rfl
theorem Np_sub (M : Nat) : (Np 4).map (sub M) = Np M := rfl

theorem Pu4_mem : Pu 4 ∈ elems4 := by simp [elems4]
theorem Np4_mem : Np 4 ∈ elems4 := by simp [elems4]

/-- With `M` for 4, each of the ninety-four is an element. -/
theorem elems4_sub {M : Nat} {e : List Nat} (hM : ¬ Dig M) (he : e ∈ elems4) :
    Element (e.map (sub M)) := by
  rcases List.mem_append.mp he with he | he
  · rw [map_sub_id M e (elems_all_dig he)]; exact Or.inl he
  · simp at he
    rcases he with rfl | rfl
    · exact Or.inr ⟨M, hM, Or.inl (Pu_sub M)⟩
    · exact Or.inr ⟨M, hM, Or.inr (Np_sub M)⟩

theorem compound_sub {M : Nat} {s : List Nat} (hM : ¬ Dig M) (hD : D4 s) (h : Compound4 s) :
    CompoundE (s.map (sub M)) := by
  obtain ⟨es, E, F, D⟩ := h
  refine ⟨es.map (List.map (sub M)), ?_, ?_, ?_⟩
  · rw [E, List.map_flatten]
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact elems4_sub hM (F e he)
  · intro n
    rw [day_sub M n s hM hD, D, List.map_flatten, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    exact (day_sub M n e hM (elems4_D4 (F e he))).symm

theorem elems4_element {e : List Nat} (he : e ∈ elems4) : Element e := by
  have := elems4_sub not_dig_4 he
  have h4 : e.map (sub 4) = e := by
    have : sub 4 = id := by
      funext x; unfold sub; by_cases h : x = 4 <;> simp [h]
    rw [this]; simp
  rwa [h4] at this

theorem compound4_E {s : List Nat} (h : Compound4 s) : CompoundE s :=
  compoundP_mono (fun _ he => elems4_element he) h

theorem element_look {e : List Nat} (h : Element e) : CompoundE (look e) := by
  rcases h with he | ⟨m, hm, rfl | rfl⟩
  · exact compoundP_mono (fun _ hx => Or.inl hx)
      (compoundB_sound (List.all_eq_true.mp elems_decay e he))
  · rw [← Pu_sub m, look_sub m (Pu 4) hm (elems4_D4 Pu4_mem)]
    exact compound_sub hm (look_D4 (elems4_D4 Pu4_mem))
      (compoundB4_sound (List.all_eq_true.mp elems4_decay _ Pu4_mem))
  · rw [← Np_sub m, look_sub m (Np 4) hm (elems4_D4 Np4_mem)]
    exact compound_sub hm (look_D4 (elems4_D4 Np4_mem))
      (compoundB4_sound (List.all_eq_true.mp elems4_decay _ Np4_mem))

theorem compoundE_day {s : List Nat} (n : Nat) (h : CompoundE s) : CompoundE (day n s) :=
  compoundP_day (fun _ he => element_look he) n h

end LookAndSay
