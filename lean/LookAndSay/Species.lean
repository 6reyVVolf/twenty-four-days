/-
Species.lean: which of the 92 elements a compound holds.

`every_string` says that an old string is a compound of elements and does not say
which. This file keeps count of them by number: the ninety-four species of the decay
table (`Lengths.lean`), the 92 as 0 to 91 and the two that end in 4 as 92 and 93. It
has a compound written as a list of species numbers (`HoldsI`); the species that one
species holds `t` days on, as the bits of a number, worked out from the table alone
(`rmask`) and proved right (`rmask_sound`); the same for a string that is not yet
elements but settles into them within some days (`setS`, `covS`, `cov_sound`); and
the fact that a compound which holds all 92 holds them the next day too (`full_look`).

Nothing here is searched for. The search that uses it is in `ChemWalk.lean`.
-/
import LookAndSay.Growth

namespace LookAndSay

/-! ### Compounds written by species number -/

/-- `HoldsI X s`: the string `s` is a compound of species, written by their numbers,
in which species `j` occurs for every `j` that `X` holds of. The numbers are below 94;
the strings they stand for, laid end to end, are `s`; and on every later day `s` is
what those strings have become, each on its own, laid end to end. -/
def HoldsI (X : Nat → Prop) (s : List Nat) : Prop :=
  ∃ is : List Nat, (∀ i ∈ is, i < 94) ∧ s = (is.map species).flatten ∧
    (∀ n, day n s = (is.map (fun i => day n (species i))).flatten) ∧ ∀ j, X j → j ∈ is

theorem holdsI_mono {X Y : Nat → Prop} {s : List Nat} (h : ∀ j, Y j → X j) :
    HoldsI X s → HoldsI Y s := by
  rintro ⟨is, L, E, D, H⟩
  exact ⟨is, L, E, D, fun j hj => H j (h j hj)⟩

/-- Compounds laid end to end: the species lists laid end to end. -/
theorem joinI {ι : Type} (f : ι → List Nat) (ks : List ι) (X : ι → Nat → Prop)
    (h : ∀ k ∈ ks, HoldsI (X k) (f k)) :
    ∃ is : List Nat, (∀ i ∈ is, i < 94) ∧ (ks.map f).flatten = (is.map species).flatten ∧
      (∀ n, ((ks.map f).map (day n)).flatten = (is.map (fun i => day n (species i))).flatten) ∧
      ∀ k ∈ ks, ∀ j, X k j → j ∈ is := by
  induction ks with
  | nil => exact ⟨[], by simp, rfl, fun n => rfl, by simp⟩
  | cons k ks ih =>
    obtain ⟨i1, L1, E1, D1, H1⟩ := h k (by simp)
    obtain ⟨i2, L2, E2, D2, H2⟩ := ih (fun q hq => h q (by simp [hq]))
    refine ⟨i1 ++ i2, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact L1 i hi
      · exact L2 i hi
    · rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ← E1, E2]
    · intro n
      rw [List.map_cons, List.map_cons, List.flatten_cons, List.map_append, List.flatten_append,
        D2 n, ← D1 n]
    · intro q hq j hj
      rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_append_left _ (H1 j hj)
      · exact List.mem_append_right _ (H2 q hq j hj)

/-- Pieces that split for ever from one another, each a compound `t` days on: the
whole, `t` days on, is a compound that holds what each of them holds. -/
theorem chainI {ι : Type} (g : ι → List Nat) (ks : List ι) (t : Nat) (X : ι → Nat → Prop)
    (hc : Chain (ks.map g)) (h : ∀ k ∈ ks, HoldsI (X k) (day t (g k))) :
    HoldsI (fun j => ∃ k ∈ ks, X k j) (day t (ks.map g).flatten) := by
  obtain ⟨is, L, E, D, H⟩ := joinI (fun k => day t (g k)) ks X h
  refine ⟨is, L, ?_, ?_, ?_⟩
  · rw [chain_split _ hc t, List.map_map]; exact E
  · intro m
    rw [← day_add, chain_split _ hc (m + t), ← D m, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    simp [day_add]
  · rintro j ⟨k, hk, hj⟩
    exact H k hk j hj

/-- The same for a plain list of pieces. -/
theorem chainL (ps : List (List Nat)) (t : Nat) (X : List Nat → Nat → Prop) (hc : Chain ps)
    (h : ∀ p ∈ ps, HoldsI (X p) (day t p)) :
    HoldsI (fun j => ∃ p ∈ ps, X p j) (day t ps.flatten) := by
  have := chainI (fun p : List Nat => p) ps t X (by simpa using hc) h
  simpa using this

theorem getD_mem {α : Type} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → l.getD i d ∈ l
  | [], _, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, i + 1, h => by
    have := getD_mem d l i (by simpa using h)
    simpa using Or.inr this

theorem species_mem {i : Nat} (hi : i < 94) : species i ∈ elems4 :=
  getD_mem [] elems4 i (by rw [elems4_length]; exact hi)

/-- A list of strings that are all among the ninety-four is a list of species. -/
theorem idx_of {es : List (List Nat)} (h : ∀ e ∈ es, e ∈ elems4) :
    ∃ is : List Nat, (∀ i ∈ is, i < 94) ∧ es = is.map species := by
  induction es with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons e es ih =>
    obtain ⟨i, hi, he⟩ := mem_getD elems4 [] (h e (by simp))
    rw [elems4_length] at hi
    obtain ⟨is, L, E⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨i :: is, ?_, ?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact hi
      · exact L k hk
    · rw [E, List.map_cons]
      congr 1
      exact he.symm

theorem compound4_holdsI {s : List Nat} (h : Compound4 s) : HoldsI (fun _ => False) s := by
  obtain ⟨es, E, F, D⟩ := h
  obtain ⟨is, L, rfl⟩ := idx_of F
  refine ⟨is, L, E, ?_, fun _ hj => hj.elim⟩
  intro n
  rw [D n, List.map_map]
  rfl

/-! ### What a species holds, some days on, as the bits of a number -/

/-- `f a₁ ||| f a₂ ||| ⋯`, written with a recursor for Lean's kernel. -/
noncomputable def orK {α : Type} (f : α → Nat) (l : List α) : Nat :=
  List.rec 0 (fun a _ ih => f a ||| ih) l

theorem orK_bit {α : Type} (f : α → Nat) (j : Nat) : ∀ l : List α,
    (orK f l).testBit j = true → ∃ a, a ∈ l ∧ (f a).testBit j = true := by
  intro l
  induction l with
  | nil =>
    intro h
    have h' : (0 : Nat).testBit j = true := h
    rw [Nat.zero_testBit] at h'
    exact absurd h' Bool.false_ne_true
  | cons a l ih =>
    intro h
    have h' : (f a ||| orK f l).testBit j = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h1 | h1
    · exact ⟨a, List.mem_cons_self .., h1⟩
    · obtain ⟨b, hb, hf⟩ := ih h1
      exact ⟨b, List.mem_cons_of_mem _ hb, hf⟩

/-- `rmask t i`: bit `j` is set when some chain of `t` steps down the decay table
leads from species `i` to species `j`. Written with a recursor for Lean's kernel. -/
noncomputable def rmask (t : Nat) : Nat → Nat :=
  Nat.rec (fun i => 2 ^ i) (fun _ prev i => orK prev (decayRow i)) t

/-- The table's word is true of the strings: `t` days on, species `i` is a compound
that holds every species whose bit is set in `rmask t i`. -/
theorem rmask_sound : ∀ (t i : Nat), i < 94 →
    HoldsI (fun j => (rmask t i).testBit j = true) (day t (species i)) := by
  intro t
  induction t with
  | zero =>
    intro i hi
    refine ⟨[i], ?_, ?_, ?_, ?_⟩
    · intro k hk
      simp at hk
      omega
    · show species i = ([i].map species).flatten
      simp
    · intro n
      show day n (species i) = _
      simp
    · intro j hj
      have hj' : (2 ^ i).testBit j = true := hj
      rw [Nat.testBit_two_pow] at hj'
      have : i = j := of_decide_eq_true hj'
      simp [this]
  | succ t ih =>
    intro i hi
    obtain ⟨hf, hc⟩ := look_species hi
    have key := chainI species (decayRow i) t (fun k j => (rmask t k).testBit j = true) hc
      (fun k hk => ih k (decayRow_lt hi hk))
    have e : day (t + 1) (species i) = day t ((decayRow i).map species).flatten := by
      rw [day_succ, ← day_look, hf]
    rw [e]
    apply holdsI_mono _ key
    intro j hj
    exact orK_bit (rmask t) j (decayRow i) hj

/-! ### A string that settles into elements -/

/-- The number of the species that the string `p` is, counted from `k` along `l`;
94 if it is none. -/
noncomputable def idxFrom (p : List Nat) (l : List (List Nat)) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 94)
    (fun e _ ih k => cond (leqK p e) k (ih (k + 1))) l

theorem idxFrom_spec (p : List Nat) : ∀ (l : List (List Nat)) (k r : Nat),
    idxFrom p l k = r → r = 94 ∨ (k ≤ r ∧ l.getD (r - k) [] = p) := by
  intro l
  induction l with
  | nil =>
    intro k r h
    exact Or.inl h.symm
  | cons e l ih =>
    intro k r h
    have h' : cond (leqK p e) k (idxFrom p l (k + 1)) = r := h
    cases he : leqK p e with
    | true =>
      rw [he] at h'
      have hk : k = r := h'
      subst hk
      right
      refine ⟨Nat.le_refl _, ?_⟩
      rw [Nat.sub_self, List.getD_cons_zero]
      exact (leqK_true p e he).symm
    | false =>
      rw [he] at h'
      rcases ih (k + 1) r h' with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · right
        refine ⟨by omega, ?_⟩
        have e1 : r - k = (r - (k + 1)) + 1 := by omega
        rw [e1, List.getD_cons_succ]
        exact h2

noncomputable def idxK (p : List Nat) : Nat := idxFrom p elems4 0

theorem idxK_spec {p : List Nat} (h : idxK p < 94) : species (idxK p) = p := by
  rcases idxFrom_spec p elems4 0 (idxK p) rfl with h1 | ⟨_, h2⟩
  · omega
  · rw [Nat.sub_zero] at h2
    exact h2

/-- The string `p` is one of the ninety-four species. -/
noncomputable def isSp (p : List Nat) : Bool := cond (isElemT p) (Nat.blt (idxK p) 94) false

theorem isSp_spec {p : List Nat} (h : isSp p = true) : idxK p < 94 ∧ species (idxK p) = p := by
  unfold isSp at h
  cases he : isElemT p with
  | false => rw [he] at h; exact absurd h Bool.false_ne_true
  | true =>
    rw [he] at h
    have h' : Nat.blt (idxK p) 94 = true := h
    have hlt : idxK p < 94 := by simpa using h'
    exact ⟨hlt, idxK_spec hlt⟩

/-- `setS n s`: cut `s` wherever the test allows; each piece is a species, or its
next day settles in `n - 1` days. It is `settle` of `Search.lean` with species numbers. -/
noncomputable def setS (n : Nat) : List Nat → Bool :=
  Nat.rec (motive := fun _ => List Nat → Bool) (fun s => allK (atomsK s) isSp)
    (fun _ ih s => allK (atomsK s) (fun p => cond (isSp p) true (ih (lookK p)))) n

/-- `covS K n s`: the species that `s` holds on day `n + K`, as bits, when `s` settles
within `n` days: each species is followed down the decay table from the day on which
it is first cut free. -/
noncomputable def covS (K : Nat) (n : Nat) : List Nat → Nat :=
  Nat.rec (motive := fun _ => List Nat → Nat)
    (fun s => orK (fun p => cond (isSp p) (rmask K (idxK p)) 0) (atomsK s))
    (fun n ih s => orK (fun p => cond (isSp p) (rmask (n + 1 + K) (idxK p)) (ih (lookK p)))
      (atomsK s)) n

/-- If `s` settles within `n` days, then on day `n + K` it is a compound that holds
every species whose bit is set in `covS K n s`. -/
theorem cov_sound (K : Nat) : ∀ (n : Nat) (s : List Nat), setS n s = true →
    HoldsI (fun j => (covS K n s).testBit j = true) (day (n + K) s) := by
  intro n
  induction n with
  | zero =>
    intro s h
    have h' : allK (atomsK s) isSp = true := h
    rw [atomsK_eq] at h'
    obtain ⟨h1, h2⟩ := atoms_ok s
    have key := chainL (atoms s) K
      (fun p j => (cond (isSp p) (rmask K (idxK p)) 0).testBit j = true) h2 (by
        intro p hp
        have hs := allK_true h' p hp
        obtain ⟨hi, e⟩ := isSp_spec hs
        have := rmask_sound K (idxK p) hi
        rw [e] at this
        rw [hs]
        exact this)
    rw [h1] at key
    rw [Nat.zero_add]
    apply holdsI_mono _ key
    intro j hj
    have e : covS K 0 s = orK (fun p => cond (isSp p) (rmask K (idxK p)) 0) (atomsK s) := rfl
    rw [e, atomsK_eq] at hj
    exact orK_bit _ j _ hj
  | succ n ih =>
    intro s h
    have h' : allK (atomsK s) (fun p => cond (isSp p) true (setS n (lookK p))) = true := h
    rw [atomsK_eq] at h'
    obtain ⟨h1, h2⟩ := atoms_ok s
    have key := chainL (atoms s) (n + 1 + K)
      (fun p j => (cond (isSp p) (rmask (n + 1 + K) (idxK p)) (covS K n (lookK p))).testBit j = true)
      h2 (by
        intro p hp
        have hp' := allK_true h' p hp
        cases hs : isSp p with
        | true =>
          obtain ⟨hi, e⟩ := isSp_spec hs
          have := rmask_sound (n + 1 + K) (idxK p) hi
          rw [e] at this
          exact this
        | false =>
          rw [hs] at hp'
          have hp'' : setS n (lookK p) = true := hp'
          rw [lookK_eq] at hp''
          have := ih (look p) hp''
          have e : day (n + 1 + K) p = day (n + K) (look p) := by
            have e2 : n + 1 + K = (n + K) + 1 := by omega
            rw [e2, day_succ, day_look]
          rw [e, lookK_eq]
          exact this)
    rw [h1] at key
    apply holdsI_mono _ key
    intro j hj
    have e : covS K (n + 1) s = orK (fun p => cond (isSp p) (rmask (n + 1 + K) (idxK p))
        (covS K n (lookK p))) (atomsK s) := rfl
    rw [e, atomsK_eq] at hj
    exact orK_bit _ j _ hj

/-! ### All 92, and the next day -/

/-- A day on, a compound holds every species that stands in the decay row of a species
it held. -/
theorem holdsI_look {X : Nat → Prop} {s : List Nat} (h : HoldsI X s) :
    HoldsI (fun j' => ∃ j, X j ∧ j' ∈ decayRow j) (look s) := by
  obtain ⟨is, L, E, D, H⟩ := h
  have hk : ∀ k ∈ is, HoldsI (fun j' => j' ∈ decayRow k) (look (species k)) := by
    intro k hk
    obtain ⟨hf, hc⟩ := look_species (L k hk)
    refine ⟨decayRow k, fun j hj => decayRow_lt (L k hk) hj, hf, ?_, fun j hj => hj⟩
    intro n
    rw [hf, chain_split _ hc n, List.map_map]
    rfl
  obtain ⟨is', L', E', D', H'⟩ :=
    joinI (fun k => look (species k)) is (fun k j' => j' ∈ decayRow k) hk
  refine ⟨is', L', ?_, ?_, ?_⟩
  · have e1 : look s = (is.map (fun i => look (species i))).flatten := D 1
    rw [e1]
    exact E'
  · intro n
    have e : day n (look s) = (is.map (fun i => day (n + 1) (species i))).flatten := by
      rw [day_look, ← day_succ]
      exact D (n + 1)
    rw [e, ← D' n, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    show day (n + 1) (species k) = day n (look (species k))
    rw [day_succ, day_look]
  · rintro j' ⟨j, hj, hj'⟩
    exact H' j (H j hj) j' hj'

/-- Each of the 92 stands in the decay row of one of the 92. -/
theorem parents_ok : (List.range 92).all (fun j' =>
    (List.range 92).any (fun j => (decayRow j).contains j')) = true := by
  decide +kernel

/-- A compound that holds all 92 holds all 92 the next day. -/
theorem full_look {s : List Nat} (h : HoldsI (fun j => j < 92) s) :
    HoldsI (fun j => j < 92) (look s) := by
  apply holdsI_mono _ (holdsI_look h)
  intro j' hj'
  have h1 := List.all_eq_true.mp parents_ok j' (List.mem_range.mpr hj')
  obtain ⟨j, hj, hc⟩ := List.any_eq_true.mp h1
  exact ⟨j, List.mem_range.mp hj, by simpa using hc⟩

theorem full_day {s : List Nat} (h : HoldsI (fun j => j < 92) s) :
    ∀ k, HoldsI (fun j => j < 92) (day k s) := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact full_look ih

/-! ### Back to elements -/

/-- **A compound that holds all 92.** The string is elements laid end to end, which
for ever after evolve side by side as they would alone, and every one of the 92
common elements is among them. It is `CompoundE` with one clause more. -/
def Full (s : List Nat) : Prop :=
  ∃ es : List (List Nat), s = es.flatten ∧ (∀ e ∈ es, Element e) ∧
    (∀ n, day n s = (es.map (day n)).flatten) ∧ ∀ e ∈ elems, e ∈ es

theorem full_compoundE {s : List Nat} (h : Full s) : CompoundE s := by
  obtain ⟨es, E, F, D, _⟩ := h
  exact ⟨es, E, F, D⟩

theorem getD_app_left {α : Type} (d : α) : ∀ (l l' : List α) (n : Nat), n < l.length →
    (l ++ l').getD n d = l.getD n d
  | [], _, _, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l, l', n + 1, h => by
    simpa using getD_app_left d l l' n (by simpa using h)

theorem elems_length : elems.length = 92 := by decide +kernel

/-- Each of the 92 is the species of a number below 92. -/
theorem elems_species {e : List Nat} (he : e ∈ elems) : ∃ j, j < 92 ∧ species j = e := by
  obtain ⟨j, hj, h⟩ := mem_getD elems [] he
  refine ⟨j, by rw [elems_length] at hj; exact hj, ?_⟩
  show (elems ++ [Pu 4, Np 4]).getD j [] = e
  rw [getD_app_left [] elems _ j hj]
  exact h

/-- A compound of species that holds all 92, with any number that is not 1, 2 or 3
written for 4, is a compound of elements that holds all 92. -/
theorem holdsI_full_sub {M : Nat} {s : List Nat} (hM : ¬ Dig M) (hD : D4 s)
    (h : HoldsI (fun j => j < 92) s) : Full (s.map (sub M)) := by
  obtain ⟨is, L, E, D, H⟩ := h
  refine ⟨is.map (fun i => (species i).map (sub M)), ?_, ?_, ?_, ?_⟩
  · rw [E, List.map_flatten, List.map_map]
    rfl
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact elems4_sub hM (species_mem (L i hi))
  · intro n
    rw [day_sub M n s hM hD, D n, List.map_flatten, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    show (day n (species i)).map (sub M) = day n ((species i).map (sub M))
    exact (day_sub M n (species i) hM (elems4_D4 (species_mem (L i hi)))).symm
  · intro e he
    obtain ⟨j, hj, rfl⟩ := elems_species he
    have e1 : (species j).map (sub M) = species j := map_sub_id M _ (elems_all_dig he)
    rw [← e1]
    exact List.mem_map.mpr ⟨j, H j hj, rfl⟩

theorem holdsI_full {s : List Nat} (hD : D4 s) (h : HoldsI (fun j => j < 92) s) : Full s := by
  have := holdsI_full_sub not_dig_4 hD h
  have h4 : s.map (sub 4) = s := by
    have e : sub 4 = id := by
      funext x
      unfold sub
      by_cases hx : x = 4 <;> simp [hx]
    rw [e]
    simp
  rwa [h4] at this

end LookAndSay
