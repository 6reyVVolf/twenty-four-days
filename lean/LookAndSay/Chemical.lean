/-
Chemical.lean: every string comes to hold all 92 elements, and from day 51 at the
latest.

Conway's Chemical Theorem says that the descendants of any string but the empty one
and 22 come to involve all 92 common elements at once. `chemical` is that theorem with
a day: from day 51 on. The proof follows `every_string`: two days by argument, seven
by machine, and then the second search (`ChemWalk.lean`), which shows that the pieces
the machine cuts off, taken together, hold all 92 forty-two days later. 2 + 7 + 42 = 51.

No theorem here says that 51 is the least. A program outside Lean says so: the string
22333222112 still has no arsenic on day 50 (see the README).
-/
import LookAndSay.ChemCheck

namespace LookAndSay

/-! ### One piece of a two-day-old string -/

/-- A piece of a two-day-old string, written with 4 for its last number, holds all 92
from forty-nine days on, unless it is the empty string or 22. -/
theorem piece_chem (q : List (Nat × Nat)) (p : Nat) (hp : p = 0 ∨ p = 1)
    (h : accW p 0 q = true) (k : Nat) :
    HoldsI (fun j => j < 92) (day (k + 49) (flat q)) ∨ flat q = [] ∨ flat q = [2, 2] := by
  have hw : walkC FUELC true 0 p 0 (List.replicate 7 (0, 0)) [] = true := by
    rcases hp with rfl | rfl
    · exact chem_start0
    · exact chem_start1
  have R := walkC_sound q FUELC true 0 p 0 (List.replicate 7 (0, 0)) [] hw h
  rw [List.nil_append, machine_day 7 (flat q)] at R
  rcases R with ⟨pm, E, C, H, V⟩ | ⟨_, ht⟩
  · left
    have key := chainI Prod.fst pm 42 (fun x j => x.2.testBit j = true) C H
    rw [← E, ← day_add] at key
    have key2 : HoldsI (fun j => j < 92) (day 49 (flat q)) := by
      apply holdsI_mono _ key
      intro j hj
      exact V j hj (Nat.zero_testBit j)
    have key3 := full_day key2 k
    rw [← day_add] at key3
    exact key3
  · right
    rcases ht with e | e
    · exact Or.inl (day_eq_nil 7 e)
    · exact Or.inr (day_eq_22 7 e)

/-! ### Pieces side by side -/

/-- Strings laid end to end, each a compound of elements and one of them holding all
92: the elements laid end to end hold all 92. -/
theorem joinF (ps : List (List Nat)) (q0 : List Nat) (hq0 : q0 ∈ ps) (hF : Full q0)
    (h : ∀ p ∈ ps, CompoundE p) :
    ∃ es : List (List Nat), ps.flatten = es.flatten ∧ (∀ e ∈ es, Element e) ∧
      (∀ n, (ps.map (day n)).flatten = (es.map (day n)).flatten) ∧ ∀ e ∈ elems, e ∈ es := by
  induction ps with
  | nil => cases hq0
  | cons p ps ih =>
    rcases List.mem_cons.mp hq0 with hq | hq
    · subst hq
      obtain ⟨e1, E1, F1, D1, H1⟩ := hF
      obtain ⟨e2, E2, F2, D2⟩ := joinP_witness Element ps (fun q hq => h q (by simp [hq]))
      refine ⟨e1 ++ e2, ?_, ?_, ?_, ?_⟩
      · simp [E2, ← E1]
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact F1 e he
        · exact F2 e he
      · intro n
        simp [D2, ← D1]
      · intro e he
        exact List.mem_append_left _ (H1 e he)
    · obtain ⟨e1, E1, F1, D1⟩ := h p (by simp)
      obtain ⟨e2, E2, F2, D2, H2⟩ := ih hq (fun q hq' => h q (by simp [hq']))
      refine ⟨e1 ++ e2, ?_, ?_, ?_, ?_⟩
      · simp [E2, ← E1]
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact F1 e he
        · exact F2 e he
      · intro n
        simp [D2, ← D1]
      · intro e he
        exact List.mem_append_right _ (H2 e he)

/-- Pieces that split for ever from one another, each a compound `t` days on and one
of them holding all 92 then: the whole, `t` days on, holds all 92. -/
theorem chain_full (qs : List (List Nat)) (t : Nat) (hc : Chain qs) (q0 : List Nat)
    (hq0 : q0 ∈ qs) (hF : Full (day t q0)) (hall : ∀ q ∈ qs, CompoundE (day t q)) :
    Full (day t qs.flatten) := by
  obtain ⟨es, E, F, D, H⟩ := joinF (qs.map (day t)) (day t q0)
    (List.mem_map.mpr ⟨q0, hq0, rfl⟩) hF (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hall q hq)
  refine ⟨es, ?_, F, ?_, H⟩
  · rw [chain_split qs hc t]
    exact E
  · intro m
    rw [← D m, ← day_add, chain_split qs hc (m + t), List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    simp [day_add]

/-- Hydrogen is a compound on every day: it is 22 for ever. -/
theorem h_compound (t : Nat) : CompoundE (day t [2, 2]) := by
  rw [day_22]
  have h : Element [2, 2] := by
    have := elems4_element (species_mem (by decide : 3 < 94))
    rwa [species_3] at this
  exact single_compound h

/-- Cut the runs of a two-day-old string after each digit that is not 1, 2 or 3, as in
`runs_fine`. The pieces split from one another for ever, and each holds all 92 from
forty-nine days on, unless it is 22. -/
theorem runs_chem (k : Nat) (n : Nat) : ∀ rs p dp, rs.length ≤ n → (p = 0 ∨ p = 1) →
    acc p dp rs = true →
    ∃ qs : List (List Nat), flat rs = qs.flatten ∧ Chain qs ∧
      ∀ q ∈ qs, Full (day (k + 49) q) ∨ q = [2, 2] := by
  induction n with
  | zero =>
    intro rs p dp hl _ _
    have : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨[], rfl, trivial, by simp⟩
  | succ n ih =>
    intro rs p dp hl hp h
    rcases small_split rs with hs | ⟨w, c, M, rest, e, hw, hM⟩
    · -- every digit is 1, 2 or 3: one piece
      cases rs with
      | nil => exact ⟨[], rfl, trivial, by simp⟩
      | cons r rs' =>
        refine ⟨[flat (r :: rs')], by simp, ⟨?_, never_nil _, trivial⟩, ?_⟩
        · obtain ⟨c, d⟩ := r; simp
        · intro q hq
          simp at hq; subst hq
          have A0 := accW_0 _ p dp (acc_small _ p dp hs h)
          rcases piece_chem _ p hp A0 k with h1 | h1 | h1
          · exact Or.inl (holdsI_full (day_D4 (k + 49) (accW_D4 _ p A0)) h1)
          · exfalso
            obtain ⟨c, d⟩ := r
            simp at h1
          · exact Or.inr h1
    · subst e
      obtain ⟨A, B, _, p', hp', h'⟩ := acc_piece w p dp c M rest hp hw hM h
      obtain ⟨qs, E2, C2, F2⟩ := ih rest p' M (by simp at hl; omega) hp' h'
      have NM := small_not hM
      refine ⟨flat (w ++ [(c, M)]) :: qs, ?_, ⟨?_, ?_, C2⟩, ?_⟩
      · have : w ++ (c, M) :: rest = (w ++ [(c, M)]) ++ rest := by simp
        rw [this, flat_app, E2]; rfl
      · rw [flat_app]; simp
      · rw [← E2]
        have LM : lst (flat (w ++ [(c, M)])) = M := by
          rw [flat_app]
          have : flat [(c, M)] = [c] ++ [M] := rfl
          rw [this, ← List.append_assoc]; exact lst_snoc _ _
        rw [LM]
        apply never_big NM
        · rw [← norun4_0 M]; exact acc_norun rest p' M 0 (by omega) h'
        · cases rest with
          | nil => simp
          | cons r' rest' =>
            obtain ⟨c', d'⟩ := r'
            rw [acc_cons] at h'
            simp only [Bool.and_eq_true] at h'
            have dc' := okc_dig h'.1.1
            intro z
            have : c' = M := by simpa using z
            subst this; exact NM dc'
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · left
          have A0 := accW_0 _ p dp A
          rcases piece_chem _ p hp A0 k with h1 | h1 | h1
          · rw [← B, day_sub M (k + 49) _ NM (accW_D4 _ p A0)]
            exact holdsI_full_sub NM (day_D4 (k + 49) (accW_D4 _ p A0)) h1
          · exfalso
            rw [flat_app] at h1
            simp at h1
          · exfalso
            have L4 : lst (flat (w ++ [(c, 4)])) = 4 := by
              rw [flat_app]
              have : flat [(c, 4)] = [c] ++ [4] := rfl
              rw [this, ← List.append_assoc]; exact lst_snoc _ _
            rw [h1] at L4
            exact absurd L4 (by decide)
        · exact F2 q hq

/-! ### The theorem -/

/-- **Conway's Chemical Theorem, with a day.** Take any finite string of natural
numbers but the empty one and 22. From day 51 on (day 0 is the string itself) it is a
compound of elements in which every one of the 92 common elements occurs. -/
theorem chemical (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2, 2]) (n : Nat) (hn : 51 ≤ n) :
    Full (day n u) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 49 + 2 := ⟨n - 51, by omega⟩
  obtain ⟨qs, E, C, F⟩ := runs_chem k (runs (look u)).length (runs (look u)) 1 0
    (Nat.le_refl _) (Or.inr rfl) (day2_acc u)
  have D2 : day 2 u = qs.flatten := by
    show look (look u) = _
    rw [look_flat (look u)]; exact E
  rw [day_add (k + 49) 2 u, D2]
  by_cases hex : ∃ q, q ∈ qs ∧ Full (day (k + 49) q)
  · obtain ⟨q0, hq0, hF⟩ := hex
    apply chain_full qs (k + 49) C q0 hq0 hF
    intro q hq
    rcases F q hq with h | h
    · exact full_compoundE h
    · rw [h]; exact h_compound _
  · exfalso
    have all22 : ∀ q ∈ qs, q = [2, 2] := by
      intro q hq
      rcases F q hq with h | h
      · exact absurd ⟨q, hq, h⟩ hex
      · exact h
    cases qs with
    | nil => exact hu (day_eq_nil 2 (by rw [D2]; rfl))
    | cons a t =>
      have ha := all22 a (by simp)
      subst ha
      cases t with
      | nil => exact h22 (day_eq_22 2 (by rw [D2]; rfl))
      | cons b t' =>
        have hb := all22 b (by simp)
        subst hb
        obtain ⟨_, hn2, _⟩ := C
        exact hn2 0 rfl

/-- In the words of `every_string`: such a string, from day 51 on, is in particular a
compound of elements. -/
theorem chemical_compound (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2, 2]) (n : Nat)
    (hn : 51 ≤ n) : CompoundE (day n u) :=
  full_compoundE (chemical u hu h22 n hn)

end LookAndSay
