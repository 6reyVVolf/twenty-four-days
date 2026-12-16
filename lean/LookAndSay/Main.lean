/-
Main.lean: Conway's Cosmological Theorem for the look-and-say rule, for every string.
-/
import LookAndSay.CheckAll

namespace LookAndSay

/-! ### What the checks say -/

/-- The table is closed: the search succeeds from every state in it. -/
theorem table_ok7 : ∀ e ∈ T7.toList, stOK T7 G7 FUEL e = true := by
  intro e he
  rcases Tree.mem_addParts decs tcParts Tree.leaf e he with h | ⟨part, hp, c, hc, rfl⟩
  · simp [Tree.toList] at h
  · exact allK_true (table_parts part hp) c hc

/-- Each good string is a compound, fifteen days on, of the 92 and the two that end in 4. -/
theorem good_ok7 {a : List Nat} (h : a ∈ G7.toList) : Compound4 (day 15 a) := by
  rcases Tree.mem_addParts decl gcParts Tree.leaf a h with h | ⟨part, hp, c, hc, rfl⟩
  · simp [Tree.toList] at h
  · exact settle_sound 15 _ (allK_true (good_parts part hp) c hc)

/-- Both empty machines are in the table. -/
theorem start_in0 : inTbl T7 ((0, 0) :: List.replicate 7 (0, 0)) [] = true := by
  decide +kernel

theorem start_in1 : inTbl T7 ((1, 0) :: List.replicate 7 (0, 0)) [] = true := by
  decide +kernel

/-! ### The theorem -/

/-- A piece of a two-day-old string, twenty-two days on, is a compound. -/
theorem piece_fine (q : List (Nat × Nat)) (p : Nat) (hp : p = 0 ∨ p = 1)
    (h : accW p 0 q = true) : Compound4 (day 22 (flat q)) := by
  have hin : ((p, 0) :: List.replicate 7 (0, 0), ([] : List Nat)) ∈ T7.toList := by
    apply inTbl_mem
    rcases hp with rfl | rfl
    · exact start_in0
    · exact start_in1
  have D : Decomp G7 (day 7 (flat q)) := by
    rw [← machine_day 7 (flat q)]
    have := all_decomp7 T7 G7 FUEL table_ok7 q.length q p 0 (List.replicate 7 (0, 0)) []
      (Nat.le_refl _) hin h
    simpa using this
  obtain ⟨ps, E, C, F⟩ := D
  have e22 : day 22 (flat q) = day 15 (day 7 (flat q)) := day_add 15 7 _
  rw [e22, E]
  exact chain_compound _ ps 15 C (fun a ha => good_ok7 (isGood_mem (F a ha)))

/-- Cut the runs of a two-day-old string after each digit that is not 1, 2 or 3.
The pieces split from one another for ever, and each, twenty-two days on, is a
compound. -/
theorem runs_fine (n : Nat) : ∀ rs p dp, rs.length ≤ n → (p = 0 ∨ p = 1) →
    acc p dp rs = true →
    ∃ qs : List (List Nat), flat rs = qs.flatten ∧ Chain qs ∧
      ∀ q ∈ qs, CompoundE (day 22 q) := by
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
          exact compound4_E (piece_fine _ p hp (accW_0 _ p dp (acc_small _ p dp hs h)))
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
        · rw [← B]
          have A0 := accW_0 _ p dp A
          rw [day_sub M 22 _ NM (accW_D4 _ p A0)]
          exact compound_sub NM (day_D4 22 (accW_D4 _ p A0)) (piece_fine _ p hp A0)
        · exact F2 q hq

/-- **Conway's Cosmological Theorem.** Take any finite string of natural numbers.
From day 24 on (day 0 is the string itself) it is a compound of the 92 common
elements and the transuranic elements. -/
theorem every_string (u : List Nat) (n : Nat) (hn : 24 ≤ n) : CompoundE (day n u) := by
  obtain ⟨qs, E, C, F⟩ := runs_fine (runs (look u)).length (runs (look u)) 1 0
    (Nat.le_refl _) (Or.inr rfl) (day2_acc u)
  have D2 : day 2 u = qs.flatten := by
    show look (look u) = _
    rw [look_flat (look u)]; exact E
  have C24 : CompoundE (day 22 (day 2 u)) := by
    rw [D2]; exact chain_compound Element qs 22 C F
  have e : n = (n - 24) + 24 := by omega
  rw [e, day_add]
  apply compoundE_day
  have e24 : day 24 u = day 22 (day 2 u) := day_add 22 2 u
  rw [e24]; exact C24

end LookAndSay
