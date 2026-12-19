/-
Restore arbitrary natural-number symbols at the permanent boundaries in a
day-two word. This step also proves that the denominator includes all atoms.
-/
import CertGraph

open LookAndSay
namespace SharpDays
namespace Query

def Paid (q : Query) (s : List Nat) (v : Int) : Prop :=
  ∃ es, Cut s es ∧ v ≤ q.score (occ (species q.j) es) es.length

theorem paid_join {q : Query} {s u : List Nat} {a b : Int} {m : Nat}
    (ne : s ≠ []) (hn : Never (lst s) u)
    (h : q.Paid (day m s) a) (k : q.Paid (day m u) b) :
    q.Paid (day m (s ++ u)) (a+b) := by
  obtain ⟨xs,⟨ex,fx,dx⟩,cx⟩ := h
  obtain ⟨ys,⟨ey,fy,dy⟩,cy⟩ := k
  rw [split_forever s u ne hn]
  refine ⟨xs ++ ys, ⟨?_,?_,?_⟩,?_⟩
  · rw [List.flatten_append,← ex,← ey]
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact fx _ h
    · exact fy _ h
  · intro n
    rw [split_later m ne hn n,dx,dy,List.map_append,List.flatten_append]
  · rw [occ_append,List.length_append,score_add]
    omega

theorem restore_symbol {q : Query} (hj : q.j < 92) {s : List Nat} {v : Int}
    (h : q.Earn s v) (hd : D4 s) {M : Nat} (hm : ¬ Dig M) :
    q.Paid (s.map (sub M)) v := by
  obtain ⟨c,t,⟨is,l,e,d,cc,tt⟩,he⟩ := h
  refine ⟨is.map (fun k => (species k).map (sub M)),⟨?_,?_,?_⟩,?_⟩
  · rw [e,List.map_flatten,List.map_map]; rfl
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact elems4_sub hm (species_mem (l i hi))
  · intro n
    rw [day_sub M n s hm hd, d n,List.map_flatten,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro i hi
    exact (day_sub M n (species i) hm (elems4_D4 (species_mem (l _ hi)))).symm
  · rw [occ_sub hm hj is l,cc,List.length_map,tt]
    exact he

theorem restore_same {q : Query} (hj : q.j < 92) {s : List Nat} {v : Int}
    (h : q.Earn s v) (hd : D4 s) : q.Paid s v := by
  have k := restore_symbol hj h hd not_dig_4
  have e : sub 4 = id := by
    funext m
    unfold sub
    by_cases e : m = 4 <;> simp [e]
  simpa [e] using k

end Query

theorem big_split {p M : Nat} (w rest : Runs) (c : Nat) (hm : ¬ Dig M)
    (h : acc p M rest = true) :
    Never (lst (flat (w ++ [(c,M)]))) (flat rest) := by
  have e : lst (flat (w ++ [(c,M)])) = M := by
    rw [flat_app]
    have e1 : flat [(c,M)] = [c] ++ [M] := rfl
    rw [e1,← List.append_assoc]; exact lst_snoc _ _
  rw [e]
  apply never_big hm
  · rw [← norun4_0 M]; exact acc_norun rest p M 0 (by omega) h
  · cases rest with
    | nil => simp
    | cons r rs =>
      obtain ⟨a,b⟩ := r
      rw [acc_cons] at h
      simp only [Bool.and_eq_true] at h
      intro hz
      have e : a = M := by simpa using hz
      subst a
      exact hm (okc_dig h.1.1)

variable {ts ws : Tbl} {q : Query}

/-- Induction across the outside symbols. Each finite piece is handled by
the seven-level machine. Its outgoing credit is the next incoming credit. -/
theorem runs_paid (hc : treeAll ts (checks ts ws) = true)
    (good : q.Correct ws) (hj : q.j < 92) (n : Nat) :
    ∀ rs p dp a g, rs.length ≤ n → (p = 0 ∨ p = 1) → acc p dp rs = true →
    vertex ts ws a g zeroL [] = true → Accept g rs →
    q.Paid (day (q.days+7) (flat rs)) (q.pay zeroW - q.pay a) := by
  induction n with
  | zero =>
    intro rs p dp a g hl hp h hv ha
    have e : rs = [] := List.length_eq_zero_iff.mp (by omega)
    subst rs
    have f := fits_final good (ending hv ha)
    have z : ([] : List Nat) ++ flushA zeroL [] = [] := by
      rw [List.nil_append,zeroL,machine_day,day_nil]
    rw [z,day_nil] at f
    rw [flat_nil,day_nil]
    exact Query.restore_same hj f (accW_D4 [] p rfl)
  | succ n ih =>
    intro rs p dp a g hl hp h hv ha
    rcases small_split rs with hs | ⟨w,c,M,rest,e,hw,hM⟩
    · have A := accW_0 rs p dp (acc_small rs p dp hs h)
      obtain ⟨b,hb,he⟩ := segment hc good rs [] hs trivial a g zeroL [] hv (by simpa)
      change b = zeroW at hb
      subst b
      simp only [tip,List.append_nil,List.nil_append,zeroL,machine_day,← day_add] at he
      exact Query.restore_same hj he (day_D4 _ (accW_D4 rs p A))
    · subst rs
      obtain ⟨A,B,_,p',hp',h'⟩ := acc_piece w p dp c M rest hp hw hM h
      obtain ⟨b,after,he⟩ := segment hc good w ((c,M)::rest) hw hM a g zeroL [] hv ha
      obtain ⟨g',hb,ha'⟩ := after
      have k := ih rest p' M b g' (by simp at hl; omega) hp' h' hb ha'
      simp only [tip,List.nil_append,zeroL,machine_day,← day_add] at he
      have d := accW_D4 _ p (accW_0 _ p dp A)
      have hm := small_not hM
      have first := Query.restore_symbol hj he (day_D4 _ d) hm
      rw [← day_sub M _ _ hm d,B] at first
      have ne : flat (w ++ [(c,M)]) ≠ [] := by simp [flat_app]
      have z := Query.paid_join ne (big_split w rest c hm h') first k
      have eq : w ++ (c,M)::rest = (w ++ [(c,M)]) ++ rest := by simp
      rw [eq, flat_app]
      rw [show q.pay b - q.pay a + (q.pay zeroW - q.pay b) = q.pay zeroW - q.pay a by omega] at z
      exact z

/-- The final certificate theorem is independent of the supplied tables. -/
theorem certified (hc : treeAll ts (checks ts ws) = true)
    (hl : link ts ws zeroW [] (state initG zeroL []) = true)
    (good : q.Correct ws) (hj : q.j < 92)
    (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) :
    q.Paid (day (q.days+7+2) u) 0 := by
  obtain ⟨a,hv,he⟩ := initial hc hl q
  obtain ⟨es,hcut,hv'⟩ := runs_paid hc good hj (runs (look u)).length (runs (look u)) 1 0 a initG
    (Nat.le_refl _) (Or.inr rfl) (day2_acc u) hv (day2_accept u hu h22)
  have d : day 2 u = flat (runs (look u)) := look_flat (look u)
  rw [day_add (q.days+7) 2,d]
  exact ⟨es,hcut,by omega⟩

end SharpDays
