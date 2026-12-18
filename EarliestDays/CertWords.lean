/-
A block is cut at permanent boundaries. Follow each piece only until it
becomes a named species. Its later atom counts are then exact sums of the
repository's scnt and stot. The auxiliary list of hits is checked, not assumed.
-/
import CertDefs

open LookAndSay
namespace SharpDays

theorem treeAll_sound {t : Tbl} {f : Row → Bool} (h : treeAll t f = true) :
    ∀ r ∈ t.toList, f r = true := by
  induction t with
  | leaf => simp [Tree.toList]
  | node l k v r il ir =>
    change cond (f v) (cond (treeAll l f) (treeAll r f) false) false = true at h
    cases hv : f v <;> simp [hv] at h
    cases hl : treeAll l f <;> simp [hl] at h
    intro x hx
    simp only [Tree.toList,List.mem_append,List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact il hl _ hx
    · exact hv
    · exact ir h _ hx

/-- An actual permanent decomposition with the specified count and total. -/
def Realizes (s : List Nat) (j c t : Nat) : Prop :=
  ∃ is : List Nat, (∀ k ∈ is, k < 94) ∧ s = (is.map species).flatten ∧
    (∀ n, day n s = (is.map (fun k => day n (species k))).flatten) ∧
    cntI j is = c ∧ is.length = t

theorem real_empty (j : Nat) : Realizes [] j 0 0 :=
  ⟨[], by simp, rfl, fun n => day_nil n, rfl, rfl⟩

theorem real_join {s u : List Nat} {j c t d v : Nat}
    (h : Realizes s j c t) (g : Realizes u j d v)
    (e : ∀ n, day n (s ++ u) = day n s ++ day n u) :
    Realizes (s ++ u) j (c+d) (t+v) := by
  obtain ⟨xs,hx,ex,fx,cx,tx⟩ := h
  obtain ⟨ys,hy,ey,fy,cy,ty⟩ := g
  refine ⟨xs ++ ys, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases List.mem_append.mp hk with h | h
    · exact hx _ h
    · exact hy _ h
  · rw [List.map_append, List.flatten_append, ← ex, ← ey]
  · intro n
    rw [List.map_append, List.flatten_append, e n, fx, fy]
  · rw [cntI_append,cx,cy]
  · rw [List.length_append,tx,ty]

theorem split_later (m : Nat) {s u : List Nat} (hs : s ≠ []) (hn : Never (lst s) u) :
    ∀ n, day n (day m s ++ day m u) = day n (day m s) ++ day n (day m u) := by
  intro n
  rw [← split_forever s u hs hn m, ← day_add, split_forever s u hs hn (n+m), day_add, day_add]

theorem real_chain {j m : Nat} (ps : List (List Nat)) (f : List Nat → List Nat)
    (t : Nat) (hc : Chain ps)
    (h : ∀ p ∈ ps, Realizes (day m p) j (num j t (f p)) (card t (f p))) :
    Realizes (day m ps.flatten) j (num j t (ps.flatMap f)) (card t (ps.flatMap f)) := by
  induction ps with
  | nil => simpa [num, card, sumK_eq, day_nil] using real_empty j
  | cons p ps ih =>
    obtain ⟨ne,hn,ch⟩ := hc
    have a := h p (by simp)
    have b := ih ch (fun x hx => h x (by simp [hx]))
    rw [List.flatten_cons, split_forever _ _ ne hn m]
    have r := real_join a b (split_later m ne hn)
    simpa only [List.flatMap_cons,num,card,sumK_eq,List.map_append,List.sum_append] using r

theorem one_hit {i : Nat} (hi : i < 94) (j n t : Nat) :
    Realizes (day (n+t) (species i)) j (num j t [n*100+i]) (card t [n*100+i]) := by
  obtain ⟨is,l,e,d,c,b⟩ := cnt_species (n+t) i hi
  have e1 : (n*100+i)/100 = n := by omega
  have e2 : (n*100+i)%100 = i := by omega
  refine ⟨is,l,e,d,?_,?_⟩ <;> simp [num,card,sumK_eq,e1,e2,c,b]

theorem flat_rec (ps : List (List Nat)) (f : List Nat → List Nat) :
    List.rec [] (fun p _ ih => appK (f p) ih) ps = ps.flatMap f := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change appK (f p) _ = _
    rw [appK_eq, ih, List.flatMap_cons]

theorem hits_zero (s : List Nat) : hits 0 s = (atoms s).flatMap (fun p => [idxK p]) := by
  change List.rec (motive := fun _ => List Nat) [] (fun p _ ih => idxK p :: ih) (atomsK s) = _
  rw [atomsK_eq]
  generalize atoms s = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change idxK p :: _ = _
    rw [ih,List.flatMap_cons]; rfl

theorem hits_succ (s : List Nat) (n : Nat) :
    hits (n+1) s = (atoms s).flatMap (fun p =>
      cond (isSp p) [(n+1)*100 + idxK p] (hits n (look p))) := by
  change List.rec (motive := fun _ => List Nat) [] (fun p _ ih =>
    cond (isSp p) (((n+1)*100 + idxK p) :: ih) (appK (hits n (lookK p)) ih)) (atomsK s) = _
  rw [atomsK_eq]
  generalize atoms s = ps
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change cond (isSp p) (_ :: _) (appK _ _) = _
    rw [ih, List.flatMap_cons, lookK_eq, appK_eq]
    cases isSp p <;> rfl

theorem hit_sound (j t : Nat) : ∀ n s, setS n s = true →
    Realizes (day (n+t) s) j (num j t (hits n s)) (card t (hits n s)) := by
  intro n
  induction n with
  | zero =>
    intro s h
    change allK (atomsK s) isSp = true at h
    rw [atomsK_eq] at h
    obtain ⟨e,hc⟩ := atoms_ok s
    rw [hits_zero]
    conv => arg 1; arg 2; rw [← e]
    apply real_chain _ _ _ hc
    intro p hp
    obtain ⟨hi,eq⟩ := isSp_spec (allK_true h p hp)
    have r := one_hit hi j 0 t
    rw [eq] at r
    simpa only [Nat.zero_mul,Nat.zero_add] using r
  | succ n ih =>
    intro s h
    change allK (atomsK s) (fun p => cond (isSp p) true (setS n (lookK p))) = true at h
    rw [atomsK_eq] at h
    obtain ⟨e,hc⟩ := atoms_ok s
    rw [hits_succ]
    conv => arg 1; arg 2; rw [← e]
    apply real_chain _ _ _ hc
    intro p hp
    have hp' := allK_true h p hp
    cases hs : isSp p with
    | true =>
      obtain ⟨hi,eq⟩ := isSp_spec hs
      have r := one_hit hi j (n+1) t
      rw [eq] at r
      exact r
    | false =>
      simp only [hs,Bool.cond_false,lookK_eq] at hp'
      have e' : n+1+t = (n+t)+1 := by omega
      rw [e',day_succ,← day_look]
      exact ih _ hp'

theorem shape_sound {r : Row} (h : shape r = true) (j t : Nat) :
    Realizes (day (15+t) (decl r.1)) j (num j t r.2.2) (card t r.2.2) := by
  unfold shape at h
  cases hs : setS 15 (decl r.1) with
  | false => simp [hs] at h
  | true =>
    simp only [hs,Bool.cond_true] at h
    rw [← leqK_true _ _ h]
    exact hit_sound j t 15 _ hs

end SharpDays
