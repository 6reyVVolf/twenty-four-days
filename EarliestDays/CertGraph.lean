/-
Local graph conditions imply statements for arbitrary finite sequences of runs.
The final run of one piece may carry an arbitrary outside value. It is kept as
a 4 until that piece has been verified. Its original value is restored later.
-/
import CertInput
import CertScore
open LookAndSay
namespace SharpDays

variable {ts ws : Tbl}

theorem link_sound (hc : treeAll ts (checks ts ws) = true)
    {a : Nat} {ps : List (List Nat)} {g : G} {lv : Levels} {buf : List Nat}
    (h : link ts ws a ps (state g lv buf) = true) :
    ∃ b, vertex ts ws b g lv buf = true ∧ fits ws ps a b = true := by
  generalize hs : state g lv buf = st at h
  unfold link at h
  cases e : ts.find (encs st.1 st.2) with
  | none => simp [e] at h
  | some r =>
    rw [e] at h
    change cond (steqK st.1 (restore r).1)
      (cond (leqK st.2 (restore r).2) (fits ws ps a r.2.1) false) false = true at h
    obtain ⟨h0,h1⟩ := andc h
    obtain ⟨h2,h3⟩ := andc h1
    have he : st = restore r := Prod.ext (steqK_true _ _ h0) (leqK_true _ _ h2)
    have h4 := treeAll_sound hc _ (Tree.find_mem e)
    unfold checks at h4
    rw [← he, ← hs] at h4
    exact ⟨r.2.1, h4, h3⟩

variable {g : G} {a : Nat} {lv : Levels} {buf : List Nat}

theorem ending (h : vertex ts ws a g lv buf = true) (e : endG g = true) :
    fits ws (atoms (buf ++ flushA lv [])) a zeroW = true := by
  unfold vertex at h
  have h' := (andc h).1
  rwa [e,Bool.cond_true,atomsK_eq,appK_eq,flushAK_eq] at h'

theorem active (h : vertex ts ws a g lv buf = true) {c d : Nat}
    (cd : (c,d) ∈ choices) (he : can g c d = true) :
    cond (d.beq 4)
      (link ts ws a (atomsK (appK buf (flushAK lv [c,4]))) (state (stepG g c 4) zeroL []))
      (Prod.casesOn (motive := fun _ => Bool) (feedLK lv [c,d]) fun lv' out =>
        Prod.casesOn (motive := fun _ => Bool) (stripAllK (appK buf out)) fun ps left =>
          link ts ws a ps (state (stepG g c d) lv' left)) = true := by
  unfold vertex at h
  have z := allK_true (andc h).2 _ cd
  unfold edge at z
  simp only [he, Bool.cond_true] at z
  exact z

theorem can_digit {c d : Nat} (hc : can g c d = true) : Dig c := by
  simp only [can,Bool.and_eq_true] at hc
  exact okc_dig hc.1.1

theorem edge_small (hc : treeAll ts (checks ts ws) = true)
    (h : vertex ts ws a g lv buf = true) {c d : Nat} (hd : small d = true)
    (he : can g c d = true) :
    ∃ b, vertex ts ws b (stepG g c d) (feedL lv [c,d]).1
        (stripAll (buf ++ (feedL lv [c,d]).2)).2 = true ∧
      fits ws (stripAll (buf ++ (feedL lv [c,d]).2)).1 a b = true := by
  have cd : (c,d) ∈ choices := by
    have dc := can_digit he
    have dd := (small_dig d).mp hd
    rcases dc with rfl|rfl|rfl <;> rcases dd with rfl|rfl|rfl <;> decide
  have z := active h cd he
  have h4 : d.beq 4 = false := by simpa using small_4 hd
  rw [h4,Bool.cond_false,feedLK_eq] at z
  generalize feedL lv [c,d] = out at z ⊢
  obtain ⟨lv',w⟩ := out
  change Prod.casesOn (motive := fun _ => Bool) (stripAllK (appK buf w)) (fun ps left =>
          link ts ws a ps (state (stepG g c d) lv' left)) = true at z
  rw [appK_eq,stripAllK_eq] at z
  simp only
  generalize stripAll (buf ++ w) = pair at z ⊢
  obtain ⟨ps,left⟩ := pair
  exact link_sound hc (g:=stepG g c d) (lv:=lv') (buf:=left) (ps:=ps) (a:=a) z

theorem edge_big (hc : treeAll ts (checks ts ws) = true)
    (h : vertex ts ws a g lv buf = true) {c : Nat} (he : can g c 4 = true) :
    ∃ b, vertex ts ws b (stepG g c 4) zeroL [] = true ∧
      fits ws (atoms (buf ++ flushA lv [c,4])) a b = true := by
  have cd : (c,4) ∈ choices := by
    rcases can_digit he with rfl|rfl|rfl <;> decide
  have z := active h cd he
  rw [show Nat.beq 4 4 = true from rfl,Bool.cond_true,atomsK_eq,appK_eq,flushAK_eq] at z
  exact link_sound hc z

def After (ts ws : Tbl) (b : Nat) : Runs → Prop
  | [] => b = zeroW
  | (_,_) :: rest => ∃ g', vertex ts ws b g' zeroL [] = true ∧ Accept g' rest

def Extra : Runs → Prop
  | [] => True
  | (_,d) :: _ => small d = false

def tip : Runs → Runs
  | [] => []
  | (c,_) :: _ => [(c,4)]

/-- Read a possibly empty list of ordinary runs. End the word or process a
single outside run and return the state and credit at the next boundary. -/
theorem segment (hc : treeAll ts (checks ts ws) = true)
    {q : Query} (good : q.Correct ws) (w tail : Runs) (hw : smalls w) (ht : Extra tail) :
    ∀ a g lv buf, vertex ts ws a g lv buf = true → Accept g (w ++ tail) →
      ∃ b, After ts ws b tail ∧
        q.Earn (day q.days (buf ++ flushA lv (flat (w ++ tip tail)))) (q.pay b - q.pay a) := by
  induction w with
  | nil =>
    intro a g lv buf hv ha
    rw [List.nil_append] at ha ⊢
    cases tail with
    | nil =>
      exact ⟨zeroW,rfl,fits_final good (ending hv ha)⟩
    | cons r tail =>
      obtain ⟨c,d⟩ := r
      rw [Accept,rep_big ht] at ha
      obtain ⟨b,hb,f⟩ := edge_big hc hv ha.1
      exact ⟨b,⟨_,hb,ha.2⟩,fits_final good f⟩
  | cons r w ih =>
    obtain ⟨c,d⟩ := r
    intro a g lv buf hv ha
    have hd : small d = true := hw (c,d) (by simp)
    rw [List.cons_append, Accept, rep_small hd] at ha
    obtain ⟨b,hb,f⟩ := edge_small hc hv hd ha.1
    obtain ⟨v,after,paid⟩ := ih (fun r hr => hw r (by simp [hr])) b _ _ _ hb ha.2
    refine ⟨v,after,?_⟩
    let out := feedL lv [c,d]
    let more := flushA out.1 (flat (w ++ tip tail))
    obtain ⟨h1,h2⟩ := stripAll_ok (buf ++ out.2)
    have key := fits_sound good f (h2 more) paid
    rw [← List.append_assoc,h1] at key
    have eq : flat (((c,d)::w) ++ tip tail) = [c,d] ++ flat (w ++ tip tail) := rfl
    rw [eq,flushA_app,← List.append_assoc]
    exact Query.relax key (by omega)

theorem initial (hc : treeAll ts (checks ts ws) = true)
    (hl : link ts ws zeroW [] (state initG zeroL []) = true) (q : Query) :
    ∃ a, vertex ts ws a initG zeroL [] = true ∧ q.pay a ≤ q.pay zeroW := by
  obtain ⟨a,hv,hf⟩ := link_sound hc hl
  have key := fold_nil (ws:=ws) (x:=0) (y:=0) (z:=0) (k:=0) (a:=zeroW) (b:=a) hf q
  have h0 : q.atSlot 0 0 0 = 0 := by simp [Query.atSlot]
  rw [h0] at key
  exact ⟨a,hv,by omega⟩

end SharpDays
