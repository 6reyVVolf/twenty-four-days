/-
A coordinate gives a lower bound on one or many signed discrepancies.
An edge may lose credit. Summing the certified inequalities along a path
cancels every intermediate vertex value.
-/
import CertWords
open LookAndSay
namespace SharpDays

structure Query where
  rounded : Bool
  j : Nat
  high : Bool

theorem andc {a b : Bool} (h : cond a b false = true) : a = true ∧ b = true := by
  cases a <;> simp_all

namespace Query
def slot (q : Query) : Nat := cond q.high (special q.rounded q.j) 0
def days (q : Query) := 15 + lag q.rounded
def cost (q : Query) (n : Nat) : Int := ↑(n * fee q.j)
def pay (q : Query) (w : Nat) := q.cost (pick w q.slot)
def score (q : Query) (c t : Nat) : Int :=
  cond q.high
    ((↑(upper q.rounded q.j * t) : Int) - ↑(scale q.rounded * c))
    ((↑(scale q.rounded * c) : Int) - ↑(lower q.rounded q.j * t))

theorem score_add (q : Query) (c t d v : Nat) :
    q.score (c+d) (t+v) = q.score c t + q.score d v := by
  unfold score
  cases q.high <;> simp only [Bool.cond_true,Bool.cond_false,Nat.mul_add,Int.natCast_add] <;> omega

theorem cost_add (q : Query) (x y : Nat) : q.cost (x+y) = q.cost x + q.cost y := by
  simp only [cost,Nat.add_mul,Int.natCast_add]

theorem slot_cases (q : Query) : q.slot = 0 ∨ q.slot = 1 ∨ q.slot = 2 := by
  unfold slot special
  cases q.high <;> cases q.rounded <;> cases q.j.beq 42 <;> cases q.j.beq 79 <;> decide

theorem pay_zero (q : Query) : q.pay zeroW = q.cost base := by
  unfold pay
  rcases q.slot_cases with h | h | h <;> rw [h] <;> rfl

private theorem move {a b c d : Nat} (h : a + b ≤ c + d) :
    (↑b : Int) - ↑d ≤ (↑c : Int) - ↑a := by omega

private theorem value_raw (sw : Bool) (lo mid hi w ix f offset : Nat)
    (h : cond ((lo + pick w 0 * f).ble (mid + offset*f))
      ((mid + pick w ix * f).ble (hi + offset*f)) false = true) :
    (↑(pick w (cond sw ix 0) * f) : Int) - ↑(offset * f) ≤
      cond sw ((↑hi : Int) - ↑mid) ((↑mid : Int) - ↑lo) := by
  obtain ⟨a,b⟩ := andc h
  rw [Nat.ble_eq] at a b
  cases sw
  · exact move a
  · exact move b

theorem value (q : Query) {w c t : Nat} (h : valueTest q.rounded q.j w c t = true) :
    q.pay w - q.cost base ≤ q.score c t :=
  value_raw q.high (lower q.rounded q.j * t) (scale q.rounded * c) (upper q.rounded q.j * t)
    w (special q.rounded q.j) (fee q.j) base h

/-- The lower bound comes with a witnessing list of actual descendants. -/
def Earn (q : Query) (s : List Nat) (b : Int) : Prop :=
  ∃ c t, Realizes s q.j c t ∧ b ≤ q.score c t

theorem earn_empty (q : Query) : q.Earn [] 0 := by
  refine ⟨0,0,real_empty _,?_⟩
  unfold score
  cases q.high <;> simp

theorem relax {q : Query} {s : List Nat} {a b : Int} (h : q.Earn s b) (e : a ≤ b) :
    q.Earn s a := by
  obtain ⟨c,t,hc,he⟩ := h
  exact ⟨c,t,hc,Int.le_trans e he⟩

theorem earn_join {q : Query} {s u : List Nat} {a b : Int} (ne : s ≠ [])
    (hn : Never (lst s) u) (h : q.Earn (day q.days s) a) (k : q.Earn (day q.days u) b) :
    q.Earn (day q.days (s ++ u)) (a+b) := by
  obtain ⟨c,t,hc,he⟩ := h
  obtain ⟨d,v,hd,hf⟩ := k
  rw [split_forever _ _ ne hn]
  exact ⟨c+d,t+v,real_join hc hd (split_later _ ne hn), by rw [score_add]; omega⟩

def Correct (q : Query) (ws : Tbl) : Prop :=
  ∀ r ∈ ws.toList, q.Earn (day q.days (decl r.1)) (q.pay r.2.1 - q.cost base)

theorem correct {q : Query} {ws : Tbl} (hs : treeAll ws shape = true)
    (hu : treeAll ws (amount q.rounded q.j) = true) : q.Correct ws := by
  intro r hr
  exact ⟨_,_,shape_sound (treeAll_sound hs _ hr) q.j (lag q.rounded),
    q.value (treeAll_sound hu _ hr)⟩

def atSlot (q : Query) (x y z : Nat) := cond (q.slot.beq 0) x (cond (q.slot.beq 1) y z)
theorem atSlot_add (q : Query) (x y z w : Nat) :
    q.atSlot (x+pick w 0) (y+pick w 1) (z+pick w 2) = q.atSlot x y z + pick w q.slot := by
  unfold atSlot
  rcases q.slot_cases with e | e | e <;> rw [e] <;> rfl

end Query

-- The same fold as fits, with the four accumulator arguments exposed.
noncomputable def checkFold (ws : Tbl) (ps : List (List Nat)) (a b : Nat) :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Bool)
    (fun x y z k =>
      cond ((pick b 0 + k).ble (pick a 0 + x))
        (cond ((pick b 1 + k).ble (pick a 1 + y))
          ((pick b 2 + k).ble (pick a 2 + z)) false) false)
    (fun p _ ih x y z k =>
      Option.casesOn (ws.find (encl p)) false (fun r =>
        cond (leqK p (decl r.1)) (ih (x + pick r.2.1 0) (y + pick r.2.1 1)
          (z + pick r.2.1 2) (k+base)) false)) ps

theorem fold_nil {ws : Tbl} {x y z k a b : Nat}
    (h : checkFold ws [] a b x y z k = true) (q : Query) :
    q.pay b - q.pay a + q.cost k - q.cost (q.atSlot x y z) ≤ 0 := by
  change cond ((pick b 0 + k).ble (pick a 0 + x))
    (cond ((pick b 1 + k).ble (pick a 1 + y))
      ((pick b 2 + k).ble (pick a 2 + z)) false) false = true at h
  have e : pick b q.slot + k ≤ pick a q.slot + q.atSlot x y z := by
    obtain ⟨e0,e⟩ := andc h
    obtain ⟨e1,e2⟩ := andc e
    rw [Nat.ble_eq] at e0 e1 e2
    unfold Query.atSlot
    rcases q.slot_cases with es | es | es <;> rw [es]
    · exact e0
    · exact e1
    · exact e2
  have E : q.cost (pick b q.slot + k) ≤ q.cost (pick a q.slot + q.atSlot x y z) :=
    Int.ofNat_le.mpr (Nat.mul_le_mul_right _ e)
  rw [Query.cost_add,Query.cost_add] at E
  unfold Query.pay
  omega

theorem fold_sound {q : Query} {ws : Tbl} (good : q.Correct ws) (ps : List (List Nat))
    (a b : Nat) {rest : List Nat} {m : Int} (tail : q.Earn (day q.days rest) m) :
    ∀ x y z k, checkFold ws ps a b x y z k = true → ChainR ps rest →
    q.Earn (day q.days (ps.flatten ++ rest))
      (q.pay b - q.pay a + q.cost k - q.cost (q.atSlot x y z) + m) := by
  induction ps with
  | nil =>
    intro x y z k h _
    rw [List.flatten_nil,List.nil_append]
    exact Query.relax tail (by have := fold_nil h q; omega)
  | cons p ps ih =>
    intro x y z k h chain
    obtain ⟨hp,hn,hc⟩ := chain
    change Option.casesOn (ws.find (encl p)) false (fun r =>
        cond (leqK p (decl r.1)) (checkFold ws ps a b (x + pick r.2.1 0) (y + pick r.2.1 1)
          (z + pick r.2.1 2) (k+base)) false) = true at h
    cases e : ws.find (encl p) with
    | none => simp [e] at h
    | some r =>
      rw [e] at h
      change cond (leqK p (decl r.1)) (checkFold ws ps a b (x + pick r.2.1 0) (y + pick r.2.1 1)
          (z + pick r.2.1 2) (k+base)) false = true at h
      cases he : leqK p (decl r.1) with
      | false => simp [he] at h
      | true =>
        have hword := good r (Tree.find_mem e)
        rw [← leqK_true _ _ he] at hword
        simp only [he,Bool.cond_true] at h
        have hrest := ih _ _ _ _ h hc
        rw [q.atSlot_add, q.cost_add, q.cost_add] at hrest
        rw [List.flatten_cons,List.append_assoc]
        apply Query.relax (Query.earn_join hp hn hword hrest)
        unfold Query.pay
        omega

theorem fits_sound {q : Query} {ws : Tbl} (good : q.Correct ws)
    {ps : List (List Nat)} {a b : Nat} (h : fits ws ps a b = true)
    {rest : List Nat} (chain : ChainR ps rest) {m : Int} (tail : q.Earn (day q.days rest) m) :
    q.Earn (day q.days (ps.flatten ++ rest)) (q.pay b - q.pay a + m) := by
  have key := fold_sound good ps a b tail 0 0 0 0 h chain
  have h0 : q.atSlot 0 0 0 = 0 := by simp [Query.atSlot]
  rw [h0] at key
  exact Query.relax key (by omega)

theorem fits_final {q : Query} {ws : Tbl} (good : q.Correct ws)
    {w : List Nat} {a b : Nat} (h : fits ws (atoms w) a b = true) :
    q.Earn (day q.days w) (q.pay b - q.pay a) := by
  have cr : ∀ ps, Chain ps → ChainR ps [] := by
    intro ps
    induction ps with
    | nil => intro; trivial
    | cons p ps ih =>
      rintro ⟨ne,hn,hc⟩
      exact ⟨ne,by simpa using hn,ih hc⟩
  have key := fits_sound good h (cr _ (atoms_ok w).2) (m:=0) (by rw [day_nil]; exact q.earn_empty)
  simpa only [(atoms_ok w).1,List.append_nil,Int.add_zero] using key

end SharpDays
