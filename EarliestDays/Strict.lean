/-
The two upper bounds hold strictly from their first universal days.
The start vertex has enough slack to reduce all three credits by one.
This rules out ties even on day 285.
-/
import Sharp
open LookAndSay
namespace SharpDays

def lessOne : Nat := 399999399999399999

theorem reduced_start : vertex statesT wordsT lessOne initG zeroL [] = true := by
  decide +kernel

theorem grid_info : (List.range 92).all (fun j => decide
    (0 < ulp j ∧ ulp j ≤ rounded j ∧ rounded j % ulp j = 0 ∧
     (printed j = rounded j ∨ printed j = rounded j + ulp j ∨ rounded j = printed j + ulp j))) = true := by
  decide +kernel

theorem grid {j : Nat} (hj : j < 92) :
    0 < ulp j ∧ ulp j ≤ rounded j ∧ rounded j % ulp j = 0 ∧
    (printed j = rounded j ∨ printed j = rounded j + ulp j ∨ rounded j = printed j + ulp j) :=
  of_decide_eq_true (List.all_eq_true.mp grid_info j (List.mem_range.mpr hj))

private theorem extra (q : Query) (hj : q.j < 92) :
    0 < q.pay zeroW - q.pay lessOne := by
  have h1 : pick lessOne q.slot = 399999 := by
    rcases q.slot_cases with e|e|e <;> rw [e] <;> decide +kernel
  have hf : 0 < fee q.j := Nat.mul_pos (grid hj).1 (by decide +kernel)
  apply Int.sub_pos.mpr
  rw [q.pay_zero]
  unfold Query.pay Query.cost
  rw [h1]
  exact Int.ofNat_lt.mpr (Nat.mul_lt_mul_of_pos_right (by decide : 399999 < base) hf)

theorem score_pos (q : Query) (hj : q.j < 92)
    (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2])
    (es : List (List Nat)) (cut : Cut (day (q.days+7+2) u) es) :
    0 < q.score (occ (species q.j) es) es.length := by
  have H : treeAll wordsT (amount q.rounded q.j) = true := by
    have hn := numeric_all q.j hj
    simp only [numeric,Bool.and_eq_true] at hn
    cases q.rounded
    · exact hn.1
    · exact hn.2
  have good : q.Correct wordsT := Query.correct correctWords H
  obtain ⟨fs,hf,h⟩ := runs_paid closed good hj (runs (look u)).length (runs (look u)) 1 0
    lessOne initG (Nat.le_refl _) (Or.inr rfl) (day2_acc u) reduced_start (day2_accept u hu h22)
  have d : flat (runs (look u)) = day 2 u := (look_flat (look u)).symm
  rw [d,← day_add] at hf
  have e : es = fs := ChemicalSharp.unique_cutting cut hf
  rw [e]
  exact Int.lt_of_lt_of_le (extra q hj) h

theorem strict_both (b : Bool) (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2])
    (n : Nat) (hn : 15 + lag b + 7 + 2 ≤ n) (es : List (List Nat)) (cut : Cut (day n u) es)
    (j : Nat) (hj : j < 92) :
    lower b j * es.length < scale b * occ (species j) es ∧
    scale b * occ (species j) es < upper b j * es.length := by
  refine TableReview.shift (fun s => ∀ xs, Cut s xs →
    lower b j * xs.length < scale b * occ (species j) xs ∧
    scale b * occ (species j) xs < upper b j * xs.length)
    (15+lag b+7+2) ?_ n hn u hu h22 es cut
  intro v hv hv22 xs hx
  have lo := score_pos ⟨b,j,false⟩ hj v hv hv22 xs hx
  have hi := score_pos ⟨b,j,true⟩ hj v hv hv22 xs hx
  exact ⟨Int.ofNat_lt.mp (Int.sub_pos.mp lo),Int.ofNat_lt.mp (Int.sub_pos.mp hi)⟩

theorem printed_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 259 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (printed j - ulp j) * es.length < 10 ^ 15 * occ (species j) es ∧
    10 ^ 15 * occ (species j) es < (printed j + ulp j) * es.length :=
  strict_both false u hu h22 n hn es h j hj

theorem rounded_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 285 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (2 * rounded j - ulp j) * es.length < 2 * 10 ^ 15 * occ (species j) es ∧
    2 * 10 ^ 15 * occ (species j) es < (2 * rounded j + ulp j) * es.length :=
  strict_both true u hu h22 n hn es h j hj

/-- Which printed numbers are strictly more than half a last-place unit
away from their actual shares? -/
def misses (es : List (List Nat)) (j : Nat) : Bool :=
  decide (2 * 10 ^ 15 * occ (species j) es < (2 * printed j - ulp j) * es.length ∨
    (2 * printed j + ulp j) * es.length < 2 * 10 ^ 15 * occ (species j) es)

private theorem classify {c t r a p : Nat}
    (cases : p = r ∨ p = r + a ∨ r = p + a)
    (hl : (2 * r - a) * t < c) (hu : c < (2 * r + a) * t) :
    (c < (2 * p - a) * t ∨ (2 * p + a) * t < c) ↔ p ≠ r := by
  rcases cases with h | h | h
  · subst p
    omega
  · by_cases he : p = r
    · rw [he]
      omega
    have e : 2 * p - a = 2 * r + a := by omega
    rw [e]
    omega
  · by_cases he : p = r
    · rw [he]
      omega
    have e : 2 * p + a = 2 * r - a := by omega
    rw [e]
    omega

theorem fifteen_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 285 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) :
    (List.range 92).filter (misses es) =
      [2,7,17,36,40,45,46,56,58,68,70,78,79,86,90] := by
  have he : (List.range 92).filter (misses es) =
      (List.range 92).filter (fun j => decide (printed j ≠ rounded j)) := by
    apply List.filter_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    obtain ⟨hl,hu'⟩ := rounded_every u hu h22 n hn es h j hj'
    have e := classify (grid hj').2.2.2 hl hu'
    unfold misses
    simp only [e]
  rw [he]
  decide +kernel

end SharpDays
#print axioms SharpDays.printed_every
#print axioms SharpDays.rounded_every
#print axioms SharpDays.fifteen_every
