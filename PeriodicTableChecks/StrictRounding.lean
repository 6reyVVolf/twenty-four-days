/- Strict rounding and a list of all the printed entries further than half a unit away. -/
import StrictCheck

open LookAndSay
namespace TableReview

theorem data : (List.range 92).all (fun j => decide
    (0 < ulp j ∧ ulp j ≤ rounded j ∧ rounded j % ulp j = 0 ∧
     (printed j = rounded j ∨ printed j = rounded j + ulp j ∨ rounded j = printed j + ulp j))) = true := by
  decide +kernel

theorem info {j : Nat} (hj : j < 92) :
    0 < ulp j ∧ ulp j ≤ rounded j ∧ rounded j % ulp j = 0 ∧
    (printed j = rounded j ∨ printed j = rounded j + ulp j ∨ rounded j = printed j + ulp j) :=
  of_decide_eq_true (List.all_eq_true.mp data j (List.mem_range.mpr hj))

private theorem strictArith {c t r a : Nat} (ht : 0 < t) (ha : 0 < a) (hr : a ≤ r)
    (hL : (2000 * r - 999 * a) * t ≤ 2000 * c)
    (hU : 2000 * c ≤ (2000 * r + 999 * a) * t) :
    (2 * r - a) * t < 2 * c ∧ 2 * c < (2 * r + a) * t := by
  have hap := Nat.mul_pos ha ht
  have harp := Nat.mul_le_mul_right t hr
  simp only [Nat.sub_mul, Nat.add_mul, Nat.mul_assoc] at hL hU ⊢
  omega

/-- The same days as in the PR, with both inequalities strict. -/
theorem rounded_strict (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 304 ≤ n) :
    ∃ es, Cut (day n u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length < 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es < (2 * rounded j + ulp j) * es.length := by
  obtain ⟨es, hc, h⟩ := margin u hu h22 n hn
  have ht : 0 < es.length := by
    apply Nat.pos_of_ne_zero
    intro he
    apply hu
    apply day_eq_nil n
    rw [hc.1, List.length_eq_zero_iff.mp he]
    rfl
  refine ⟨es, hc, fun j hj => ?_⟩
  obtain ⟨hl, hh⟩ := h j hj
  rw [Nat.mul_assoc 2000] at hl hh
  rw [Nat.mul_assoc 2 (10 ^ 15)]
  exact strictArith ht (info hj).1 (info hj).2.1 hl hh

/-- Test the actual share against the two printed midpoints. -/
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
    have hh : 2 * p - a = 2 * r + a := by omega
    rw [hh]
    omega
  · by_cases he : p = r
    · rw [he]
      omega
    have hh : 2 * p + a = 2 * r - a := by omega
    rw [hh]
    omega

/-- Fifteen actual misses, ordered by the library's species index. -/
theorem exactly_fifteen (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 304 ≤ n) :
    ∃ es, Cut (day n u) es ∧ (List.range 92).filter (misses es) =
      [2,7,17,36,40,45,46,56,58,68,70,78,79,86,90] := by
  obtain ⟨es, hc, h⟩ := rounded_strict u hu h22 n hn
  refine ⟨es, hc, ?_⟩
  have he : (List.range 92).filter (misses es) =
      (List.range 92).filter (fun j => decide (printed j ≠ rounded j)) := by
    apply List.filter_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    have e := classify (info hj').2.2.2 (h j hj').1 (h j hj').2
    unfold misses
    simp only [e]
  rw [he]
  decide +kernel

end TableReview

#print axioms TableReview.rounded_strict
#print axioms TableReview.exactly_fifteen
