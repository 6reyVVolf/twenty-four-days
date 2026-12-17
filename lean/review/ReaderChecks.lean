/-
Checks for “How Long the Strings Are” at commit
359721b2cc415f4508012173633b9d43d456b7f9. Lean 4.37.0, no added dependencies.

After lake build, run lake env lean /path/to/ReaderChecks.lean from lean/.
All declarations below the six queries are additional checks by the reviewer.
-/
import LookAndSay
open LookAndSay

#print axioms length_recurrence
#print axioms growth_bracket
#print axioms growth_20
#print axioms growth_100
#print axioms growth_limit
#print axioms conway_root_100

namespace ReaderChecks

-- There are three inputs and only two entries on the next day.
example : look [0,0,0] = [3,0] ∧ gain 0 [0,0,0] = -1 := by decide +kernel
example : scaled [1,0] 0 2 = 2 := by decide +kernel
example : scaled [0,1] 1 0 = 1 := by decide +kernel
example : invB 0 0 0 0 0 = true := by decide +kernel

-- Both cuts pass the project's permanent split test.
example : atoms (look [2,2,3]) = [[2,2],[1,3]] := by decide +kernel
example : atoms (look [2,2,3,2,2]) = [[2,2],[1,3],[2,2]] := by decide +kernel

/-- At the first permitted index, the false variant on lengths has value 4
even for a one-entry seed. The table theorem avoids constructing day 95. -/
theorem raw_three : comb conway (fun m => (len m [3] : Int)) 24 = 4 := by
  have h : (fun m => (len m [3] : Int)) = (fun m => (slen m 0 : Int)) := by
    funext m
    have e : species 0 = [3] := by decide +kernel
    rw [← e, len_species m 0 (by decide)]
  rw [h]
  decide +kernel

/-- The first difference commutes with a finite integer linear combination. -/
theorem diff_comb (c : List Int) (f : Nat → Int) (n : Nat) :
    comb c (fun m => f (m + 1) - f m) n =
    comb c f (n + 1) - comb c f n := by
  induction c generalizing n with
  | nil => simp [comb]
  | cons a c ih =>
    simp only [comb, ih, Int.mul_sub]
    omega

/-- From day 24, applying the polynomial to lengths gives a constant in n.
This is the recurrence on lengths for the polynomial (X − 1) P(X). -/
theorem same_residual (u : List Nat) (n : Nat) (hn : 24 ≤ n) :
    comb conway (fun m => (len m u : Int)) (n + 1) =
    comb conway (fun m => (len m u : Int)) n := by
  have h := diff_comb conway (fun m => (len m u : Int)) n
  have h0 := length_recurrence u n hn
  unfold gain at h0
  omega

theorem len_pos (u : List Nat) (h : u ≠ []) (n : Nat) : 0 < len n u :=
  List.length_pos_iff.mpr (day_ne n u h)

/-- The wording about the two fixed strings follows from the submitted bounds. -/
theorem fixed_iff (u : List Nat) : look u = u ↔ u = [] ∨ u = [2,2] := by
  constructor
  · intro h
    by_cases hu : u = []
    · exact Or.inl hu
    by_cases ht : u = [2,2]
    · exact Or.inr ht
    have L := (growth_3 u hu ht 79 (by decide)).1
    have e : len (79 + 1) u = len 79 u := by
      unfold len
      rw [day_succ, ← day_look, h]
    rw [e] at L
    have := len_pos u hu 79
    omega
  · rintro (rfl | rfl) <;> rfl

-- For the upper estimate at k = 0 the inequality is automatic.
example (u : List Nat) (n : Nat) :
    0 * len n u ≤ 1 * len (n + 1) u ∧
    0 * (1 * len (n + 1) u) ≤ (0 * 0 + 1) * len n u := by simp

/-- After one common cutoff, the ratio at either seed and time is at most
the other ratio plus 1/k (for positive k), with denominators cleared.
Swap u,n and v,m for the reverse bound. -/
theorem tail_diameter (k : Nat) : ∃ N : Nat,
    ∀ u v : List Nat, u ≠ [] → u ≠ [2,2] → v ≠ [] → v ≠ [2,2] →
    ∀ n m : Nat, N ≤ n → N ≤ m →
    k * len (n + 1) u * len m v ≤
      k * len (m + 1) v * len n u + len n u * len m v := by
  obtain ⟨N,Q,P,hQ,H⟩ := growth_limit k
  refine ⟨N, ?_⟩
  intro u v hu ht hv hs n m hn hm
  have A := Nat.mul_le_mul_right (len m v) (H u hu ht n hn).2
  have B := Nat.mul_le_mul_left (k * len n u) (H v hv hs m hm).1
  apply Nat.le_of_mul_le_mul_left _ hQ
  grind

-- The midpoint of the actual 100-place interval is still below the root.
-- This is an integer evaluation. The real-root interpretation is in the review.
def low100 : Nat :=
  13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255
theorem midpoint_neg : scaled conway (2 * low100 + 1) (2 * 10^100) < 0 := by
  decide +kernel

#print axioms raw_three
#print axioms same_residual
#print axioms fixed_iff
#print axioms tail_diameter
#print axioms midpoint_neg

end ReaderChecks
