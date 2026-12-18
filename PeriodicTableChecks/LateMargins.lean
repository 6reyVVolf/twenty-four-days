/-
The day-480 sample in eureka.py is not itself a universal assertion.
Here both numerical margins are made uniform on and after day 333.
-/
import LookAndSay.PeriodicTable
open LookAndSay

namespace LateMargins

def lo (j : Nat) := max (100000 * rounded j - 48899 * ulp j)
                       (100000 * printed j - 81990 * ulp j)
def up (j : Nat) := min (100000 * rounded j + 48899 * ulp j)
                       (100000 * printed j + 81990 * ulp j)

noncomputable def checkGroup (a k : Nat) : Bool :=
  (List.range' a k).all (fun j =>
    invSB j (lo j) (up j) (100000 * 10 ^ 15)
      (spareH (100000 * 10 ^ 15) (up 3) j) 309)

theorem useGroup {a k j : Nat} (h : checkGroup a k = true) (h1 : a ≤ j) (h2 : j < a + k) :
    InvS j (lo j) (up j) (100000 * 10 ^ 15) (spareH (100000 * 10 ^ 15) (up 3) j) 309 :=
  invS_of_check (List.all_eq_true.mp h j (List.mem_range'_1.mpr ⟨h1, h2⟩))

theorem group0 : checkGroup 0 8 = true := by decide +kernel
theorem group8 : checkGroup 8 8 = true := by decide +kernel
theorem group16 : checkGroup 16 8 = true := by decide +kernel
theorem group24 : checkGroup 24 8 = true := by decide +kernel
theorem group32 : checkGroup 32 8 = true := by decide +kernel
theorem group40 : checkGroup 40 8 = true := by decide +kernel
theorem group48 : checkGroup 48 8 = true := by decide +kernel
theorem group56 : checkGroup 56 8 = true := by decide +kernel
theorem group64 : checkGroup 64 8 = true := by decide +kernel
theorem group72 : checkGroup 72 8 = true := by decide +kernel
theorem group80 : checkGroup 80 8 = true := by decide +kernel
theorem group88 : checkGroup 88 4 = true := by decide +kernel

theorem strictInv {j : Nat} (hj : j < 92) :
    InvS j (lo j) (up j) (100000 * 10 ^ 15) (spareH (100000 * 10 ^ 15) (up 3) j) 309 := by
  by_cases h0 : j < 8
  · exact useGroup group0 (by omega) (by omega)
  by_cases h8 : j < 16
  · exact useGroup group8 (by omega) (by omega)
  by_cases h16 : j < 24
  · exact useGroup group16 (by omega) (by omega)
  by_cases h24 : j < 32
  · exact useGroup group24 (by omega) (by omega)
  by_cases h32 : j < 40
  · exact useGroup group32 (by omega) (by omega)
  by_cases h40 : j < 48
  · exact useGroup group40 (by omega) (by omega)
  by_cases h48 : j < 56
  · exact useGroup group48 (by omega) (by omega)
  by_cases h56 : j < 64
  · exact useGroup group56 (by omega) (by omega)
  by_cases h64 : j < 72
  · exact useGroup group64 (by omega) (by omega)
  by_cases h72 : j < 80
  · exact useGroup group72 (by omega) (by omega)
  by_cases h80 : j < 88
  · exact useGroup group80 (by omega) (by omega)
  exact useGroup group88 (by omega) (by omega)

/-- Every share is within 0.48899 units of R and 0.81990 units of P.
The distance from a rounding midpoint is therefore at least 0.01101 units. -/
theorem both (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 333 ≤ n) :
    ∃ es, Cut (day n u) es ∧ ∀ j, j < 92 →
      ((100000 * rounded j - 48899 * ulp j) * es.length ≤ 100000 * 10 ^ 15 * occ (species j) es ∧
       100000 * 10 ^ 15 * occ (species j) es ≤ (100000 * rounded j + 48899 * ulp j) * es.length) ∧
      ((100000 * printed j - 81990 * ulp j) * es.length ≤ 100000 * 10 ^ 15 * occ (species j) es ∧
       100000 * 10 ^ 15 * occ (species j) es ≤ (100000 * printed j + 81990 * ulp j) * es.length) := by
  obtain ⟨es,hc,h⟩ := shares_of_table 309 (100000 * 10 ^ 15) lo up
    (fun _ hj => strictInv hj) u hu h22 n hn
  refine ⟨es,hc,fun j hj => ?_⟩
  obtain ⟨a,b⟩ := h j hj
  unfold lo at a
  unfold up at b
  exact ⟨⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) a,
          Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.min_le_left _ _))⟩,
         ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) a,
          Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.min_le_right _ _))⟩⟩

end LateMargins

#print axioms LateMargins.both
