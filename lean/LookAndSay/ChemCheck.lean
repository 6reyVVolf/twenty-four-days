/-
ChemCheck.lean: Lean's kernel runs the second search, the one that keeps count of the
elements, from each of the two empty machines. As in `CheckS.lean` it is checked one
first step at a time, to keep each check small.
-/
import LookAndSay.ChemWalk

namespace LookAndSay

/-- How many runs deep the second search may go. Thirteen are needed. -/
def FUELC : Nat := 14

theorem cc1_ends : endsC true 0 1 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] = true := by decide +kernel
theorem cc1_s0 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 1) = true := by decide +kernel
theorem cc1_s1 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 2) = true := by decide +kernel
theorem cc1_s2 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 3) = true := by decide +kernel
theorem cc1_s3 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 1) = true := by decide +kernel
theorem cc1_s4 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 2) = true := by decide +kernel
theorem cc1_s5 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 3) = true := by decide +kernel
theorem cc1_s6 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 1) = true := by decide +kernel
theorem cc1_s7 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 2) = true := by decide +kernel
theorem cc1_s8 : stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 3) = true := by decide +kernel

/-- The search succeeds from the empty machine, for a piece that starts at a count. -/
theorem chem_start1 : walkC FUELC true 0 1 0 (List.replicate 7 (0, 0)) [] = true := by
  show cond (endsC true 0 1 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
    (allK cds (stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])) false = true
  rw [cc1_ends, Bool.cond_true]
  exact allK_cds (stepC (walkC 13) true 0 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
    cc1_s0 cc1_s1 cc1_s2 cc1_s3 cc1_s4 cc1_s5 cc1_s6 cc1_s7 cc1_s8

theorem cc0_ends : endsC true 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] = true := by decide +kernel
theorem cc0_s0 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 1) = true := by decide +kernel
theorem cc0_s1 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 2) = true := by decide +kernel
theorem cc0_s2 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 3) = true := by decide +kernel
theorem cc0_s3 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 1) = true := by decide +kernel
theorem cc0_s4 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 2) = true := by decide +kernel
theorem cc0_s5 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 3) = true := by decide +kernel
theorem cc0_s6 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 1) = true := by decide +kernel
theorem cc0_s7 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 2) = true := by decide +kernel
theorem cc0_s8 : stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 3) = true := by decide +kernel

/-- The search succeeds from the empty machine, for a piece that starts at a digit. -/
theorem chem_start0 : walkC FUELC true 0 0 0 (List.replicate 7 (0, 0)) [] = true := by
  show cond (endsC true 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
    (allK cds (stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])) false = true
  rw [cc0_ends, Bool.cond_true]
  exact allK_cds (stepC (walkC 13) true 0 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
    cc0_s0 cc0_s1 cc0_s2 cc0_s3 cc0_s4 cc0_s5 cc0_s6 cc0_s7 cc0_s8

end LookAndSay
