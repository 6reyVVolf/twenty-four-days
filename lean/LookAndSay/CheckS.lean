/-
CheckS.lean: the search from the two empty machines, which is far longer than from
any other state. Lean's kernel checks it one first step at a time, to keep each
check small. Written by tools/tables.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay

theorem bs0_dec : decs 316659348799488 = ([(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], []) := by decide +kernel
theorem bs0_ends : endsK G7 1 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] = true := by decide +kernel
theorem bs0_s0 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 1) = true := by decide +kernel
theorem bs0_s1 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 2) = true := by decide +kernel
theorem bs0_s2 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 3) = true := by decide +kernel
theorem bs0_s3 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 1) = true := by decide +kernel
theorem bs0_s4 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 2) = true := by decide +kernel
theorem bs0_s5 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 3) = true := by decide +kernel
theorem bs0_s6 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 1) = true := by decide +kernel
theorem bs0_s7 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 2) = true := by decide +kernel
theorem bs0_s8 : stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 3) = true := by decide +kernel

theorem tk0 : allK tc0 stateOK = true := by
  have h : stateOK 316659348799488 = true := by
    show stOK T7 G7 FUEL (decs 316659348799488) = true
    rw [bs0_dec]
    show cond (endsK G7 1 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] []) (allK cds (stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])) false = true
    rw [bs0_ends, Bool.cond_true]
    exact allK_cds (stepK T7 G7 (walk7 T7 G7 29) 1 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
      bs0_s0 bs0_s1 bs0_s2 bs0_s3 bs0_s4 bs0_s5 bs0_s6 bs0_s7 bs0_s8
  show cond (stateOK 316659348799488) true false = true
  rw [h]; rfl

theorem bs1_dec : decs 281474976710656 = ([(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)], []) := by decide +kernel
theorem bs1_ends : endsK G7 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] = true := by decide +kernel
theorem bs1_s0 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 1) = true := by decide +kernel
theorem bs1_s1 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 2) = true := by decide +kernel
theorem bs1_s2 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (1, 3) = true := by decide +kernel
theorem bs1_s3 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 1) = true := by decide +kernel
theorem bs1_s4 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 2) = true := by decide +kernel
theorem bs1_s5 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (2, 3) = true := by decide +kernel
theorem bs1_s6 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 1) = true := by decide +kernel
theorem bs1_s7 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 2) = true := by decide +kernel
theorem bs1_s8 : stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [] (3, 3) = true := by decide +kernel

theorem tk1 : allK tc1 stateOK = true := by
  have h : stateOK 281474976710656 = true := by
    show stOK T7 G7 FUEL (decs 281474976710656) = true
    rw [bs1_dec]
    show cond (endsK G7 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] []) (allK cds (stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])) false = true
    rw [bs1_ends, Bool.cond_true]
    exact allK_cds (stepK T7 G7 (walk7 T7 G7 29) 0 0 [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] [])
      bs1_s0 bs1_s1 bs1_s2 bs1_s3 bs1_s4 bs1_s5 bs1_s6 bs1_s7 bs1_s8
  show cond (stateOK 281474976710656) true false = true
  rw [h]; rfl

end LookAndSay
