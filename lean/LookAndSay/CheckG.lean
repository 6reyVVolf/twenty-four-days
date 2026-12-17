/-
CheckG.lean: Lean's kernel checks that each good string settles into elements within
fifteen days. Written by tools/tables.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay

theorem gk0 : allK gc0 goodOK = true := by decide +kernel
theorem gk1 : allK gc1 goodOK = true := by decide +kernel
theorem gk2 : allK gc2 goodOK = true := by decide +kernel
theorem gk3 : allK gc3 goodOK = true := by decide +kernel
theorem gk4 : allK gc4 goodOK = true := by decide +kernel
theorem gk5 : allK gc5 goodOK = true := by decide +kernel
theorem gk6 : allK gc6 goodOK = true := by decide +kernel
theorem gk7 : allK gc7 goodOK = true := by decide +kernel
theorem gk8 : allK gc8 goodOK = true := by decide +kernel
theorem gk9 : allK gc9 goodOK = true := by decide +kernel
theorem gk10 : allK gc10 goodOK = true := by decide +kernel
theorem gk11 : allK gc11 goodOK = true := by decide +kernel

end LookAndSay
