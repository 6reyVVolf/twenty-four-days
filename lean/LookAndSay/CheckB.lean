/-
CheckB.lean: Lean's kernel runs the search from each state in these parts of the
table. Written by tools/tables.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay

theorem tk2 : allK tc2 stateOK = true := by decide +kernel
theorem tk3 : allK tc3 stateOK = true := by decide +kernel
theorem tk9 : allK tc9 stateOK = true := by decide +kernel
theorem tk15 : allK tc15 stateOK = true := by decide +kernel
theorem tk20 : allK tc20 stateOK = true := by decide +kernel
theorem tk25 : allK tc25 stateOK = true := by decide +kernel
theorem tk26 : allK tc26 stateOK = true := by decide +kernel
theorem tk29 : allK tc29 stateOK = true := by decide +kernel
theorem tk31 : allK tc31 stateOK = true := by decide +kernel
theorem tk33 : allK tc33 stateOK = true := by decide +kernel
theorem tk38 : allK tc38 stateOK = true := by decide +kernel
theorem tk40 : allK tc40 stateOK = true := by decide +kernel
theorem tk43 : allK tc43 stateOK = true := by decide +kernel
theorem tk46 : allK tc46 stateOK = true := by decide +kernel
theorem tk56 : allK tc56 stateOK = true := by decide +kernel
theorem tk58 : allK tc58 stateOK = true := by decide +kernel
theorem tk59 : allK tc59 stateOK = true := by decide +kernel
theorem tk62 : allK tc62 stateOK = true := by decide +kernel
theorem tk63 : allK tc63 stateOK = true := by decide +kernel
theorem tk74 : allK tc74 stateOK = true := by decide +kernel
theorem tk76 : allK tc76 stateOK = true := by decide +kernel
theorem tk84 : allK tc84 stateOK = true := by decide +kernel
theorem tk88 : allK tc88 stateOK = true := by decide +kernel
theorem tk98 : allK tc98 stateOK = true := by decide +kernel
theorem tk101 : allK tc101 stateOK = true := by decide +kernel

end LookAndSay
