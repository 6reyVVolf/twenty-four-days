/-
CheckD.lean: Lean's kernel runs the search from each state in these parts of the
table. Written by tools/tables.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay

theorem tk4 : allK tc4 stateOK = true := by decide +kernel
theorem tk8 : allK tc8 stateOK = true := by decide +kernel
theorem tk13 : allK tc13 stateOK = true := by decide +kernel
theorem tk14 : allK tc14 stateOK = true := by decide +kernel
theorem tk23 : allK tc23 stateOK = true := by decide +kernel
theorem tk28 : allK tc28 stateOK = true := by decide +kernel
theorem tk32 : allK tc32 stateOK = true := by decide +kernel
theorem tk36 : allK tc36 stateOK = true := by decide +kernel
theorem tk48 : allK tc48 stateOK = true := by decide +kernel
theorem tk49 : allK tc49 stateOK = true := by decide +kernel
theorem tk52 : allK tc52 stateOK = true := by decide +kernel
theorem tk55 : allK tc55 stateOK = true := by decide +kernel
theorem tk60 : allK tc60 stateOK = true := by decide +kernel
theorem tk61 : allK tc61 stateOK = true := by decide +kernel
theorem tk65 : allK tc65 stateOK = true := by decide +kernel
theorem tk70 : allK tc70 stateOK = true := by decide +kernel
theorem tk72 : allK tc72 stateOK = true := by decide +kernel
theorem tk77 : allK tc77 stateOK = true := by decide +kernel
theorem tk81 : allK tc81 stateOK = true := by decide +kernel
theorem tk86 : allK tc86 stateOK = true := by decide +kernel
theorem tk89 : allK tc89 stateOK = true := by decide +kernel
theorem tk90 : allK tc90 stateOK = true := by decide +kernel
theorem tk93 : allK tc93 stateOK = true := by decide +kernel
theorem tk95 : allK tc95 stateOK = true := by decide +kernel
theorem tk99 : allK tc99 stateOK = true := by decide +kernel

end LookAndSay
