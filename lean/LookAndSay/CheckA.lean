/-
CheckA.lean: Lean's kernel runs the search from each state in these parts of the
table. Written by tools/tables.py.
-/
import LookAndSay.CheckDefs

namespace LookAndSay

theorem tk6 : allK tc6 stateOK = true := by decide +kernel
theorem tk10 : allK tc10 stateOK = true := by decide +kernel
theorem tk16 : allK tc16 stateOK = true := by decide +kernel
theorem tk17 : allK tc17 stateOK = true := by decide +kernel
theorem tk19 : allK tc19 stateOK = true := by decide +kernel
theorem tk22 : allK tc22 stateOK = true := by decide +kernel
theorem tk30 : allK tc30 stateOK = true := by decide +kernel
theorem tk34 : allK tc34 stateOK = true := by decide +kernel
theorem tk42 : allK tc42 stateOK = true := by decide +kernel
theorem tk44 : allK tc44 stateOK = true := by decide +kernel
theorem tk45 : allK tc45 stateOK = true := by decide +kernel
theorem tk47 : allK tc47 stateOK = true := by decide +kernel
theorem tk53 : allK tc53 stateOK = true := by decide +kernel
theorem tk54 : allK tc54 stateOK = true := by decide +kernel
theorem tk64 : allK tc64 stateOK = true := by decide +kernel
theorem tk66 : allK tc66 stateOK = true := by decide +kernel
theorem tk68 : allK tc68 stateOK = true := by decide +kernel
theorem tk75 : allK tc75 stateOK = true := by decide +kernel
theorem tk79 : allK tc79 stateOK = true := by decide +kernel
theorem tk80 : allK tc80 stateOK = true := by decide +kernel
theorem tk82 : allK tc82 stateOK = true := by decide +kernel
theorem tk87 : allK tc87 stateOK = true := by decide +kernel
theorem tk91 : allK tc91 stateOK = true := by decide +kernel
theorem tk97 : allK tc97 stateOK = true := by decide +kernel
theorem tk100 : allK tc100 stateOK = true := by decide +kernel

end LookAndSay
