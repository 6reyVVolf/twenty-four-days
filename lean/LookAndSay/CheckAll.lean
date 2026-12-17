/-
CheckAll.lean: the parts, put together. Written by tools/tables.py.
-/
import LookAndSay.CheckA
import LookAndSay.CheckB
import LookAndSay.CheckC
import LookAndSay.CheckD
import LookAndSay.CheckS
import LookAndSay.CheckG

namespace LookAndSay

theorem table_parts : ∀ part ∈ tcParts, allK part stateOK = true :=
  all_cons tk0 (all_cons tk1 (all_cons tk2 (all_cons tk3 (all_cons tk4 (all_cons tk5 (
    all_cons tk6 (all_cons tk7 (all_cons tk8 (all_cons tk9 (all_cons tk10 (all_cons tk11 (
    all_cons tk12 (all_cons tk13 (all_cons tk14 (all_cons tk15 (all_cons tk16 (all_cons tk17 (
    all_cons tk18 (all_cons tk19 (all_cons tk20 (all_cons tk21 (all_cons tk22 (all_cons tk23 (
    all_cons tk24 (all_cons tk25 (all_cons tk26 (all_cons tk27 (all_cons tk28 (all_cons tk29 (
    all_cons tk30 (all_cons tk31 (all_cons tk32 (all_cons tk33 (all_cons tk34 (all_cons tk35 (
    all_cons tk36 (all_cons tk37 (all_cons tk38 (all_cons tk39 (all_cons tk40 (all_cons tk41 (
    all_cons tk42 (all_cons tk43 (all_cons tk44 (all_cons tk45 (all_cons tk46 (all_cons tk47 (
    all_cons tk48 (all_cons tk49 (all_cons tk50 (all_cons tk51 (all_cons tk52 (all_cons tk53 (
    all_cons tk54 (all_cons tk55 (all_cons tk56 (all_cons tk57 (all_cons tk58 (all_cons tk59 (
    all_cons tk60 (all_cons tk61 (all_cons tk62 (all_cons tk63 (all_cons tk64 (all_cons tk65 (
    all_cons tk66 (all_cons tk67 (all_cons tk68 (all_cons tk69 (all_cons tk70 (all_cons tk71 (
    all_cons tk72 (all_cons tk73 (all_cons tk74 (all_cons tk75 (all_cons tk76 (all_cons tk77 (
    all_cons tk78 (all_cons tk79 (all_cons tk80 (all_cons tk81 (all_cons tk82 (all_cons tk83 (
    all_cons tk84 (all_cons tk85 (all_cons tk86 (all_cons tk87 (all_cons tk88 (all_cons tk89 (
    all_cons tk90 (all_cons tk91 (all_cons tk92 (all_cons tk93 (all_cons tk94 (all_cons tk95 (
    all_cons tk96 (all_cons tk97 (all_cons tk98 (all_cons tk99 (all_cons tk100 (all_cons tk101 (
    all_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem good_parts : ∀ part ∈ gcParts, allK part goodOK = true :=
  all_cons gk0 (all_cons gk1 (all_cons gk2 (all_cons gk3 (all_cons gk4 (all_cons gk5 (
    all_cons gk6 (all_cons gk7 (all_cons gk8 (all_cons gk9 (all_cons gk10 (all_cons gk11 (
    all_nil))))))))))))

end LookAndSay
