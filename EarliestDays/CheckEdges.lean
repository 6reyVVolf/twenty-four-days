import WordData
import StateData
open LookAndSay
namespace SharpDays
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
theorem branch {l r : Tbl} {k : Nat} {x : Row} {f : Row → Bool}
    (h : treeAll l f = true) (a : f x = true) (g : treeAll r f = true) :
    treeAll (.node l k x r) f = true := by
  change cond (f x) (cond (treeAll l f) (treeAll r f) false) false = true
  rw [a,h,g]; rfl

theorem closedLLLLL : treeAll statesTLLLLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLLLR : treeAll statesTLLLLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLLRL : treeAll statesTLLLRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLLRR : treeAll statesTLLLRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLRLL : treeAll statesTLLRLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLRLR : treeAll statesTLLRLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLRRL : treeAll statesTLLRRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLRRR : treeAll statesTLLRRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRLLL : treeAll statesTLRLLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRLLR : treeAll statesTLRLLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRLRL : treeAll statesTLRLRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRLRR : treeAll statesTLRLRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRRLL : treeAll statesTLRRLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRRLR : treeAll statesTLRRLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRRRL : treeAll statesTLRRRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLRRRR : treeAll statesTLRRRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLLLL : treeAll statesTRLLLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLLLR : treeAll statesTRLLLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLLRL : treeAll statesTRLLRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLLRR : treeAll statesTRLLRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLRLL : treeAll statesTRLRLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLRLR : treeAll statesTRLRLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLRRL : treeAll statesTRLRRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRLRRR : treeAll statesTRLRRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRLLL : treeAll statesTRRLLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRLLR : treeAll statesTRRLLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRLRL : treeAll statesTRRLRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRLRR : treeAll statesTRRLRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRRLL : treeAll statesTRRRLL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRRLR : treeAll statesTRRRLR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRRRL : treeAll statesTRRRRL (checks statesT wordsT) = true := by
  decide +kernel
theorem closedRRRRR : treeAll statesTRRRRR (checks statesT wordsT) = true := by
  decide +kernel
theorem closedLLLL : treeAll statesTLLLL (checks statesT wordsT) = true := by
  unfold statesTLLLL
  exact branch closedLLLLL (by decide +kernel) closedLLLLR
theorem closedLLLR : treeAll statesTLLLR (checks statesT wordsT) = true := by
  unfold statesTLLLR
  exact branch closedLLLRL (by decide +kernel) closedLLLRR
theorem closedLLRL : treeAll statesTLLRL (checks statesT wordsT) = true := by
  unfold statesTLLRL
  exact branch closedLLRLL (by decide +kernel) closedLLRLR
theorem closedLLRR : treeAll statesTLLRR (checks statesT wordsT) = true := by
  unfold statesTLLRR
  exact branch closedLLRRL (by decide +kernel) closedLLRRR
theorem closedLRLL : treeAll statesTLRLL (checks statesT wordsT) = true := by
  unfold statesTLRLL
  exact branch closedLRLLL (by decide +kernel) closedLRLLR
theorem closedLRLR : treeAll statesTLRLR (checks statesT wordsT) = true := by
  unfold statesTLRLR
  exact branch closedLRLRL (by decide +kernel) closedLRLRR
theorem closedLRRL : treeAll statesTLRRL (checks statesT wordsT) = true := by
  unfold statesTLRRL
  exact branch closedLRRLL (by decide +kernel) closedLRRLR
theorem closedLRRR : treeAll statesTLRRR (checks statesT wordsT) = true := by
  unfold statesTLRRR
  exact branch closedLRRRL (by decide +kernel) closedLRRRR
theorem closedRLLL : treeAll statesTRLLL (checks statesT wordsT) = true := by
  unfold statesTRLLL
  exact branch closedRLLLL (by decide +kernel) closedRLLLR
theorem closedRLLR : treeAll statesTRLLR (checks statesT wordsT) = true := by
  unfold statesTRLLR
  exact branch closedRLLRL (by decide +kernel) closedRLLRR
theorem closedRLRL : treeAll statesTRLRL (checks statesT wordsT) = true := by
  unfold statesTRLRL
  exact branch closedRLRLL (by decide +kernel) closedRLRLR
theorem closedRLRR : treeAll statesTRLRR (checks statesT wordsT) = true := by
  unfold statesTRLRR
  exact branch closedRLRRL (by decide +kernel) closedRLRRR
theorem closedRRLL : treeAll statesTRRLL (checks statesT wordsT) = true := by
  unfold statesTRRLL
  exact branch closedRRLLL (by decide +kernel) closedRRLLR
theorem closedRRLR : treeAll statesTRRLR (checks statesT wordsT) = true := by
  unfold statesTRRLR
  exact branch closedRRLRL (by decide +kernel) closedRRLRR
theorem closedRRRL : treeAll statesTRRRL (checks statesT wordsT) = true := by
  unfold statesTRRRL
  exact branch closedRRRLL (by decide +kernel) closedRRRLR
theorem closedRRRR : treeAll statesTRRRR (checks statesT wordsT) = true := by
  unfold statesTRRRR
  exact branch closedRRRRL (by decide +kernel) closedRRRRR
theorem closedLLL : treeAll statesTLLL (checks statesT wordsT) = true := by
  unfold statesTLLL
  exact branch closedLLLL (by decide +kernel) closedLLLR
theorem closedLLR : treeAll statesTLLR (checks statesT wordsT) = true := by
  unfold statesTLLR
  exact branch closedLLRL (by decide +kernel) closedLLRR
theorem closedLRL : treeAll statesTLRL (checks statesT wordsT) = true := by
  unfold statesTLRL
  exact branch closedLRLL (by decide +kernel) closedLRLR
theorem closedLRR : treeAll statesTLRR (checks statesT wordsT) = true := by
  unfold statesTLRR
  exact branch closedLRRL (by decide +kernel) closedLRRR
theorem closedRLL : treeAll statesTRLL (checks statesT wordsT) = true := by
  unfold statesTRLL
  exact branch closedRLLL (by decide +kernel) closedRLLR
theorem closedRLR : treeAll statesTRLR (checks statesT wordsT) = true := by
  unfold statesTRLR
  exact branch closedRLRL (by decide +kernel) closedRLRR
theorem closedRRL : treeAll statesTRRL (checks statesT wordsT) = true := by
  unfold statesTRRL
  exact branch closedRRLL (by decide +kernel) closedRRLR
theorem closedRRR : treeAll statesTRRR (checks statesT wordsT) = true := by
  unfold statesTRRR
  exact branch closedRRRL (by decide +kernel) closedRRRR
theorem closedLL : treeAll statesTLL (checks statesT wordsT) = true := by
  unfold statesTLL
  exact branch closedLLL (by decide +kernel) closedLLR
theorem closedLR : treeAll statesTLR (checks statesT wordsT) = true := by
  unfold statesTLR
  exact branch closedLRL (by decide +kernel) closedLRR
theorem closedRL : treeAll statesTRL (checks statesT wordsT) = true := by
  unfold statesTRL
  exact branch closedRLL (by decide +kernel) closedRLR
theorem closedRR : treeAll statesTRR (checks statesT wordsT) = true := by
  unfold statesTRR
  exact branch closedRRL (by decide +kernel) closedRRR
theorem closedL : treeAll statesTL (checks statesT wordsT) = true := by
  unfold statesTL
  exact branch closedLL (by decide +kernel) closedLR
theorem closedR : treeAll statesTR (checks statesT wordsT) = true := by
  unfold statesTR
  exact branch closedRL (by decide +kernel) closedRR
theorem closed : treeAll statesT (checks statesT wordsT) = true := by
  unfold statesT
  exact branch closedL (by decide +kernel) closedR
theorem start : link statesT wordsT zeroW [] (state initG zeroL []) = true := by
  decide +kernel
end SharpDays
