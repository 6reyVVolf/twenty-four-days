/-
Examples.lean: checks on the definitions. Nothing here is used by the theorems;
it is here so that a reader can see that the definitions say what they should.
-/
import LookAndSay.Atoms

namespace LookAndSay

theorem look_1211 : look [1,2,1,1] = [1,1,1,2,2,1] := by decide

/-- 1, 11, 21, 1211, 111221, 312211, 13112221, 1113213211. -/
theorem day7 : day 7 [1] = [1,1,1,3,2,1,3,2,1,1] := by decide

/-- A count is one number, not its decimal digits: twelve 7s are said as 12 and 7. -/
theorem twelve_sevens : look [7,7,7,7,7,7,7,7,7,7,7,7] = [12, 7] := by decide

theorem ninety_two : elems.length = 92 ∧ elems.flatten.length = 1223 := by decide +kernel

/-- No string comes twice among the 92, and none is empty. -/
theorem elems_distinct : elems.Nodup ∧ [] ∉ elems := by decide +kernel

/-- 333222112 needs its 24 days: on day 24 it is a compound of the 92, and on day 23
it is not (`witness_23`). -/
theorem slow_24 : Compound (day 24 slow) := cosmological slow slow_C3 24 (Nat.le_refl _)

/-- 333222112 is one of the theorem's strings of 1s, 2s and 3s; 1111 is not. -/
theorem four_ones : ¬ C3 [1,1,1,1] := by
  intro h; exact absurd h.2 (by decide)

/-- The two transuranic elements turn into each other as Conway says: Pu becomes Np. -/
theorem pu_np (m : Nat) (hm : ¬ Dig m) : look (Pu m) = Np m := by
  have h4 : look (Pu 4) = Np 4 := by decide
  rw [← Pu_sub m, look_sub m (Pu 4) hm (elems4_D4 Pu4_mem), h4, Np_sub]

/-- And Np becomes Hf Pa H Ca Pu. -/
theorem np_decay (m : Nat) (hm : ¬ Dig m) :
    look (Np m) = [1,1,1,3,2] ++ [1,3] ++ [2,2] ++ [1,2] ++ Pu m := by
  have h4 : look (Np 4) = [1,1,1,3,2] ++ [1,3] ++ [2,2] ++ [1,2] ++ Pu 4 := by decide
  rw [← Np_sub m, look_sub m (Np 4) hm (elems4_D4 Np4_mem), h4]
  rfl

/-- With 2 or 3 at the end they are four of the 92: lithium and tungsten, helium and
tantalum. -/
theorem isotopes : Pu 2 ∈ elems ∧ Pu 3 ∈ elems ∧ Np 2 ∈ elems ∧ Np 3 ∈ elems := by
  decide +kernel

/-- The elements are what uranium, the string 3, falls into: take a string's next
day, cut it wherever the split test allows, and go on with each new piece. -/
def grow : Nat → List (List Nat) → List (List Nat) → List (List Nat)
  | 0, _, found => found
  | _ + 1, [], found => found
  | n + 1, e :: todo, found =>
    grow n
      (todo ++ ((atoms (look e)).foldl (fun f a => if f.contains a then f else f ++ [a]) found).drop
        found.length)
      ((atoms (look e)).foldl (fun f a => if f.contains a then f else f ++ [a]) found)

theorem from_uranium :
    (grow 200 [[3]] [[3]]).length = 92 ∧
    (grow 200 [[3]] [[3]]).all isElem = true ∧
    elems.all (fun e => (grow 200 [[3]] [[3]]).contains e) = true := by
  decide +kernel

/-- A string with a long run, a 0 and two large numbers. A day on, the run of five 9s
has made a 5, and no number is born after that. Two days on the string is
15 19 1110 1217: four pieces, each ending in a number other than 1, 2 and 3. -/
theorem four_numbers : day 2 [9,9,9,9,9,0,7,7] = [1,5] ++ [1,9] ++ [1,1,1,0] ++ [1,2,1,7] := by
  decide

end LookAndSay
