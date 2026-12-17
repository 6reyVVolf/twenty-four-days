/-
Constant.lean: Conway's constant, to as many places as one cares to check.

Each `growth_*` theorem here is `growth_bracket` with numbers put in, and one check by Lean's
kernel: it runs the decay table for the stated number of days and compares, for each
species but hydrogen, the length on that day with the length on the next. More places
need a later day and nothing else; the check for a hundred places takes seconds.

The last theorems are sign checks at the two ends of each bracket: a whole number with
the sign of the polynomial's value is below zero at the lower end and above zero at the
upper end. That a real root lies between takes real numbers and the intermediate value
theorem. It is proved in the folder `ConwayGrowth` of this repository, not here.
-/
import LookAndSay.Growth
import LookAndSay.Polynomial

namespace LookAndSay

/-- Conway's constant to three places. For every finite string of natural numbers but
the empty one and 22, and for every `n` from 79 on, the string on day `n + 1` is between 1.303
and 1.304 times as long as the string on day `n`. -/
theorem growth_3 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 79 ≤ n) :
    1303 * len n u ≤ 1000 * len (n + 1) u ∧
    1000 * len (n + 1) u ≤ 1304 * len n u :=
  growth_bracket (q := 1000) (d := 303) (q' := 1000) (p' := 1304) (N := 55)
    (by decide) (by decide +kernel) u hu h22 n hn

/-- Conway's constant to ten places. For every finite string of natural numbers but
the empty one and 22, and for every `n` from 212 on, the string on day `n + 1` is between 1.3035772690
and 1.3035772691 times as long as the string on day `n`. -/
theorem growth_10 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 212 ≤ n) :
    13035772690 * len n u ≤ 10000000000 * len (n + 1) u ∧
    10000000000 * len (n + 1) u ≤ 13035772691 * len n u :=
  growth_bracket (q := 10000000000) (d := 3035772690) (q' := 10000000000) (p' := 13035772691) (N := 188)
    (by decide) (by decide +kernel) u hu h22 n hn

/-- Conway's constant to twenty places. For every finite string of natural numbers but
the empty one and 22, and for every `n` from 412 on, the string on day `n + 1` is between 1.30357726903429639125
and 1.30357726903429639126 times as long as the string on day `n`. -/
theorem growth_20 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 412 ≤ n) :
    130357726903429639125 * len n u ≤ 100000000000000000000 * len (n + 1) u ∧
    100000000000000000000 * len (n + 1) u ≤ 130357726903429639126 * len n u :=
  growth_bracket (q := 100000000000000000000) (d := 30357726903429639125) (q' := 100000000000000000000) (p' := 130357726903429639126) (N := 388)
    (by decide) (by decide +kernel) u hu h22 n hn

/-- Conway's constant to fifty places. For every finite string of natural numbers but
the empty one and 22, and for every `n` from 1007 on, the string on day `n + 1` is between 1.30357726903429639125709911215255189073070250465940
and 1.30357726903429639125709911215255189073070250465941 times as long as the string on day `n`. -/
theorem growth_50 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 1007 ≤ n) :
    130357726903429639125709911215255189073070250465940 * len n u ≤ 100000000000000000000000000000000000000000000000000 * len (n + 1) u ∧
    100000000000000000000000000000000000000000000000000 * len (n + 1) u ≤ 130357726903429639125709911215255189073070250465941 * len n u :=
  growth_bracket (q := 100000000000000000000000000000000000000000000000000) (d := 30357726903429639125709911215255189073070250465940) (q' := 100000000000000000000000000000000000000000000000000) (p' := 130357726903429639125709911215255189073070250465941) (N := 983)
    (by decide) (by decide +kernel) u hu h22 n hn

/-- Conway's constant to a hundred places. For every finite string of natural numbers but
the empty one and 22, and for every `n` from 2002 on, the string on day `n + 1` is between 1.3035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255
and 1.3035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252256 times as long as the string on day `n`. -/
theorem growth_100 (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : 2002 ≤ n) :
    13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255 * len n u ≤ 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * len (n + 1) u ∧
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 * len (n + 1) u ≤ 13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252256 * len n u :=
  growth_bracket (q := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (d := 3035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255) (q' := 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (p' := 13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252256) (N := 1978)
    (by decide) (by decide +kernel) u hu h22 n hn

/-! ### The polynomial changes sign there -/

/-- For a list `c` of `m + 1` coefficients, x⁰ first, `scaled c a b` is the whole number
`c₀ · bᵐ + c₁ · a · bᵐ⁻¹ + ⋯ + cₘ · aᵐ`; for the empty list it is 0. When `b` is positive
this is `bᵐ · P(a / b)` for the polynomial `P` with those coefficients, and so has the
sign of `P(a / b)`. Here `m` is the last index, which is the degree only when the last
coefficient is not zero. Every use below has a positive `b` and the list `conway`,
which ends in 1. -/
def scaled : List Int → Nat → Nat → Int
  | [], _, _ => 0
  | c :: cs, a, b => c * (b : Int) ^ cs.length + (a : Int) * scaled cs a b

/-- Conway's polynomial has degree 71 and leading coefficient 1, and its value at 1
is -6. -/
theorem conway_shape : conway.length = 72 ∧ conway.getLast? = some 1 ∧ scaled conway 1 1 = -6 := by
  decide +kernel

/-- At the two ends of each bracket above, Conway's polynomial has opposite signs. -/
theorem conway_root_3 :
    scaled conway 1303 1000 < 0 ∧ 0 < scaled conway 1304 1000 := by
  decide +kernel

theorem conway_root_10 :
    scaled conway 13035772690 10000000000 < 0 ∧ 0 < scaled conway 13035772691 10000000000 := by
  decide +kernel

theorem conway_root_20 :
    scaled conway 130357726903429639125 100000000000000000000 < 0 ∧ 0 < scaled conway 130357726903429639126 100000000000000000000 := by
  decide +kernel

theorem conway_root_50 :
    scaled conway 130357726903429639125709911215255189073070250465940 100000000000000000000000000000000000000000000000000 < 0 ∧ 0 < scaled conway 130357726903429639125709911215255189073070250465941 100000000000000000000000000000000000000000000000000 := by
  decide +kernel

theorem conway_root_100 :
    scaled conway 13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 < 0 ∧ 0 < scaled conway 13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252256 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

end LookAndSay
