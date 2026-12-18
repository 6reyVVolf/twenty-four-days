/-
Public statement with all the quantifiers expanded. The two tests use the
unmodified definitions in LookAndSay. A build fails if the axiom reports
below change. Each result is proved without adding a new axiom.
-/
import Strict

open LookAndSay
namespace SharpDays

theorem exact_days (d : Nat) :
    ((∀ (u : List Nat), u ≠ [] → u ≠ [2,2] →
      ∃ es : List (List Nat), Cut (day d u) es ∧ ∀ j, j < 92 →
        (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
        10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length)
      ↔ 259 ≤ d) ∧
    ((∀ (u : List Nat), u ≠ [] → u ≠ [2,2] →
      ∃ es : List (List Nat), Cut (day d u) es ∧ ∀ j, j < 92 →
        (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
        2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length)
      ↔ 285 ≤ d) :=
  ⟨printed_iff d, rounded_iff d⟩

/-- The neighboring days fail and both new starting days succeed. -/
theorem boundaries :
    ¬ PrintedAt 258 ∧ PrintedAt 259 ∧ ¬ RoundedAt 284 ∧ RoundedAt 285 :=
  ⟨TableReview.not_on_258,printed_259,TableReview.not_on_284,rounded_285⟩

/-- info: 'SharpDays.exact_days' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_days

/-- info: 'SharpDays.earliest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms earliest

/-- info: 'SharpDays.boundaries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundaries

/-- info: 'SharpDays.printed_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms printed_every

/-- info: 'SharpDays.rounded_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rounded_every

/-- info: 'SharpDays.fifteen_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fifteen_every

end SharpDays
