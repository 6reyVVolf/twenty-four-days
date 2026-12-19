/-
Exact first days for the two tables. Day zero is the seed. The statements
reuse the repository's Cut, occ, species, printed, rounded and ulp directly.
The only dependencies outside the library are the reviewer's uniqueness
lemma, the two explicit counterexamples, and this certificate development.
-/
import Boundary
import CertLift
import CheckEdges
import CheckNumbers

open LookAndSay
namespace SharpDays

/-- One cutting works simultaneously for all 92 printed entries. -/
def PrintedAt (d : Nat) : Prop :=
  ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es, Cut (day d u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length

/-- The same simultaneous statement at half a unit for the rounded table. -/
def RoundedAt (d : Nat) : Prop :=
  ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es, Cut (day d u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length

/-- Apply the full calculation to either side of either table in any cutting. -/
theorem score_nonneg (q : Query) (hj : q.j < 92) (u : List Nat)
    (hu : u ≠ []) (h22 : u ≠ [2,2]) (es : List (List Nat))
    (cut : Cut (day (q.days+7+2) u) es) :
    0 ≤ q.score (occ (species q.j) es) es.length := by
  have H : treeAll wordsT (amount q.rounded q.j) = true := by
    have hn := numeric_all q.j hj
    simp only [numeric,Bool.and_eq_true] at hn
    cases q.rounded
    · exact hn.1
    · exact hn.2
  have good : q.Correct wordsT := Query.correct correctWords H
  obtain ⟨fs,hf,h⟩ := certified closed start good hj u hu h22
  have e : es = fs := ChemicalSharp.unique_cutting cut hf
  rw [e]
  exact h

theorem both_sides (b : Bool) (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2])
    (es : List (List Nat)) (cut : Cut (day (15 + lag b + 7 + 2) u) es)
    (j : Nat) (hj : j < 92) :
    lower b j * es.length ≤ scale b * occ (species j) es ∧
    scale b * occ (species j) es ≤ upper b j * es.length := by
  have lo := score_nonneg ⟨b,j,false⟩ hj u hu h22 es cut
  have hi := score_nonneg ⟨b,j,true⟩ hj u hu h22 es cut
  exact ⟨Int.ofNat_le.mp (Int.sub_nonneg.mp lo),Int.ofNat_le.mp (Int.sub_nonneg.mp hi)⟩

theorem printed_259 : PrintedAt 259 := by
  intro u hu h22
  obtain ⟨es,he⟩ := every_string u 259 (by decide)
  exact ⟨es,he,both_sides false u hu h22 es he⟩

theorem rounded_285 : RoundedAt 285 := by
  intro u hu h22
  obtain ⟨es,he⟩ := every_string u 285 (by decide)
  exact ⟨es,he,both_sides true u hu h22 es he⟩

theorem printed_later {d n : Nat} (h : PrintedAt d) (hn : d ≤ n) : PrintedAt n :=
  TableReview.shift (fun s => ∃ es, Cut s es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length) d h n hn

theorem rounded_later {d n : Nat} (h : RoundedAt d) (hn : d ≤ n) : RoundedAt n :=
  TableReview.shift (fun s => ∃ es, Cut s es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length) d h n hn

/-- Success on a single universal day is equivalent to reaching day 259. -/
theorem printed_iff (n : Nat) : PrintedAt n ↔ 259 ≤ n := by
  constructor
  · intro h
    by_cases he : n ≤ 258
    · exact False.elim (TableReview.not_on_258 (printed_later h he))
    · omega
  · exact printed_later printed_259

/-- Success on a single universal day is equivalent to reaching day 285. -/
theorem rounded_iff (n : Nat) : RoundedAt n ↔ 285 ≤ n := by
  constructor
  · intro h
    by_cases he : n ≤ 284
    · exact False.elim (TableReview.not_on_284 (rounded_later h he))
    · omega
  · exact rounded_later rounded_285

/-- The exact pair of thresholds for all days from a given day on. -/
theorem earliest (d : Nat) :
    ((∀ n, d ≤ n → PrintedAt n) ↔ 259 ≤ d) ∧
    ((∀ n, d ≤ n → RoundedAt n) ↔ 285 ≤ d) := by
  constructor
  · exact ⟨fun h => (printed_iff d).mp (h d (Nat.le_refl d)),
           fun h n hn => (printed_iff n).mpr (Nat.le_trans h hn)⟩
  · exact ⟨fun h => (rounded_iff d).mp (h d (Nat.le_refl d)),
           fun h n hn => (rounded_iff n).mpr (Nat.le_trans h hn)⟩

end SharpDays

#print axioms SharpDays.printed_259
#print axioms SharpDays.rounded_285
#print axioms SharpDays.printed_iff
#print axioms SharpDays.rounded_iff
#print axioms SharpDays.earliest
