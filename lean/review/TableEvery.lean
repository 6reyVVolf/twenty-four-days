/-
TableEvery.lean: Conway's table holds in every cutting, since a string has only one.

`periodic_table` in `LookAndSay/PeriodicTable.lean` says that a string has a cutting
into elements in which each of the 92 has its printed share, and `rounded_table` says
the like of the shares rounded afresh. A reviewer's file,
`ChemicalSharp.lean` in this folder, proves that a string cannot be cut into elements
in two ways (`unique_cutting`). Its `Cutting` is the library's `Cut`, word for word.
This file puts them together. With the same theorem it also proves that day 253, the
day before the first day on which the check behind `periodic_table` succeeds, is too
early for the printed table: yttrium has too little palladium then (`yttrium_253`,
`not_on_253`).

It is not a reviewer's file: it was written in the session of 18 December 2026 that
wrote `PeriodicTable.lean`. It imports the reviewer's file, which is not part of the
library, so that file is compiled first, as it came. After `lake build`, from the
folder that holds lakefile.toml:

    mkdir -p /tmp/rev
    lake env lean --root=review -o /tmp/rev/ChemicalSharp.olean review/ChemicalSharp.lean
    LEAN_PATH="$(lake env printenv LEAN_PATH):/tmp/rev" lean review/TableEvery.lean
-/
import LookAndSay.PeriodicTable
import ChemicalSharp

open LookAndSay

namespace TableEvery

/-- The reviewer's `Cutting` and the library's `Cut` are one definition. -/
example (s : List Nat) (es : List (List Nat)) : Cut s es ↔ ChemicalSharp.Cutting s es :=
  Iff.rfl

/-- **Conway's Periodic Table, in every cutting.** Take any finite string of natural
numbers but the empty one and 22, any day `n` from 278 on, and any cutting `es` of that
day's string into elements. In it each of the 92 common elements has the share of the
atoms that Conway printed for it, to within one unit of the last printed place. -/
theorem periodic_table_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
    10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length := by
  obtain ⟨fs, hf, H⟩ := periodic_table u hu h22 n hn
  have e : es = fs := ChemicalSharp.unique_cutting h hf
  subst e
  exact H j hj

/-- **The table rounded afresh, in every cutting.** The same for `rounded_table`: from
day 304 on, in any cutting of the day's string into elements, each of the 92 has a share
of the atoms within half a unit of the last printed place of `rounded j` in 10¹⁵. -/
theorem rounded_table_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 304 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) (j : Nat) (hj : j < 92) :
    (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
    2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length := by
  obtain ⟨fs, hf, H⟩ := rounded_table u hu h22 n hn
  have e : es = fs := ChemicalSharp.unique_cutting h hf
  subst e
  exact H j hj

/-! ### No day before 254 will do -/

/-- Yttrium. -/
def yttrium : List Nat := [1,1,1,2,1,3,3]

/-- Yttrium is species 22, and palladium, 111312211312113211, is species 68. -/
example : species 22 = yttrium ∧ species 68 = [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,1,1] := by
  decide +kernel

/-- By the decay table: among the atoms that yttrium has become 253 days on, palladium
has less than its printed share less one unit of the last printed place. -/
theorem table_253 :
    10 ^ 15 * scnt 68 253 22 < (printed 68 - ulp 68) * stot 253 22 := by decide +kernel

private theorem map_sub_4 (e : List Nat) : e.map (sub 4) = e := by
  induction e with
  | nil => rfl
  | cons x xs ih =>
    have h : sub 4 x = x := by unfold sub; split <;> simp_all
    rw [List.map_cons, h, ih]

/-- **Day 253 is too early.** On day 253 yttrium, the string 1112133, has no cutting
into elements in which palladium has its printed share to within one unit of the last
printed place: it has too little. -/
theorem yttrium_253 (es : List (List Nat)) (h : Cut (day 253 yttrium) es) :
    10 ^ 15 * occ (species 68) es < (printed 68 - ulp 68) * es.length := by
  obtain ⟨is, L, E, D, C, T⟩ := cnt_species 253 22 (by decide)
  have e22 : species 22 = yttrium := by decide +kernel
  rw [e22] at E D
  have hc : Cut (day 253 yttrium) (is.map species) := by
    refine ⟨E, ?_, ?_⟩
    · intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact elems4_element (species_mem (L k hk))
    · intro n
      rw [D n, List.map_map]
      rfl
  have e : es = is.map species := ChemicalSharp.unique_cutting h hc
  subst e
  have O : occ (species 68) (is.map species) = cntI 68 is := by
    have o := occ_sub not_dig_4 (j := 68) (by decide) is L
    have m : (fun k => (species k).map (sub 4)) = species := by
      funext k
      exact map_sub_4 _
    rw [m] at o
    exact o
  rw [O, C 68, List.length_map, T]
  exact table_253

/-- So the sentence of `periodic_table`, said of day 253, is false. The least day that
serves every string is one of the days 254 to 278; which, this file does not say. -/
theorem not_on_253 : ¬ ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es : List (List Nat), Cut (day 253 u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length := by
  intro H
  obtain ⟨es, hc, B⟩ := H yttrium (by decide) (by decide)
  have lt := yttrium_253 es hc
  have le := (B 68 (by decide)).1
  omega

end TableEvery

#print axioms TableEvery.periodic_table_every
#print axioms TableEvery.rounded_table_every
#print axioms TableEvery.yttrium_253
#print axioms TableEvery.not_on_253
