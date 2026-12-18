/- Two explicit failures, each one day before the corresponding bound in the
finite graph calculation. The upper bounds from that calculation are separate. -/
import LookAndSay
import ChemicalSharp

open LookAndSay
namespace TableReview

private theorem counts {s : List Nat} {a t j : Nat} {ks : List Nat}
    (hj : j < 92) (valid : ks.all (fun i => decide (i < 94)) = true)
    (eq : atomsK (dayK a s) = ks.map species) (es : List (List Nat))
    (cut : Cut (day (t+a) s) es) :
    occ (species j) es = sumK (scnt j t) ks ∧ es.length = sumK (stot t) ks := by
  have L : ∀ i ∈ ks, i < 94 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp valid i hi)
  rw [dayK_eq, atomsK_eq] at eq
  obtain ⟨hf, hc⟩ := atoms_ok (day a s)
  rw [eq] at hf hc
  obtain ⟨is, Li, E, D, C, T⟩ := joinC t ks (fun k hk => cnt_species t k (L k hk))
  have h : Cut (day (t+a) s) (is.map species) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [day_add, ← hf, chain_split _ hc, List.map_map]
      exact E
    · intro f hmem
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      exact elems4_element (species_mem (Li i hi))
    · intro n
      rw [day_add t a, ← hf, ← day_add, chain_split _ hc, List.map_map, List.map_map]
      refine Eq.trans ?_ (D n)
      congr 1
      apply List.map_congr_left
      intro k _
      exact day_add n t (species k)
  have hEq : es = is.map species := ChemicalSharp.unique_cutting cut h
  have sub4 : (fun k => (species k).map (sub 4)) = species := by
    funext k
    have e : sub 4 = id := by
      funext m
      unfold sub
      split <;> simp_all only [id_eq]
    rw [e, List.map_id]
  have o := occ_sub not_dig_4 hj is Li
  rw [sub4] at o
  rw [hEq, o, C, List.length_map, T, sumK_eq, sumK_eq]
  exact ⟨rfl,rfl⟩

def seedP : List Nat := [2,2,1,2,2,1,2,2,1,2,2,3,3,3,1,2]
def seedR : List Nat := [1,1,2,1,1,3,2,2,1,1,2]
def ksP : List Nat := [24,2,3,1,14,15,22,3,1,14,15,22,3,1,14,15,50,3,24,2,3,1,14,15,49]
def ksR : List Nat := [24,48,4,1,0,3,6,31,34,62,3,24,67,6,87,3,65,21,6,31,34,8,30,38,24,26,
                        3,38,16,31,24,25,37,1,14,39,3,38,43,9,3,8,11,2,3,1,81]

private theorem atomsP : atomsK (dayK 10 seedP) = ksP.map species := by decide +kernel
private theorem atomsR : atomsK (dayK 17 seedR) = ksR.map species := by decide +kernel

/-- Seed 2212212212233312 has excess rhodium on day 258. -/
theorem rhodium_258 (es : List (List Nat)) (h : Cut (day 258 seedP) es) :
    (printed 79 + ulp 79) * es.length < 10 ^ 15 * occ (species 79) es := by
  obtain ⟨hc, ht⟩ := counts (j:=79) (t:=248) (ks:=ksP) (by decide) (by decide) atomsP es h
  rw [hc, ht]
  decide +kernel

/-- Seed 11211322112 has excess rubidium on day 284. -/
theorem rubidium_284 (es : List (List Nat)) (h : Cut (day 284 seedR) es) :
    (2 * rounded 42 + ulp 42) * es.length < 2 * 10 ^ 15 * occ (species 42) es := by
  obtain ⟨hc, ht⟩ := counts (j:=42) (t:=267) (ks:=ksR) (by decide) (by decide) atomsR es h
  rw [hc, ht]
  decide +kernel

theorem not_on_258 : ¬ ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es, Cut (day 258 u) es ∧ ∀ j, j < 92 →
      (printed j - ulp j) * es.length ≤ 10 ^ 15 * occ (species j) es ∧
      10 ^ 15 * occ (species j) es ≤ (printed j + ulp j) * es.length := by
  intro H
  obtain ⟨es,hc,b⟩ := H seedP (by decide) (by decide)
  exact Nat.not_lt_of_ge (b 79 (by decide)).2 (rhodium_258 es hc)

theorem not_on_284 : ¬ ∀ u : List Nat, u ≠ [] → u ≠ [2,2] →
    ∃ es, Cut (day 284 u) es ∧ ∀ j, j < 92 →
      (2 * rounded j - ulp j) * es.length ≤ 2 * 10 ^ 15 * occ (species j) es ∧
      2 * 10 ^ 15 * occ (species j) es ≤ (2 * rounded j + ulp j) * es.length := by
  intro H
  obtain ⟨es,hc,b⟩ := H seedR (by decide) (by decide)
  exact Nat.not_lt_of_ge (b 42 (by decide)).2 (rubidium_284 es hc)

/-- A statement valid on one fixed day for every eligible seed is valid on all
subsequent days. One can shift the starting word forward. -/
theorem shift (P : List Nat → Prop) (d : Nat)
    (h : ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → P (day d u))
    (n : Nat) (hn : d ≤ n) (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) :
    P (day n u) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = d + m := ⟨n-d, by omega⟩
  rw [day_add]
  exact h _ (fun e => hu (day_eq_nil m e)) (fun e => h22 (day_eq_22 m e))

/-- The sample margin 0.011 is not a uniform bound at day 304. For yttrium,
tellurium is above its rounded value by strictly between .489 and .500 units. -/
theorem near_midpoint_304 (es : List (List Nat))
    (h : Cut (day 304 [1,1,1,2,1,3,3]) es) :
    (1000 * rounded 56 + 489 * ulp 56) * es.length < 1000 * 10 ^ 15 * occ (species 56) es ∧
    1000 * 10 ^ 15 * occ (species 56) es < (1000 * rounded 56 + 500 * ulp 56) * es.length := by
  have e : atomsK (dayK 0 [1,1,1,2,1,3,3]) = [22].map species := by decide +kernel
  obtain ⟨hc, ht⟩ := counts (j:=56) (t:=304) (ks:=[22]) (by decide) (by decide) e es h
  rw [hc, ht]
  decide +kernel

end TableReview

#print axioms TableReview.near_midpoint_304

#print axioms TableReview.not_on_258
#print axioms TableReview.not_on_284
#print axioms TableReview.shift
