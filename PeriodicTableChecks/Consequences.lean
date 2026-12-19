/- Consequences for every cutting. The two residual bounds use only the original
table inequalities and uniqueness. No spectral or limiting argument enters them. -/
import StrictRounding
import ShareLimit
import TableEvery

open LookAndSay
namespace TableReview

/-- In a cutting, count the atoms outside the common list. -/
def other : List (List Nat) → Nat
  | [] => 0
  | a :: es => (if a ∈ elems then 0 else 1) + other es

theorem other_iff {s : List Nat} {es : List (List Nat)} (h : Cut s es)
    {e : List Nat} (he : e ∈ es) : e ∉ elems ↔ Transuranic e := by
  constructor
  · exact fun hn => (h.2.1 e he).resolve_left hn
  · rintro ⟨m,hm,rfl | rfl⟩ hh
    · exact hm (elems_all_dig hh m (by simp [Pu]))
    · exact hm (elems_all_dig hh m (by simp [Np]))

private theorem once (e : List Nat) (xs : List (List Nat)) (h : xs.Nodup) :
    (xs.map (fun x => if e = x then 1 else 0)).sum = (if e ∈ xs then 1 else 0) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons, ih h.2]
    by_cases he : e = y
    · subst e
      simp [h.1]
    · simp [he]

private theorem add_sums {α : Type} (f g : α → Nat) (l : List α) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem species_list : (List.range 92).map species = elems := by decide +kernel
private theorem distinct : elems.Nodup := by decide +kernel

theorem partition (es : List (List Nat)) :
    ((List.range 92).map (fun j => occ (species j) es)).sum + other es = es.length := by
  have H : (elems.map (fun a => occ a es)).sum + other es = es.length := by
    induction es with
    | nil => simp [occ,other,elems]
    | cons e es ih =>
      simp only [occ,other,List.length_cons]
      rw [add_sums (fun x => if e = x then 1 else 0) (fun x => occ x es), once e elems distinct]
      split <;> omega
  rw [← species_list,List.map_map] at H
  exact H

private theorem totalLower (es : List (List Nat)) (L : Nat → Nat) (S : Nat)
    (h : ∀ i, i < 92 → L i * es.length ≤ S * occ (species i) es) (js : List Nat)
    (hj : ∀ j ∈ js, j < 92) :
    (js.map L).sum * es.length ≤ S * (js.map (fun j => occ (species j) es)).sum := by
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (h j (hj j (List.mem_cons_self ..)))
      (ih (fun x hx => hj x (List.mem_cons_of_mem _ hx)))

theorem other_printed (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 278 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) :
    10 ^ 15 * other es ≤ 32572 * es.length := by
  let L := fun j => printed j - ulp j
  have s : ((List.range 92).map L).sum = 999999999967428 := by decide +kernel
  have b := totalLower es L (10^15)
    (fun _ hj => (TableEvery.periodic_table_every u hu h22 n hn es h _ hj).1)
    (List.range 92) (fun _ hx => List.mem_range.mp hx)
  rw [s] at b
  have hp := partition es
  have e : (10:Nat)^15 = 1000000000000000 := by decide
  rw [e] at b ⊢
  omega

theorem other_rounded (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 304 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) :
    2 * 10 ^ 15 * other es ≤ 36509 * es.length := by
  let L := fun j => 2 * rounded j - ulp j
  have s : ((List.range 92).map L).sum = 1999999999963491 := by decide +kernel
  have b := totalLower es L (2*10^15)
    (fun _ hj => (TableEvery.rounded_table_every u hu h22 n hn es h _ hj).1)
    (List.range 92) (fun _ hx => List.mem_range.mp hx)
  rw [s] at b
  have hp := partition es
  have e : 2*(10:Nat)^15 = 2000000000000000 := by decide
  rw [e] at b ⊢
  omega

theorem fifteen_every (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : 304 ≤ n) (es : List (List Nat)) (h : Cut (day n u) es) :
    (List.range 92).filter (misses es) = [2,7,17,36,40,45,46,56,58,68,70,78,79,86,90] := by
  obtain ⟨fs,hf,H⟩ := exactly_fifteen u hu h22 n hn
  have e : es = fs := ChemicalSharp.unique_cutting h hf
  rw [e]
  exact H

theorem share_limit_every (j : Nat) (hj : j < 92) (k : Nat) :
    ∃ N Q P : Nat, 0 < Q ∧ 24 ≤ N ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
    ∀ es, Cut (day n u) es →
      P * es.length ≤ Q * occ (species j) es ∧
      k * (Q * occ (species j) es) ≤ (k * P + Q) * es.length := by
  obtain ⟨N,Q,P,hq,H⟩ := ShareLimit.share_limit j hj k
  refine ⟨N+24,Q,P,hq,by omega,?_⟩
  intro u hu h22 n hn es h
  obtain ⟨fs,hf,b⟩ := H u hu h22 n (by omega)
  have e : es = fs := ChemicalSharp.unique_cutting h hf
  rw [e]
  exact b

end TableReview

#print axioms TableReview.other_printed
#print axioms TableReview.other_rounded
#print axioms TableReview.fifteen_every
#print axioms TableReview.share_limit_every
