/-
Independent reader's extension for 6reyVVolf/twenty-four-days
at afc046a0e6b197db73411ec27b93be39c5575853. Lean 4.37.0, no mathlib.
After lake build in lean/, run lake env lean /path/to/ChemicalSharp.lean.

The first part proves uniqueness from the literal evolution equality.
The rest proves persistence and the exact first full day of an infinite family
by excluding arsenic as an element on day 50. The universal bound comes
from LookAndSay.chemical in the unmodified project.
No uniqueness of arbitrary textual parsing is assumed.
-/
import LookAndSay

open LookAndSay

namespace ChemicalSharp

/-! ## Uniqueness -/

/-- A permanent boundary in a word. Either side may be empty. -/
def Separate (a b : List Nat) : Prop :=
  ∀ n, day n (a ++ b) = day n a ++ day n b

/-- A list of independently evolving nonempty atoms. -/
def Atomic (s : List Nat) (es : List (List Nat)) : Prop :=
  s = es.flatten ∧ (∀ e ∈ es, Atom e) ∧ ∀ n, day n s = (es.map (day n)).flatten

-- The length calculation adapts the collision argument in review/ReviewChecks.lean.
private theorem initial_count (s : List Nat) (d c k : Nat) :
    (say c d s).length = (say k d s).length := by
  induction s generalizing c k with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = d
    · subst x
      rw [say_cons_same, say_cons_same, ih (c + 1) (k + 1)]
    · rw [say_cons_diff c xs h, say_cons_diff k xs h]
      rfl

private theorem loss (s b : List Nat) (c d : Nat) :
    (say c d (s ++ b)).length + (if b.head? = some (lastd d s) then 2 else 0)
      = (say c d s).length + (look b).length := by
  induction s generalizing c d with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      by_cases h : x = d
      · subst x
        rw [List.nil_append, say_cons_same, initial_count xs d (c + 1) 1]
        simp [Nat.add_comm]
      · simp [say_cons_diff c xs h, h]
        omega
  | cons x xs ih =>
    by_cases h : x = d
    · subst x
      rw [List.cons_append, say_cons_same, say_cons_same, lastd_cons]
      exact ih _ _
    · rw [List.cons_append, say_cons_diff c _ h, say_cons_diff c xs h, lastd_cons]
      simp only [List.length_cons]
      have := ih 1 x
      omega

private theorem length_bound (es : List (List Nat)) :
    (look es.flatten).length ≤ (es.map look).flatten.length := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons a es ih =>
    rw [List.flatten_cons, List.map_cons, List.flatten_cons, List.length_append]
    cases a with
    | nil => simpa using ih
    | cons d s =>
      simp only [List.cons_append, look_cons]
      have := loss s es.flatten 1 d
      omega

private theorem no_collision {a b : List Nat} (ha : a ≠ [])
    (h : (look a).length + (look b).length ≤ (look (a ++ b)).length) :
    b.head? ≠ some (lst a) := by
  cases a with
  | nil => exact absurd rfl ha
  | cons d s =>
    intro hit
    have hi := loss s b 1 d
    rw [show b.head? = some (lastd d s) from hit, ite_eq_left rfl] at hi
    simp only [List.cons_append, look_cons] at h
    omega

/-- The equality for the whole list gives a genuine first cut and the tail equality. -/
private theorem peel {s a : List Nat} {es : List (List Nat)}
    (h : Atomic s (a :: es)) : Separate a es.flatten ∧ Atomic es.flatten es := by
  obtain ⟨rfl, ha, hd⟩ := h
  simp only [List.flatten_cons, List.map_cons] at hd
  have ne := (ha a (by simp)).1
  have tail : ∀ n, day n es.flatten = (es.map (day n)).flatten := by
    intro n
    induction n with
    | zero => simp [show day 0 = id by rfl]
    | succ n ih =>
      have q := hd (n+1)
      rw [day_succ, hd n, ← ih, day_succ] at q
      have ub := length_bound (es.map (day n))
      rw [List.map_map, ← ih] at ub
      have sep : (day n es.flatten).head? ≠ some (lst (day n a)) := by
        apply no_collision (day_ne n a ne)
        rw [q, List.length_append]
        exact Nat.add_le_add_left ub _
      have eq : look (day n a ++ day n es.flatten) =
          look (day n a) ++ look (day n es.flatten) := by
        cases he : day n es.flatten with
        | nil => simp
        | cons x xs =>
          rw [he] at sep
          exact look_app _ _ _ (day_ne n a ne) (by intro e; apply sep; simp [e])
      rw [eq] at q
      exact List.append_cancel_left q
  exact ⟨fun n => by rw [hd, tail], rfl,
    fun e he => ha e (List.mem_cons_of_mem _ he), tail⟩

/-- The two permanent cuts a | bc and ab | c force a permanent cut in ab. -/
theorem refine_cuts {a b c : List Nat} (ha : a ≠ []) (hb : b ≠ [])
    (l : Separate a (b ++ c)) (r : Separate (a ++ b) c) : Separate a b := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : day n (b ++ c) = day n b ++ day n c := by
      have e := r n
      rw [List.append_assoc, l n, ih, List.append_assoc] at e
      exact List.append_cancel_left e
    have q := l (n+1)
    rw [day_succ, l n, day_succ, day_succ] at q
    have sep : (day n (b ++ c)).head? ≠ some (lst (day n a)) := by
      apply no_collision (day_ne n a ha)
      rw [q, List.length_append]
      exact Nat.le_refl _
    rw [day_succ, ih, day_succ, day_succ]
    rw [h] at sep
    cases he : day n b with
    | nil => exact absurd he (day_ne n b hb)
    | cons x xs =>
      rw [he] at sep
      exact look_app _ _ _ (day_ne n a ha) (by intro e; apply sep; simp [e])

private theorem first_equal {a b c d : List Nat} (ha : Atom a) (hb : Atom b)
    (h : a ++ c = b ++ d) (l : Separate a c) (r : Separate b d) : a = b := by
  rcases List.append_eq_append_iff.mp h with ⟨u,hu,hc⟩ | ⟨u,hu,hd⟩
  · by_cases e : u = []
    · simpa [e] using hu.symm
    · subst b
      rw [hc] at l
      exact absurd ⟨a, u, ha.1, e, rfl, refine_cuts ha.1 e l r⟩ hb.2
  · by_cases e : u = []
    · simpa [e] using hu
    · subst a
      rw [hd] at r
      exact absurd ⟨b, u, hb.1, e, rfl, refine_cuts hb.1 e r l⟩ ha.2

/-- Every two independent lists of atoms of the same word are equal, in order. -/
theorem unique_atoms {s : List Nat} {es fs : List (List Nat)}
    (h : Atomic s es) (k : Atomic s fs) : es = fs := by
  induction es generalizing s fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons b bs =>
      have he := h.1.symm.trans k.1
      simp at he
      exact absurd he.1 (k.2.1 b (by simp)).1
  | cons a as ih =>
    cases fs with
    | nil =>
      have he := h.1.symm.trans k.1
      simp at he
      exact absurd he.1 (h.2.1 a (by simp)).1
    | cons b bs =>
      have he : a ++ as.flatten = b ++ bs.flatten := h.1.symm.trans k.1
      obtain ⟨l,tl⟩ := peel h
      obtain ⟨r,tr⟩ := peel k
      have e := first_equal (h.2.1 a (by simp)) (k.2.1 b (by simp)) he l r
      subst b
      have eq := List.append_cancel_left he
      rw [eq] at tl
      rw [ih tl tr]

/-- The witnesses of CompoundE, with the factor list explicit. -/
def Cutting (s : List Nat) (es : List (List Nat)) : Prop :=
  s = es.flatten ∧ (∀ e ∈ es, Element e) ∧ ∀ n, day n s = (es.map (day n)).flatten

theorem unique_cutting {s : List Nat} {es fs : List (List Nat)}
    (h : Cutting s es) (k : Cutting s fs) : es = fs :=
  unique_atoms (s:=s) ⟨h.1, fun e he => element_atom (h.2.1 e he), h.2.2⟩
    ⟨k.1, fun e he => element_atom (k.2.1 e he), k.2.2⟩

theorem full_iff_every (s : List Nat) :
    Full s ↔ CompoundE s ∧ ∀ es, Cutting s es → ∀ e ∈ elems, e ∈ es := by
  constructor
  · intro h
    refine ⟨full_compoundE h, ?_⟩
    obtain ⟨fs,E,F,D,V⟩ := h
    intro es he
    rw [unique_cutting he (show Cutting s fs from ⟨E,F,D⟩)]
    exact V
  · rintro ⟨⟨es,E,F,D⟩,h⟩
    exact ⟨es,E,F,D,h es ⟨E,F,D⟩⟩

/-! ## The converse direction for the species masks -/

private theorem index_check :
    allK (List.range 94) (fun i => Nat.beq (idxK (species i)) i) = true := by decide +kernel

theorem index_species {i : Nat} (hi : i < 94) : idxK (species i) = i :=
  Nat.eq_of_beq_eq_true (allK_true index_check i (List.mem_range.mpr hi))

private theorem or_clear (f : Nat → Nat) (j : Nat) (is : List Nat)
    (h : (orK f is).testBit j = false) : ∀ i ∈ is, (f i).testBit j = false := by
  induction is with
  | nil => simp
  | cons a is ih =>
    change (f a ||| orK f is).testBit j = false at h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h.1
    · exact ih h.2 i hi

/-- A zero bit gives a cutting all of whose elements avoid the indicated species. -/
theorem rmask_clear {i j : Nat} (hi : i < 94) (hj : j < 94) (t : Nat)
    (h : (rmask t i).testBit j = false) :
    CompoundP (fun e => e ∈ elems4 ∧ e ≠ species j) (day t (species i)) := by
  induction t generalizing i with
  | zero =>
    apply single_compound
    refine ⟨species_mem hi, ?_⟩
    intro eq
    rw [day_zero] at eq
    have he : i = j := by rw [← index_species hi, ← index_species hj, eq]
    change (2 ^ i).testBit j = false at h
    rw [Nat.testBit_two_pow, he] at h
    simp at h
  | succ t ih =>
    obtain ⟨eq,hc⟩ := look_species hi
    rw [day_succ, ← day_look, eq]
    apply chain_compound _ _ _ hc
    intro x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
    exact ih (decayRow_lt hi hk) (or_clear (rmask t) j (decayRow i) h k hk)

/-- A bit describes occurrence exactly, for any legitimate cutting of this descendant. -/
theorem rmask_exact {i j t : Nat} (hi : i < 94) (hj : j < 94)
    {es : List (List Nat)} (c : Cutting (day t (species i)) es) :
    (rmask t i).testBit j = true ↔ species j ∈ es := by
  constructor
  · intro b
    obtain ⟨ks,L,E,D,H⟩ := rmask_sound t i hi
    have f : Cutting (day t (species i)) (ks.map species) := by
      refine ⟨E, ?_, ?_⟩
      · intro x hx
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
        exact elems4_element (species_mem (L k hk))
      · intro n
        rw [List.map_map]
        exact D n
    rw [unique_cutting c f]
    exact List.mem_map.mpr ⟨j, H j b, rfl⟩
  · intro h
    cases b : (rmask t i).testBit j with
    | true => rfl
    | false =>
      obtain ⟨fs,E,F,D⟩ := rmask_clear hi hj t b
      have cf : Cutting (day t (species i)) fs := ⟨E,fun e he => elems4_element (F e he).1,D⟩
      rw [unique_cutting c cf] at h
      exact absurd rfl (F _ h).2

/-! ## Persistence, directly for Full with arbitrary transuranic parameters -/

/-- Replacing each block by one of its cuttings preserves every chosen sub-block. -/
private theorem regroup (ps : List (List Nat)) (h : ∀ p ∈ ps, CompoundE p) :
    ∃ es : List (List Nat), ps.flatten = es.flatten ∧ (∀ e ∈ es, Element e) ∧
      (∀ n, (ps.map (day n)).flatten = (es.map (day n)).flatten) ∧
      ∀ p ∈ ps, ∀ fs, Cutting p fs → ∀ e ∈ fs, e ∈ es := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp,fun _ => rfl,by simp⟩
  | cons a ps ih =>
    obtain ⟨xs,E,F,D⟩ := h a (by simp)
    obtain ⟨ys,E',F',D',H⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    refine ⟨xs ++ ys, ?_, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.flatten_append, E, E']
    · intro e he
      exact (List.mem_append.mp he).elim (F e) (F' e)
    · intro n
      rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, D, D']
    · intro p hp fs cf e he
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [unique_cutting cf (show Cutting _ xs from ⟨E,F,D⟩)] at he
        exact List.mem_append_left _ he
      · exact List.mem_append_right _ (H p hp fs cf e he)

private theorem common_species {i : Nat} (hi : i < 92) : species i ∈ elems := by
  have hl : i < elems.length := by rw [elems_length]; exact hi
  show (elems ++ [Pu 4,Np 4]).getD i [] ∈ elems
  rw [getD_app_left [] _ _ _ hl]
  exact getD_mem [] _ _ hl

theorem full_next {s : List Nat} (h : Full s) : Full (look s) := by
  obtain ⟨es,_,F,D,H⟩ := h
  have p : ∀ x ∈ es.map look, CompoundE x := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    exact element_look (F e he)
  obtain ⟨ys,E',F',D',V⟩ := regroup _ p
  have e1 : look s = (es.map look).flatten := D 1
  refine ⟨ys,e1.trans E',F',?_,?_⟩
  · intro n
    rw [day_look, ← day_succ, D (n+1), ← D' n, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    exact (day_look n e).symm
  · intro e he
    obtain ⟨j,hj,rfl⟩ := elems_species he
    obtain ⟨i,hi,hr⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp parents_ok j (List.mem_range.mpr hj))
    have hi' := List.mem_range.mp hi
    have hi94 : i < 94 := by omega
    obtain ⟨E,C⟩ := look_species hi94
    have row : Cutting (look (species i)) ((decayRow i).map species) := by
      refine ⟨E, ?_, ?_⟩
      · intro y hy
        obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
        exact elems4_element (species_mem (decayRow_lt hi94 hk))
      · intro n
        rw [E,chain_split _ C n]
    exact V _ (List.mem_map.mpr ⟨_,H _ (common_species hi'),rfl⟩) _ row _
      (List.mem_map.mpr ⟨j,by simpa using hr,rfl⟩)

/-- No restriction on the other elements, even when several isotope labels occur. -/
theorem persists {s : List Nat} (h : Full s) (t : Nat) : Full (day t s) := by
  induction t with
  | zero => exact h
  | succ t ih => exact full_next ih

/-! ## A shorter hand-over for the target Full -/

/-- The unused suffix need not have been cut into pieces. -/
private theorem with_tail (ps : List (List Nat)) (r : List Nat) (h : ChainR ps r) (n : Nat) :
    day n (ps.flatten ++ r) = (ps.map (day n)).flatten ++ day n r := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    obtain ⟨ha,hn,hc⟩ := h
    rw [List.flatten_cons, List.append_assoc, split_forever a _ ha hn, ih hc,
      List.map_cons, List.flatten_cons, List.append_assoc]

private theorem from_indexed {X : Nat → Prop} {s : List Nat} (h : HoldsI X s) :
    ∃ es, Cutting s es ∧ ∀ j, X j → species j ∈ es := by
  obtain ⟨is,L,E,D,H⟩ := h
  refine ⟨is.map species, ⟨E,?_,?_⟩, ?_⟩
  · intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact elems4_element (species_mem (L i hi))
  · intro n
    rw [List.map_map]
    exact D n
  · exact fun j hj => List.mem_map.mpr ⟨j,H j hj,rfl⟩

/-- Suppose the pieces already emitted collectively supply all 92 at time t.
Every remaining string r works as long as the cuts against it are permanent.
This concludes Full directly, without membership of any machine state in T7. -/
theorem direct_handover (pm : List (List Nat × Nat)) (r : List Nat) (t : Nat) (ht : 24 ≤ t)
    (hc : ChainR (pm.map Prod.fst) r)
    (hh : ∀ x ∈ pm, HoldsI (fun j => x.2.testBit j = true) (day t x.1))
    (hv : ∀ j, j < 92 → ∃ x ∈ pm, x.2.testBit j = true) :
    Full (day t ((pm.map Prod.fst).flatten ++ r)) := by
  let ps := pm.map Prod.fst
  let blocks := ps.map (day t) ++ [day t r]
  have evolution : ∀ n, day n (day t (ps.flatten ++ r)) = (blocks.map (day n)).flatten := by
    intro n
    rw [← day_add, with_tail ps r hc]
    simp only [blocks,List.map_append,List.flatten_append,List.map_cons,List.map_nil,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.map_map,day_add]
    congr 2
    apply List.map_congr_left
    intro p _
    exact day_add n t p
  have hblocks : ∀ p ∈ blocks, CompoundE p := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
      obtain ⟨es,⟨E,F,D⟩,_⟩ := from_indexed (hh x hx)
      exact ⟨es,E,F,D⟩
    · simp at hp
      rw [hp]
      exact every_string r t ht
  obtain ⟨es,E,F,D,V⟩ := regroup blocks hblocks
  have e : day t (ps.flatten ++ r) = blocks.flatten := by
    simpa [show day 0 = id by rfl] using evolution 0
  refine ⟨es,e.trans E,F,fun n => (evolution n).trans (D n),?_⟩
  intro a ha
  obtain ⟨j,hj,rfl⟩ := elems_species ha
  obtain ⟨x,hx,hbit⟩ := hv j hj
  obtain ⟨fs,cf,hs⟩ := from_indexed (hh x hx)
  have hm : day t x.1 ∈ blocks :=
    List.mem_append_left _ (List.mem_map.mpr ⟨x.1,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩)
  exact V _ hm fs cf _ (hs j hbit)

/-! ## An infinite family of witnesses -/

/-- Conway's Methuselum, with the last entry a single natural number. -/
def methuselum (m : Nat) : List Nat := [2,2,3,3,3,2,2,2,1,1,m]

def arsenic : List Nat :=
  [1,1,1,3,1,2,2,1,1,3,1,2,1,1,3,2,2,1,1,3,3,2,2,1,1,2]

theorem arsenic_id : species 80 = arsenic ∧ arsenic ∈ elems := by decide +kernel

/-- Check three representatives at day 24, then use exact-length paths of 26 steps. -/
theorem check24 :
    allK [2,3,4] (fun m => allK (atomsK (dayK 24 (methuselum m)))
      (fun e => isSp e && !(rmask 26 (idxK e)).testBit 80)) = true := by decide +kernel

private theorem finite_cases {m : Nat} (hm : m ∈ [2,3,4]) :
    CompoundP (fun e => e ∈ elems4 ∧ e ≠ arsenic) (day 50 (methuselum m)) := by
  have cert := allK_true check24 m hm
  rw [dayK_eq, atomsK_eq] at cert
  obtain ⟨eq,hc⟩ := atoms_ok (day 24 (methuselum m))
  rw [show 50 = 26 + 24 from rfl, day_add, ← eq]
  apply chain_compound _ _ _ hc
  intro e he
  have hs := allK_true cert e he
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨hi,ep⟩ := isSp_spec hs.1
  have h := rmask_clear hi (by decide : 80 < 94) 26 hs.2
  rw [ep, arsenic_id.1] at h
  exact h

/-- Substitution for 4 preserves the cutting and cannot turn another element into As. -/
private theorem substitute {m : Nat} (hm : ¬ Dig m) {s : List Nat} (hd : D4 s)
    (h : CompoundP (fun e => e ∈ elems4 ∧ e ≠ arsenic) s) :
    CompoundP (fun e => Element e ∧ e ≠ arsenic) (s.map (sub m)) := by
  obtain ⟨es,E,F,D⟩ := h
  refine ⟨es.map (List.map (sub m)), ?_, ?_, ?_⟩
  · rw [E,List.map_flatten]
  · intro x hx
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hm4,ha⟩ := F e he
    refine ⟨elems4_sub hm hm4,?_⟩
    intro eq
    have aa : arsenic ∈ elems4 := List.mem_append_left _ arsenic_id.2
    apply ha
    apply map_sub_inj hm _ _ (elems4_D4 hm4).1 (elems4_D4 aa).1
    rw [map_sub_id m arsenic (elems_all_dig arsenic_id.2),eq]
  · intro n
    rw [day_sub m n s hm hd, D, List.map_flatten, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e he
    exact (day_sub m n e hm (elems4_D4 (F e he).1)).symm

theorem avoids_arsenic {m : Nat} (hm : m ≠ 1) :
    CompoundP (fun e => Element e ∧ e ≠ arsenic) (day 50 (methuselum m)) := by
  by_cases d : Dig m
  · have h : m ∈ [2,3,4] := by simp [Dig] at d; simp; omega
    exact compoundP_mono (fun _ he => ⟨elems4_element he.1,he.2⟩) (finite_cases h)
  · have hd : D4 (methuselum 4) := D4b_D4 (by decide +kernel)
    have eq : methuselum m = (methuselum 4).map (sub m) := rfl
    rw [eq, day_sub m 50 _ d hd]
    exact substitute d (day_D4 50 hd) (finite_cases (m:=4) (by simp))

/-- No independent element cutting on day 50 can contain arsenic. -/
theorem no_arsenic {m : Nat} (hm : m ≠ 1) {es : List (List Nat)}
    (c : Cutting (day 50 (methuselum m)) es) : arsenic ∉ es := by
  obtain ⟨fs,E,F,D⟩ := avoids_arsenic hm
  have cf : Cutting (day 50 (methuselum m)) fs := ⟨E, fun e he => (F e he).1, D⟩
  rw [unique_cutting c cf]
  exact fun h => (F _ h).2 rfl

theorem late {m : Nat} (hm : m ≠ 1) : ¬ Full (day 50 (methuselum m)) := by
  rintro ⟨es,E,F,D,H⟩
  exact no_arsenic hm (es:=es) ⟨E,F,D⟩ (H _ arsenic_id.2)

/-- All of these seeds first hold every common element on day 51. -/
theorem methuselum_iff {m : Nat} (hm : m ≠ 1) (n : Nat) :
    Full (day n (methuselum m)) ↔ 51 ≤ n := by
  constructor
  · intro h
    by_cases b : 51 ≤ n
    · exact b
    have f := persists h (50-n)
    rw [← day_add, show 50-n+n = 50 by omega] at f
    exact absurd f (late hm)
  · exact chemical _ (by simp [methuselum]) (by simp [methuselum]) n

def witness : List Nat := [2,2,3,3,3,2,2,2,1,1,2]

theorem witness_50 : ¬ Full (day 50 witness) := late (m:=2) (by decide)

/-- Even for a single specified day, the universal property holds exactly from 51. -/
theorem sharp (n : Nat) :
    (∀ u : List Nat, u ≠ [] → u ≠ [2,2] → Full (day n u)) ↔ 51 ≤ n := by
  constructor
  · intro h
    by_cases hh : 51 ≤ n
    · exact hh
    have h0 : witness ≠ [] := by decide
    have h22 : witness ≠ [2,2] := by decide
    have f := h (day (50-n) witness) (day_ne _ _ h0) (fun he => h22 (day_eq_22 _ he))
    rw [← day_add, show n + (50-n) = 50 by omega] at f
    exact absurd f witness_50
  · exact fun hn u hu h22 => chemical u hu h22 n hn

/-- The least uniform starting day for the statement in the reader's note. -/
theorem sharp_from (N : Nat) :
    (∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n → Full (day n u)) ↔ 51 ≤ N := by
  exact ⟨fun h => (sharp N).mp (fun u hu h22 => h u hu h22 N (Nat.le_refl _)),
    fun h u hu h22 n hn => chemical u hu h22 n (Nat.le_trans h hn)⟩

/-- info: 'ChemicalSharp.unique_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique_atoms

/-- info: 'ChemicalSharp.full_iff_every' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms full_iff_every

/-- info: 'ChemicalSharp.rmask_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rmask_exact

/-- info: 'ChemicalSharp.direct_handover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct_handover

/-- info: 'ChemicalSharp.persists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms persists

/-- info: 'ChemicalSharp.no_arsenic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_arsenic

/-- info: 'ChemicalSharp.methuselum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms methuselum_iff

/-- info: 'ChemicalSharp.witness_50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms witness_50

/-- info: 'ChemicalSharp.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp

/-- info: 'ChemicalSharp.sharp_from' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp_from

end ChemicalSharp
