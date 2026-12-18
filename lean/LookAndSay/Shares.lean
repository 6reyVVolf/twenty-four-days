/-
Shares.lean: what share of a string's atoms each element has, for every string.

`Abundance.lean` counts the atoms of each kind among the descendants of a species. Here
the counts are carried to elements, transuranic ones too, and to whole strings; and one
day's check of the table is shown to bound every element's share for ever, as in
`Growth.lean`: if the share of species `j` among the descendants of every species but
hydrogen lies between two bounds on one day, with a little to spare, it does on the next,
since the next day's counts are sums of this day's. The room to spare pays for the atoms
of hydrogen, which do not multiply. `shares_of_table`, at the end, is the form that
`PeriodicTable.lean` uses: one day's check for each of the 92 gives a whole table.
-/
import LookAndSay.Abundance

namespace LookAndSay

/-! ### From species to elements -/

theorem species_elems {j : Nat} (hj : j < 92) : species j ∈ elems := by
  have h : j < elems.length := by rw [elems_length]; exact hj
  show (elems ++ [Pu 4, Np 4]).getD j [] ∈ elems
  rw [getD_app_left [] elems _ j h]
  exact getD_mem [] elems j h

/-- No two of the 92 are the same string. -/
theorem species_inj_check : (List.range 92).all (fun a => (List.range 92).all (fun b =>
    a == b || !(species a == species b))) = true := by
  decide +kernel

theorem species_inj {a b : Nat} (ha : a < 92) (hb : b < 92) (h : species a = species b) :
    a = b := by
  have h1 := List.all_eq_true.mp species_inj_check a (List.mem_range.mpr ha)
  have h2 := List.all_eq_true.mp h1 b (List.mem_range.mpr hb)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h2
  rcases h2 with h2 | h2
  · exact h2
  · exact absurd h h2

/-- With `M` for 4, species `k` is the common species `j` only if it is that species. -/
theorem sub_species_eq {M k j : Nat} (hM : ¬ Dig M) (hk : k < 94) (hj : j < 92) :
    (species k).map (sub M) = species j ↔ k = j := by
  constructor
  · intro h
    by_cases hk92 : k < 92
    · rw [map_sub_id M _ (elems_all_dig (species_elems hk92))] at h
      exact species_inj hk92 hj h
    · exfalso
      have hmem : M ∈ (species k).map (sub M) := by
        have : k = 92 ∨ k = 93 := by omega
        rcases this with rfl | rfl
        · rw [species_92, Pu_sub]; simp [Pu]
        · rw [species_93, Np_sub]; simp [Np]
      rw [h] at hmem
      exact hM (elems_all_dig (species_elems hj) M hmem)
  · rintro rfl
    exact map_sub_id M _ (elems_all_dig (species_elems hj))

/-- Every element is one of the ninety-four species with some number for 4. It is
hydrogen exactly when the species is number 3. -/
theorem element_idx {e : List Nat} (h : Element e) :
    ∃ i M, i < 94 ∧ ¬ Dig M ∧ e = (species i).map (sub M) ∧ (i = 3 ↔ e = [2,2]) := by
  have key : ∀ i M, i < 94 → ¬ Dig M → e = (species i).map (sub M) →
      ∃ i M, i < 94 ∧ ¬ Dig M ∧ e = (species i).map (sub M) ∧ (i = 3 ↔ e = [2,2]) := by
    intro i M hi hM he
    refine ⟨i, M, hi, hM, he, ?_⟩
    rw [he, ← species_3]
    exact (sub_species_eq hM hi (by decide)).symm
  rcases h with he | ⟨m, hm, rfl | rfl⟩
  · obtain ⟨i, hi, rfl⟩ := mem_getD elems4 [] (List.mem_append_left _ he : e ∈ elems4)
    rw [elems4_length] at hi
    exact key i 4 hi not_dig_4 (map_sub_id 4 _ (elems_all_dig he)).symm
  · exact key 92 m (by decide) hm (by rw [species_92, Pu_sub])
  · exact key 93 m (by decide) hm (by rw [species_93, Np_sub])

/-- Counting a common species among strings written with `M` for 4 is counting its
number. -/
theorem occ_sub {M : Nat} (hM : ¬ Dig M) {j : Nat} (hj : j < 92) :
    ∀ is : List Nat, (∀ x ∈ is, x < 94) →
      occ (species j) (is.map (fun k => (species k).map (sub M))) = cntI j is := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro L
    have hk := L k (by simp)
    have iff := sub_species_eq hM hk hj
    rw [List.map_cons]
    simp only [occ, cntI]
    rw [ih (fun x hx => L x (by simp [hx]))]
    by_cases hkj : k = j
    · subst hkj
      have e := iff.mpr rfl
      simp [e]
    · have ne : ¬ (species k).map (sub M) = species j := fun h => hkj (iff.mp h)
      simp [ne, hkj]

/-- **The atoms of an element's descendants.** Every element has, day by day, a cutting
with the numbers of atoms that the table gives for one of the ninety-four species: of
each common species `j`, `scnt j t i`; in all, `stot t i`. -/
theorem element_cnt {e : List Nat} (h : Element e) :
    ∃ i, i < 94 ∧ (i = 3 ↔ e = [2,2]) ∧ ∀ t, ∃ fs : List (List Nat), Cut (day t e) fs ∧
      (∀ j, j < 92 → occ (species j) fs = scnt j t i) ∧ fs.length = stot t i := by
  obtain ⟨i, M, hi, hM, rfl, h3⟩ := element_idx h
  refine ⟨i, hi, h3, fun t => ?_⟩
  obtain ⟨is, L, E, D, C, T⟩ := cnt_species t i hi
  have d4 : D4 (species i) := elems4_D4 (species_mem hi)
  refine ⟨is.map (fun k => (species k).map (sub M)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [day_sub M t (species i) hM d4, E, List.map_flatten, List.map_map]
    rfl
  · intro f hf
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hf
    exact elems4_sub hM (species_mem (L k hk))
  · intro n
    rw [day_sub M t (species i) hM d4, day_sub M n _ hM (day_D4 t d4), D n, List.map_flatten,
      List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k hk
    exact (day_sub M n (species k) hM (elems4_D4 (species_mem (L k hk)))).symm
  · intro j hj
    rw [occ_sub hM hj is L, C j]
  · rw [List.length_map, T]

/-! ### One day's check holds for ever -/

/-- Adding up a row, from below. `c` is the numbers of atoms of one kind on one day and
`T` the numbers of atoms in all; a hydrogen is one atom. -/
theorem srow_lower (lo S : Nat) (c T : Nat → Nat) (js : List Nat) (hT3 : T 3 = 1)
    (h : ∀ k, k ∈ js → k ≠ 3 → lo * (T k + 2) ≤ S * c k) :
    lo * (js.map T).sum + 2 * lo * cntN js ≤ S * (js.map c).sum + lo * cntH js := by
  induction js with
  | nil => simp [cntN, cntH]
  | cons k ks ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, cntN, cntH]
    by_cases hk : k = 3
    · subst hk
      rw [hT3]
      simp only [↓reduceIte]
      grind
    · have hkk := h k (List.mem_cons_self ..) hk
      simp only [hk, ↓reduceIte]
      grind

/-- Adding up a row, from above. `e` is what one atom of hydrogen adds to `S` times the
count: `S` if hydrogen is the kind counted, and 0 if not. -/
theorem srow_upper (up S D e : Nat) (c T : Nat → Nat) (js : List Nat) (hT3 : T 3 = 1)
    (hc3 : S * c 3 = e) (h : ∀ k, k ∈ js → k ≠ 3 → S * c k + D ≤ up * T k) :
    S * (js.map c).sum + D * cntN js + up * cntH js ≤ up * (js.map T).sum + e * cntH js := by
  induction js with
  | nil => simp [cntN, cntH]
  | cons k ks ih =>
    have ih' := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, List.sum_cons, cntN, cntH]
    by_cases hk : k = 3
    · subst hk
      rw [hT3]
      simp only [↓reduceIte]
      grind
    · have hkk := h k (List.mem_cons_self ..) hk
      simp only [hk, ↓reduceIte]
      grind

/-- `InvS j lo up S D n`: on day `n`, among the descendants of every species but
hydrogen, species `j` has at least `lo/S` of the atoms, counting two atoms more than
there are, and at most `up/S` of them, with `D/S` of an atom to spare. -/
def InvS (j lo up S D n : Nat) : Prop :=
  ∀ i, i < 94 → i ≠ 3 →
    lo * (stot n i + 2) ≤ S * scnt j n i ∧ S * scnt j n i + D ≤ up * stot n i

theorem invS_step {j lo up S D e n : Nat} (hc3 : ∀ n, S * scnt j n 3 = e)
    (hDe : 2 * e ≤ 2 * up + D) (h : InvS j lo up S D n) : InvS j lo up S D (n + 1) := by
  intro i hi h3
  have L := srow_lower lo S (scnt j n) (stot n) (decayRow i) (stot_3 n)
    (fun k hk hk3 => (h k (decayRow_lt hi hk) hk3).1)
  have U := srow_upper up S D e (scnt j n) (stot n) (decayRow i) (stot_3 n) (hc3 n)
    (fun k hk hk3 => (h k (decayRow_lt hi hk) hk3).2)
  have R := row_ok hi h3
  rw [scnt_succ, stot_succ]
  constructor
  · have R1 := Nat.mul_le_mul_left lo R
    grind
  · have R2 := Nat.mul_le_mul_left D R
    have R3 := Nat.mul_le_mul_right (cntH (decayRow i)) hDe
    grind

theorem invS_forever {j lo up S D e N : Nat} (hc3 : ∀ n, S * scnt j n 3 = e)
    (hDe : 2 * e ≤ 2 * up + D) (h : InvS j lo up S D N) : ∀ n, N ≤ n → InvS j lo up S D n := by
  intro n hn
  induction n with
  | zero =>
    have : N = 0 := by omega
    subst this; exact h
  | succ n ih =>
    by_cases e' : N = n + 1
    · subst e'; exact h
    · exact invS_step hc3 hDe (ih (by omega))

/-! ### From elements to strings -/

/-- The descendants of a list of elements, `m` days on, cut into elements; with the two
sums that `srow_lower` and `srow_upper` make for a row, made for the list. -/
theorem joinE (m : Nat) (es : List (List Nat)) (F : ∀ e ∈ es, Element e) :
    ∃ fs : List (List Nat), (es.map (day m)).flatten = fs.flatten ∧ (∀ f ∈ fs, Element f) ∧
      (∀ n, (es.map (fun e => day n (day m e))).flatten = (fs.map (day n)).flatten) ∧
      ∀ j lo up S D e, j < 92 → S * scnt j m 3 = e → InvS j lo up S D m →
        lo * fs.length + 2 * lo * cntNe es ≤ S * occ (species j) fs + lo * cntHe es ∧
        S * occ (species j) fs + D * cntNe es + up * cntHe es ≤ up * fs.length + e * cntHe es := by
  induction es with
  | nil =>
    refine ⟨[], rfl, by simp, fun _ => rfl, ?_⟩
    intro j lo up S D e _ _ _
    simp [occ, cntNe, cntHe]
  | cons a es ih =>
    obtain ⟨fs2, A2, B2, C2, K2⟩ := ih (fun x hx => F x (List.mem_cons_of_mem _ hx))
    obtain ⟨i, hi, h3, G⟩ := element_cnt (F a (List.mem_cons_self ..))
    obtain ⟨fs1, ⟨A1, B1, C1⟩, O1, T1⟩ := G m
    refine ⟨fs1 ++ fs2, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.flatten_cons, List.flatten_append, A1, A2]
    · intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact B1 f hf
      · exact B2 f hf
    · intro n
      rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, C1 n, C2 n]
    · intro j lo up S D e hj he hI
      obtain ⟨L2, U2⟩ := K2 j lo up S D e hj he hI
      rw [occ_append, List.length_append, O1 j hj, T1]
      simp only [cntNe, cntHe]
      by_cases ha : a = [2,2]
      · have i3 : i = 3 := h3.mpr ha
        subst i3
        rw [stot_3]
        simp only [ha, ↓reduceIte]
        constructor <;> grind
      · have i3 : i ≠ 3 := fun h => ha (h3.mp h)
        obtain ⟨L1, U1⟩ := hI i hi i3
        simp only [ha, ↓reduceIte]
        constructor <;> grind

/-- If, on day `N`, species `j` has between `lo/S` and `up/S` of the atoms among the
descendants of every species but hydrogen, with the room that `InvS` asks for, then
from day `N + 24` on every string but the empty one and 22 has a cutting in which
species `j` has between `lo/S` and `up/S` of the atoms; and it is one cutting for all
the species `j` and bounds of which that is so. The two hypotheses before `InvS` are
about hydrogen, an atom of which stays one atom: `e` is `S` when `j` is hydrogen and 0
when it is not, and when `j` is hydrogen `D` must be at least twice what `up` falls
short of `S`. -/
theorem shares_of_inv (N : Nat) (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat)
    (hn : N + 24 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧
      ∀ j lo up S D e, j < 92 → (∀ k, S * scnt j k 3 = e) → 2 * e ≤ 2 * up + D →
        InvS j lo up S D N →
        lo * es.length ≤ S * occ (species j) es ∧ S * occ (species j) es ≤ up * es.length := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 24 := ⟨n - 24, by omega⟩
  obtain ⟨es, E, F, D0⟩ := every_string u 24 (Nat.le_refl _)
  obtain ⟨fs, A, B, C, K⟩ := joinE m es F
  have NH : NoHH es := by
    apply noHH_of_norun
    rw [← E]
    exact look_norun (day 23 u)
  obtain ⟨C1, _⟩ := cnt_bound es NH
  have K1 : 1 ≤ cntNe es := by
    apply Nat.pos_of_ne_zero
    intro h0
    rcases all_hydrogen es h0 NH with e | e
    · rw [e] at E; exact hu (day_eq_nil 24 E)
    · rw [e] at E; exact h22 (day_eq_22 24 E)
  refine ⟨fs, ⟨?_, B, ?_⟩, ?_⟩
  · rw [day_add m 24 u, D0 m]
    exact A
  · intro k
    rw [← day_add, ← Nat.add_assoc, day_add (k + m) 24 u, D0 (k + m), ← C k]
    congr 1
    apply List.map_congr_left
    intro a _
    exact day_add k m a
  · intro j lo up S D e hj hc3 hDe hI
    have I := invS_forever hc3 hDe hI m (by omega)
    obtain ⟨Lw, Up⟩ := K j lo up S D e hj (hc3 m) I
    have Hb : cntHe es ≤ 2 * cntNe es := by omega
    constructor
    · have h1 := Nat.mul_le_mul_left lo Hb
      grind
    · have h2 := Nat.mul_le_mul_right (cntHe es) hDe
      have h3 := Nat.mul_le_mul_left D Hb
      grind

/-! ### A whole table at once -/

/-- The check of one day, for Lean's kernel: `InvS` on day `N`, as a computation. -/
noncomputable def invSB (j lo up S D N : Nat) : Bool :=
  (List.range 94).all (fun i => i == 3 ||
    (Nat.ble (lo * (stot N i + 2)) (S * scnt j N i) &&
      Nat.ble (S * scnt j N i + D) (up * stot N i)))

theorem invS_of_check {j lo up S D N : Nat} (h : invSB j lo up S D N = true) :
    InvS j lo up S D N := by
  intro i hi h3
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Nat.ble_eq] at hh
  rcases hh with hh | hh
  · exact absurd hh h3
  · exact hh

/-- The room that `InvS` is given on the upper side. For hydrogen, species 3, it is
twice what hydrogen's upper bound `up3` falls short of `S`; the other species need none. -/
def spareH (S up3 j : Nat) : Nat := cond (Nat.beq j 3) (2 * (S - up3)) 0

/-- **Bounds for all 92 at once.** If on day `N` of the decay table `InvS` holds for each
of the 92 common species `j`, with bounds `lo j` and `up j` out of `S` and with the room
`spareH`, then from day `N + 24` on every string but the empty one and 22 has a cutting
into elements in which each species `j` has between `lo j` and `up j` in every `S` of the
atoms, both ends included. It is one cutting for all 92. -/
theorem shares_of_table (N S : Nat) (lo up : Nat → Nat)
    (I : ∀ j, j < 92 → InvS j (lo j) (up j) S (spareH S (up 3) j) N)
    (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) (n : Nat) (hn : N + 24 ≤ n) :
    ∃ es : List (List Nat), Cut (day n u) es ∧ ∀ j, j < 92 →
      lo j * es.length ≤ S * occ (species j) es ∧ S * occ (species j) es ≤ up j * es.length := by
  obtain ⟨es, hc, H⟩ := shares_of_inv N u hu h22 n hn
  refine ⟨es, hc, fun j hj => ?_⟩
  refine H j _ _ _ (spareH S (up 3) j) (cond (Nat.beq j 3) S 0) hj ?_ ?_ (I j hj)
  · intro k
    rw [scnt_3]
    by_cases h : j = 3
    · subst h; simp
    · have hb : Nat.beq j 3 = false := by
        cases hb : Nat.beq j 3 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hb]
  · unfold spareH
    by_cases h : j = 3
    · subst h
      show 2 * S ≤ 2 * up 3 + 2 * (S - up 3)
      omega
    · have hb : Nat.beq j 3 = false := by
        cases hb : Nat.beq j 3 with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [hb]

end LookAndSay
