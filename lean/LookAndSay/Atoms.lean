/-
Atoms.lean: each element is an atom. It cannot be cut in two parts that evolve
side by side for ever.
-/
import LookAndSay.Least

namespace LookAndSay

/-- `Uncut e`: every cut of `e` in two comes apart on some day. -/
def Uncut (e : List Nat) : Prop :=
  ∀ a b, a ≠ [] → b ≠ [] → e = a ++ b → ∃ n, day n e ≠ day n a ++ day n b

theorem uncut_atom {e : List Nat} (h0 : e ≠ []) (h : Uncut e) : Atom e := by
  refine ⟨h0, ?_⟩
  rintro ⟨a, b, ha, hb, E, D⟩
  obtain ⟨n, hn⟩ := h a b ha hb E
  exact hn (D n)

/-- Cut `e` into `a` and `b`. On day `n` the two sides, each on its own, are no longer
what the whole has become. -/
noncomputable def apartAt (e a b : List Nat) (n : Nat) : Bool :=
  cond (leqK (dayK n e) (appK (dayK n a) (dayK n b))) false true

/-- The same on some day up to the ninth. -/
noncomputable def apartK (e a b : List Nat) : Bool :=
  anyK [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] (apartAt e a b)

theorem apartK_true {e a b : List Nat} (h : apartK e a b = true) :
    ∃ n, day n e ≠ day n a ++ day n b := by
  obtain ⟨n, _, hn⟩ := anyK_true h
  refine ⟨n, ?_⟩
  intro E
  have : apartAt e a b n = false := by
    unfold apartAt
    rw [dayK_eq, dayK_eq, dayK_eq, appK_eq, ← E, leqK_refl]; rfl
  rw [this] at hn; exact Bool.false_ne_true hn

/-- The cuts of `e` after `i`, `i + 1`, ... digits, `fuel` of them, all come apart. -/
noncomputable def uncutFrom (e : List Nat) (fuel : Nat) : Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ ih i => cond (apartK e (takeK i e) (dropK i e)) (ih (i + 1)) false) fuel

theorem uncutFrom_true (e : List Nat) (fuel : Nat) : ∀ i, uncutFrom e fuel i = true →
    ∀ j, i ≤ j → j < i + fuel → apartK e (e.take j) (e.drop j) = true := by
  induction fuel with
  | zero => intro i _ j h1 h2; omega
  | succ f ih =>
    intro i h j h1 h2
    have h' : cond (apartK e (takeK i e) (dropK i e)) (uncutFrom e f (i + 1)) false = true := h
    cases a : apartK e (takeK i e) (dropK i e) with
    | false => rw [a] at h'; exact absurd h' Bool.false_ne_true
    | true =>
      rw [a] at h'
      by_cases hj : j = i
      · subst hj; rw [takeK_eq, dropK_eq] at a; exact a
      · exact ih (i + 1) h' j (by omega) (by omega)

/-- `e` is not empty, and every cut of it comes apart within nine days. -/
noncomputable def atomB (e : List Nat) : Bool :=
  List.casesOn e false (fun _ _ => uncutFrom e (e.length - 1) 1)

theorem take_len_app (a b : List Nat) : (a ++ b).take a.length = a := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih]

theorem drop_len_app (a b : List Nat) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih]

theorem atomB_sound {e : List Nat} (h : atomB e = true) : e ≠ [] ∧ Uncut e := by
  cases e with
  | nil => exact absurd h Bool.false_ne_true
  | cons x e' =>
    refine ⟨by simp, ?_⟩
    intro a b ha hb E
    have h' : uncutFrom (x :: e') ((x :: e').length - 1) 1 = true := h
    have hl : (x :: e').length = a.length + b.length := by rw [E]; simp
    have ha' : 1 ≤ a.length := by
      cases a with
      | nil => exact absurd rfl ha
      | cons _ _ => simp
    have hb' : 1 ≤ b.length := by
      cases b with
      | nil => exact absurd rfl hb
      | cons _ _ => simp
    have key := uncutFrom_true _ _ 1 h' a.length ha' (by omega)
    rw [E, take_len_app, drop_len_app] at key
    rw [E]
    exact apartK_true key

/-- The 92 and the two that end in 4: every cut of every one comes apart within nine days. -/
theorem atoms_all : allK elems4 atomB = true := by decide +kernel

def D4b (s : List Nat) : Bool := s.all d4b && norun4 0 0 s

theorem D4b_D4 {s : List Nat} (h : D4b s = true) : D4 s := by
  unfold D4b at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fun x hx => d4b_d4 (List.all_eq_true.mp h.1 x hx), h.2⟩

/-- Every beginning and every end of the two that end in 4 is a string of 1s to 4s
with no digit four times running. -/
theorem parts_ok : [Pu 4, Np 4].all (fun e =>
    (List.range (e.length + 1)).all (fun i => D4b (e.take i) && D4b (e.drop i))) = true := by
  decide +kernel

theorem parts_of {e : List Nat} (he : e ∈ [Pu 4, Np 4]) (i : Nat) (hi : i ≤ e.length) :
    D4 (e.take i) ∧ D4 (e.drop i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp parts_ok e he) i
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at h
  exact ⟨D4b_D4 h.1, D4b_D4 h.2⟩

theorem map_sub_inj {M : Nat} (hM : ¬ Dig M) (x : List Nat) : ∀ y : List Nat,
    (∀ a ∈ x, D4d a) → (∀ a ∈ y, D4d a) → x.map (sub M) = y.map (sub M) → x = y := by
  induction x with
  | nil =>
    intro y _ _ e
    cases y with
    | nil => rfl
    | cons b y => simp at e
  | cons a x ih =>
    intro y hx hy e
    cases y with
    | nil => simp at e
    | cons b y =>
      simp only [List.map_cons, List.cons.injEq] at e
      have h1 : a = b := sub_inj hM (hx a (by simp)) (hy b (by simp)) e.1
      have h2 : x = y := ih y (fun c hc => hx c (by simp [hc])) (fun c hc => hy c (by simp [hc])) e.2
      rw [h1, h2]

/-- With `M` for 4, a string that cannot be cut still cannot be cut. -/
theorem uncut_sub {M : Nat} {e : List Nat} (hM : ¬ Dig M) (hD : D4 e)
    (hP : ∀ i, i ≤ e.length → D4 (e.take i) ∧ D4 (e.drop i)) (hC : Uncut e) :
    Uncut (e.map (sub M)) := by
  intro a b ha hb E
  have La : a.length ≤ e.length := by
    have := congrArg List.length E
    simp at this; omega
  have Ea : a = (e.take a.length).map (sub M) := by
    rw [List.map_take, E, take_len_app]
  have Eb : b = (e.drop a.length).map (sub M) := by
    rw [List.map_drop, E, drop_len_app]
  obtain ⟨Da, Db⟩ := hP a.length La
  obtain ⟨n, hn⟩ := hC (e.take a.length) (e.drop a.length)
    (by intro z; rw [z] at Ea; exact ha (by simpa using Ea))
    (by intro z; rw [z] at Eb; exact hb (by simpa using Eb))
    (List.take_append_drop _ _).symm
  refine ⟨n, ?_⟩
  intro F
  apply hn
  apply map_sub_inj hM _ _ (day_D4 n hD).1
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (day_D4 n Da).1 c hc
    · exact (day_D4 n Db).1 c hc
  · rw [List.map_append, ← day_sub M n e hM hD, ← day_sub M n _ hM Da, ← day_sub M n _ hM Db,
      ← Ea, ← Eb]
    exact F

/-- Each element, common or transuranic, is an atom: it cannot be cut in two parts
that evolve side by side for ever. -/
theorem element_atom {e : List Nat} (h : Element e) : Atom e := by
  have A4 : ∀ x ∈ elems4, x ≠ [] ∧ Uncut x := fun x hx => atomB_sound (allK_true atoms_all x hx)
  rcases h with he | ⟨m, hm, rfl | rfl⟩
  · obtain ⟨h0, hu⟩ := A4 e (by simp [elems4, he])
    exact uncut_atom h0 hu
  · apply uncut_atom (by simp [Pu])
    rw [← Pu_sub m]
    exact uncut_sub hm (elems4_D4 Pu4_mem) (fun i hi => parts_of (by simp) i hi) (A4 _ Pu4_mem).2
  · apply uncut_atom (by simp [Np])
    rw [← Np_sub m]
    exact uncut_sub hm (elems4_D4 Np4_mem) (fun i hi => parts_of (by simp) i hi) (A4 _ Np4_mem).2

end LookAndSay
