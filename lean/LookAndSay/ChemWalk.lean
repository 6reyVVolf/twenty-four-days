/-
ChemWalk.lean: a second search, which keeps count of the elements.

The search of `Search.lean` feeds the machine every seed the grammar allows and checks
that what comes out cuts into good strings. This one goes the same way and carries a
number with it: the 92 elements, as bits, that the pieces cut off so far will hold
42 days later (15 days to settle into elements, and 27 more). It may stop on a branch
as soon as all 92 bits are set, and hand the rest of the seed to the first search. At
the end of a seed all 92 must be set, unless nothing has been cut off yet and what
comes out is the empty string or 22.

Unlike the first search it needs no table of its own: from each of the two empty
machines it is one search, at most thirteen runs deep, because a seed that goes on
soon has all 92. `walkC_sound` proves what a successful search means.
-/
import LookAndSay.Species

namespace LookAndSay

/-! ### Sets of the 92, as bits -/

/-- All 92 bits, 0 to 91. -/
def FULL : Nat := 4951760157141521099596496895

theorem FULL_eq : FULL = 2 ^ 92 - 1 := by decide +kernel

/-- Every one of the 92 has its bit set in `m`. -/
def fullB (m : Nat) : Bool := Nat.beq (m &&& FULL) FULL

theorem fullB_true {m : Nat} (h : fullB m = true) : ∀ j, j < 92 → m.testBit j = true := by
  intro j hj
  have h1 : (m &&& FULL) = FULL := Nat.eq_of_beq_eq_true h
  have h2 : (m &&& FULL).testBit j = FULL.testBit j := by rw [h1]
  have hF : FULL.testBit j = true := by
    rw [FULL_eq, Nat.testBit_two_pow_sub_one]
    simpa using hj
  rw [Nat.testBit_and, hF, Bool.and_true] at h2
  exact h2

/-- The piece `a` settles into elements within fifteen days. -/
noncomputable def setK (a : List Nat) : Bool := setS 15 a

/-- The species that the piece `a` holds 42 days on, as bits. -/
noncomputable def covK (a : List Nat) : Nat := covS 27 15 a

noncomputable def covL (ps : List (List Nat)) : Nat := orK covK ps

theorem covK_sound {a : List Nat} (h : setK a = true) :
    HoldsI (fun j => (covK a).testBit j = true) (day 42 a) :=
  cov_sound 27 15 a h

/-! ### What a successful search means -/

/-- `Res fresh m r`: the string `r` is cut into pieces that split for ever from one
another; each piece comes with a number, and 42 days on it is a compound that holds
every species whose bit is set in its number; and each of the 92 whose bit is not set
in `m` has its bit set in the number of some piece. Or else nothing has been cut off
before (`fresh`), and `r` is the empty string or 22. -/
def Res (fresh : Bool) (m : Nat) (r : List Nat) : Prop :=
  (∃ pm : List (List Nat × Nat), r = (pm.map Prod.fst).flatten ∧ Chain (pm.map Prod.fst) ∧
      (∀ x ∈ pm, HoldsI (fun j => x.2.testBit j = true) (day 42 x.1)) ∧
      ∀ j, j < 92 → m.testBit j = false → ∃ x ∈ pm, x.2.testBit j = true) ∨
    (fresh = true ∧ (r = [] ∨ r = [2, 2]))

/-- Each piece with the number the kernel works out for it. -/
noncomputable def tag (ps : List (List Nat)) : List (List Nat × Nat) :=
  ps.map (fun a => (a, covK a))

theorem tag_fst : ∀ ps : List (List Nat), (tag ps).map Prod.fst = ps
  | [] => rfl
  | a :: ps => by
    show a :: (tag ps).map Prod.fst = a :: ps
    rw [tag_fst ps]

theorem zero_fst : ∀ ps : List (List Nat), (ps.map (fun a => (a, 0))).map Prod.fst = ps
  | [] => rfl
  | a :: ps => by
    show a :: (ps.map (fun a => (a, 0))).map Prod.fst = a :: ps
    rw [zero_fst ps]

theorem tag_holds {ps : List (List Nat)} (h : allK ps setK = true) :
    ∀ x ∈ tag ps, HoldsI (fun j => x.2.testBit j = true) (day 42 x.1) := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact covK_sound (allK_true h a ha)

theorem tag_cover {ps : List (List Nat)} {j : Nat} (h : (covL ps).testBit j = true) :
    ∃ x ∈ tag ps, x.2.testBit j = true := by
  obtain ⟨a, ha, hb⟩ := orK_bit covK j ps h
  exact ⟨(a, covK a), List.mem_map.mpr ⟨a, ha, rfl⟩, hb⟩

theorem chain_chainR : ∀ ps : List (List Nat), Chain ps → ChainR ps []
  | [], _ => trivial
  | _ :: rest, ⟨ha, hn, hc⟩ => ⟨ha, by simpa using hn, chain_chainR rest hc⟩

/-- Pieces that settle, cut off in front of what is already accounted for. -/
theorem res_app {fresh : Bool} {m : Nat} {ps : List (List Nat)} (pm2 : List (List Nat × Nat))
    (hs : allK ps setK = true)
    (hc : ChainR ps (pm2.map Prod.fst).flatten) (hc2 : Chain (pm2.map Prod.fst))
    (hh : ∀ x ∈ pm2, HoldsI (fun j => x.2.testBit j = true) (day 42 x.1))
    (hv : ∀ j, j < 92 → m.testBit j = false → (covL ps).testBit j = false →
      ∃ x ∈ pm2, x.2.testBit j = true) :
    Res fresh m (ps.flatten ++ (pm2.map Prod.fst).flatten) := by
  left
  refine ⟨tag ps ++ pm2, ?_, ?_, ?_, ?_⟩
  · rw [List.map_append, List.flatten_append, tag_fst]
  · rw [List.map_append, tag_fst]
    exact chainR_app _ _ hc hc2
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact tag_holds hs x hx
    · exact hh x hx
  · intro j hj hm
    cases hb : (covL ps).testBit j with
    | true =>
      obtain ⟨x, hx, hx2⟩ := tag_cover hb
      exact ⟨x, List.mem_append_left _ hx, hx2⟩
    | false =>
      obtain ⟨x, hx, hx2⟩ := hv j hj hm hb
      exact ⟨x, List.mem_append_right _ hx, hx2⟩

/-! ### The ends of a seed -/

/-- No piece, or the one piece 22. -/
noncomputable def isTriv (ps : List (List Nat)) : Bool :=
  List.casesOn (motive := fun _ => Bool) ps true
    (fun a t => List.casesOn (motive := fun _ => Bool) t (leqK a [2, 2]) (fun _ _ => false))

theorem isTriv_true {ps : List (List Nat)} (h : isTriv ps = true) :
    ps.flatten = [] ∨ ps.flatten = [2, 2] := by
  cases ps with
  | nil => exact Or.inl rfl
  | cons a t =>
    cases t with
    | nil =>
      have h' : leqK a [2, 2] = true := h
      rw [leqK_true a _ h']
      exact Or.inr rfl
    | cons b t =>
      have h' : false = true := h
      exact absurd h' Bool.false_ne_true

/-- The seed ends and `ps` is what comes out last: every piece settles, and with them
all 92 are there; or nothing was cut off before and `ps` is nothing or 22. -/
noncomputable def okEnd (fresh : Bool) (m : Nat) (ps : List (List Nat)) : Bool :=
  cond (allK ps setK) (cond (fullB (m ||| covL ps)) true (cond fresh (isTriv ps) false)) false

theorem okEnd_sound {fresh : Bool} {m : Nat} {s : List Nat}
    (h : okEnd fresh m (atoms s) = true) : Res fresh m s := by
  obtain ⟨h1, h2⟩ := atoms_ok s
  unfold okEnd at h
  cases hs : allK (atoms s) setK with
  | false =>
    rw [hs] at h
    exact absurd h Bool.false_ne_true
  | true =>
    rw [hs] at h
    cases hf : fullB (m ||| covL (atoms s)) with
    | true =>
      have key := res_app (fresh := fresh) (m := m) (ps := atoms s) [] hs
        (chain_chainR _ h2) trivial (fun x hx => by cases hx) (by
          intro j hj hm hb
          have hb2 := fullB_true hf j hj
          rw [Nat.testBit_or, hm, hb] at hb2
          exact absurd hb2 (by decide))
      have e : (atoms s).flatten ++ (([] : List (List Nat × Nat)).map Prod.fst).flatten = s := by
        rw [h1]
        simp
      rw [← e]
      exact key
    | false =>
      rw [hf] at h
      cases fresh with
      | false =>
        have h' : false = true := h
        exact absurd h' Bool.false_ne_true
      | true =>
        have h' : isTriv (atoms s) = true := h
        right
        refine ⟨rfl, ?_⟩
        rw [← h1]
        exact isTriv_true h'

noncomputable def endsC (fresh : Bool) (m p : Nat) (lv : List (Nat × Nat)) (buf : List Nat) :
    Bool :=
  cond (okEnd fresh m (atomsK (appK buf (flushAK lv []))))
    (allK [1, 2, 3] fun c =>
      cond (okc p c) (okEnd fresh m (atomsK (appK buf (flushAK lv [c, 4])))) true)
    false

theorem endsC_end {fresh : Bool} {m p : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : endsC fresh m p lv buf = true) :
    okEnd fresh m (atoms (buf ++ flushA lv [])) = true := by
  unfold endsC at h
  rw [atomsK_eq, appK_eq, flushAK_eq] at h
  cases e : okEnd fresh m (atoms (buf ++ flushA lv [])) with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true => rfl

theorem endsC_end4 {fresh : Bool} {m p : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : endsC fresh m p lv buf = true) {c : Nat} (hc : okc p c = true) :
    okEnd fresh m (atoms (buf ++ flushA lv [c, 4])) = true := by
  unfold endsC at h
  cases e : okEnd fresh m (atomsK (appK buf (flushAK lv []))) with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true =>
    rw [e] at h
    simp only [Bool.cond_true] at h
    have h2 := allK_true h c (in_123 (okc_dig hc))
    simp only [hc, Bool.cond_true] at h2
    rw [atomsK_eq, appK_eq, flushAK_eq] at h2
    exact h2

/-! ### The search -/

/-- The new output can be cut and `ps` is cut off. Every piece must settle. If all 92
are there now, the state left has only to be in the table of the first search, which
answers for the rest of the seed. If not, go on, with what these pieces add. -/
noncomputable def cutC (rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool)
    (m q d : Nat) (lv' : List (Nat × Nat)) (ps : List (List Nat)) (left : List Nat) : Bool :=
  cond (allK ps setK)
    (cond (fullB (m ||| covL ps)) (inTbl T7 ((q, d) :: lv') left)
      (rec false (m ||| covL ps) q d lv' left))
    false

/-- The seed goes on by a run `(c, d)`. -/
noncomputable def stepC (rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool)
    (fresh : Bool) (m p dp : Nat) (lv : List (Nat × Nat)) (buf : List Nat) (cd : Nat × Nat) :
    Bool :=
  cond (okc p cd.1 && !(cd.2.beq dp))
    (Prod.casesOn (motive := fun _ => Bool) (feedLK lv [cd.1, cd.2]) fun lv' out =>
      Prod.casesOn (motive := fun _ => Bool) (stripAllK (appK buf out)) fun ps left =>
        List.casesOn (motive := fun _ => Bool) ps (rec fresh m (nxt p cd.1) cd.2 lv' left)
          (fun _ _ => cutC rec m (nxt p cd.1) cd.2 lv' ps left))
    true

theorem stepC_true {rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {fresh : Bool} {m p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat} {c d : Nat}
    (h : stepC rec fresh m p dp lv buf (c, d) = true) (hc : okc p c = true) (hne : d ≠ dp) :
    ((stripAll (buf ++ (feedL lv [c, d]).2)).1 = [] ∧
      rec fresh m (nxt p c) d (feedL lv [c, d]).1 (buf ++ (feedL lv [c, d]).2) = true) ∨
    ((stripAll (buf ++ (feedL lv [c, d]).2)).1 ≠ [] ∧
      cutC rec m (nxt p c) d (feedL lv [c, d]).1 (stripAll (buf ++ (feedL lv [c, d]).2)).1
        (stripAll (buf ++ (feedL lv [c, d]).2)).2 = true) := by
  have hne' : d.beq dp = false := by simpa using hne
  have h' : cond (okc p c && !(d.beq dp))
      (List.casesOn (motive := fun _ => Bool) (stripAllK (appK buf (feedLK lv [c, d]).2)).1
        (rec fresh m (nxt p c) d (feedLK lv [c, d]).1 (stripAllK (appK buf (feedLK lv [c, d]).2)).2)
        (fun _ _ => cutC rec m (nxt p c) d (feedLK lv [c, d]).1
          (stripAllK (appK buf (feedLK lv [c, d]).2)).1
          (stripAllK (appK buf (feedLK lv [c, d]).2)).2))
      true = true := h
  rw [hc, hne', feedLK_eq, appK_eq, stripAllK_eq] at h'
  have S1 := (stripAll_ok (buf ++ (feedL lv [c, d]).2)).1
  generalize stripAll (buf ++ (feedL lv [c, d]).2) = s at h' S1 ⊢
  obtain ⟨ps, left⟩ := s
  cases ps with
  | nil =>
    have e : left = buf ++ (feedL lv [c, d]).2 := by simpa using S1
    subst e
    exact Or.inl ⟨rfl, h'⟩
  | cons q ps => exact Or.inr ⟨by simp, h'⟩

noncomputable def walkBodyC
    (rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool)
    (fresh : Bool) (m p dp : Nat) (lv : List (Nat × Nat)) (buf : List Nat) : Bool :=
  cond (endsC fresh m p lv buf) (allK cds (stepC rec fresh m p dp lv buf)) false

theorem walkBodyC_ends {rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {fresh : Bool} {m p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : walkBodyC rec fresh m p dp lv buf = true) : endsC fresh m p lv buf = true := by
  unfold walkBodyC at h
  cases e : endsC fresh m p lv buf with
  | false => rw [e] at h; exact absurd h Bool.false_ne_true
  | true => rfl

theorem walkBodyC_step {rec : Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool}
    {fresh : Bool} {m p dp : Nat} {lv : List (Nat × Nat)} {buf : List Nat}
    (h : walkBodyC rec fresh m p dp lv buf = true) {c d : Nat} (hc : Dig c) (hd : Dig d) :
    stepC rec fresh m p dp lv buf (c, d) = true := by
  have he := walkBodyC_ends h
  unfold walkBodyC at h
  rw [he] at h
  simp only [Bool.cond_true] at h
  exact allK_true h (c, d) (in_cds hc hd)

/-- The search, `fuel` runs deep: `fresh` says that nothing has been cut off yet, and
`m` holds the 92 that the pieces cut off so far account for. -/
noncomputable def walkC (fuel : Nat) :
    Bool → Nat → Nat → Nat → List (Nat × Nat) → List Nat → Bool :=
  Nat.rec (walkBodyC (fun _ _ _ _ _ _ => false)) (fun _ ih => walkBodyC ih) fuel

theorem walkC_rec (fuel : Nat) :
    ∃ rec, walkC fuel = walkBodyC rec ∧
      ∀ fresh m p dp lv buf, rec fresh m p dp lv buf = true →
        ∃ f, walkC f fresh m p dp lv buf = true := by
  cases fuel with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ => false, rfl, fun _ _ _ _ _ _ h => absurd h Bool.false_ne_true⟩
  | succ f => exact ⟨walkC f, rfl, fun _ _ _ _ _ _ h => ⟨f, h⟩⟩

/-- If the search succeeds from a state, then, fed any seed the grammar allows from
there, the machine's output is as `Res` says. -/
theorem walkC_sound (rs : List (Nat × Nat)) :
    ∀ fuel fresh m p dp lv buf, walkC fuel fresh m p dp lv buf = true → accW p dp rs = true →
    Res fresh m (buf ++ flushA lv (flat rs)) := by
  induction rs with
  | nil =>
    intro fuel fresh m p dp lv buf h _
    obtain ⟨rec, e, _⟩ := walkC_rec fuel
    rw [e] at h
    exact okEnd_sound (endsC_end (walkBodyC_ends h))
  | cons r rs ih =>
    obtain ⟨c, d⟩ := r
    intro fuel fresh m p dp lv buf h hA
    obtain ⟨rec, e, hrec⟩ := walkC_rec fuel
    rw [e] at h
    rw [accW_cons] at hA
    simp only [Bool.and_eq_true] at hA
    obtain ⟨hc, hA⟩ := hA
    by_cases hd4 : d = 4
    · -- the last run, whose digit is 4
      subst hd4
      simp at hA
      subst hA
      exact okEnd_sound (endsC_end4 (walkBodyC_ends h) hc)
    · have hd4' : d.beq 4 = false := by simpa using hd4
      rw [hd4'] at hA
      simp only [Bool.cond_false, Bool.and_eq_true] at hA
      obtain ⟨⟨hs, hdp⟩, hA3⟩ := hA
      have hne : d ≠ dp := by simpa using hdp
      have hflat : buf ++ flushA lv (flat ((c, d) :: rs)) =
          (buf ++ (feedL lv [c, d]).2) ++ flushA (feedL lv [c, d]).1 (flat rs) := by
        rw [flat_cons]
        have : c :: d :: flat rs = [c, d] ++ flat rs := rfl
        rw [this, flushA_app, List.append_assoc]
      rw [hflat]
      rcases stepC_true (walkBodyC_step h (okc_dig hc) ((small_dig d).mp hs)) hc hne with
        ⟨_, hr⟩ | ⟨_, hcut⟩
      · obtain ⟨f, hf⟩ := hrec _ _ _ _ _ _ hr
        exact ih f _ _ _ _ _ _ hf hA3
      · obtain ⟨S1, S2⟩ := stripAll_ok (buf ++ (feedL lv [c, d]).2)
        rw [← S1, List.append_assoc]
        unfold cutC at hcut
        cases hs' : allK (stripAll (buf ++ (feedL lv [c, d]).2)).1 setK with
        | false =>
          rw [hs'] at hcut
          exact absurd hcut Bool.false_ne_true
        | true =>
          rw [hs'] at hcut
          cases hf : fullB (m ||| covL (stripAll (buf ++ (feedL lv [c, d]).2)).1) with
          | true =>
            -- all 92 are there: the first search answers for the rest
            rw [hf] at hcut
            simp only [Bool.cond_true] at hcut
            obtain ⟨ps2, E2, C2, F2⟩ := all_decomp7 T7 G7 FUEL table_ok7 rs.length rs _ _ _ _
              (Nat.le_refl _) (inTbl_mem hcut) hA3
            have key := res_app (fresh := fresh) (m := m)
              (ps := (stripAll (buf ++ (feedL lv [c, d]).2)).1)
              (ps2.map (fun a => (a, 0))) hs'
              (by rw [zero_fst, ← E2]; exact S2 _)
              (by rw [zero_fst]; exact C2)
              (by
                intro x hx
                obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                have c15 : Compound4 (day 15 a) := good_ok7 (isGood_mem (F2 a ha))
                have c42 := compound4_day 27 c15
                rw [← day_add] at c42
                show HoldsI (fun j => (0 : Nat).testBit j = true) (day 42 a)
                apply holdsI_mono _ (compound4_holdsI c42)
                intro j hj
                rw [Nat.zero_testBit] at hj
                exact absurd hj Bool.false_ne_true)
              (by
                intro j hj hm hb
                have hb2 := fullB_true hf j hj
                rw [Nat.testBit_or, hm, hb] at hb2
                exact absurd hb2 (by decide))
            rw [zero_fst, ← E2] at key
            exact key
          | false =>
            rw [hf] at hcut
            simp only [Bool.cond_true, Bool.cond_false] at hcut
            obtain ⟨f, hf'⟩ := hrec _ _ _ _ _ _ hcut
            rcases ih f _ _ _ _ _ _ hf' hA3 with ⟨pm2, E2, C2, H2, V2⟩ | ⟨hfalse, _⟩
            · rw [E2]
              refine res_app pm2 hs' (by rw [← E2]; exact S2 _) C2 H2 ?_
              intro j hj hm hb
              have hmb : (m ||| covL (stripAll (buf ++ (feedL lv [c, d]).2)).1).testBit j = false := by
                rw [Nat.testBit_or, hm, hb, Bool.or_false]
              exact V2 j hj hmb
            · exact absurd hfalse Bool.false_ne_true

end LookAndSay
