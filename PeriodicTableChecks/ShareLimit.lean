/-
Convergence of each common atom share, in the same integer formulation as growth_limit.
This adapts the holmium argument of LookAndSay.Limit to the counts of LookAndSay.Shares.
The starting interval [0,3] allows two whole atoms of reserve even on day zero.
No entry from either abundance table is needed.
-/
import LookAndSay.Limit
import LookAndSay.Shares

open LookAndSay
namespace ShareLimit

/-- Each atom has between one and forty-two symbols, including the two isotopes. -/
private theorem sizes : (List.range 94).all (fun i =>
    decide (1 ≤ (species i).length ∧ (species i).length ≤ 42)) = true := by decide +kernel

private theorem sum_sizes (n : Nat) (ks : List Nat)
    (h : ∀ i ∈ ks, stot n i ≤ slen n i ∧ slen n i ≤ 42 * stot n i) :
    (ks.map (stot n)).sum ≤ (ks.map (slen n)).sum ∧
    (ks.map (slen n)).sum ≤ 42 * (ks.map (stot n)).sum := by
  induction ks with
  | nil => simp
  | cons i is ih =>
    have a := h i (List.mem_cons_self ..)
    have b := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem compare_sizes (n i : Nat) (hi : i < 94) :
    stot n i ≤ slen n i ∧ slen n i ≤ 42 * stot n i := by
  induction n generalizing i with
  | zero =>
    rw [stot_zero, slen_zero]
    exact of_decide_eq_true (List.all_eq_true.mp sizes i (List.mem_range.mpr hi))
  | succ n ih =>
    rw [stot_succ, slen_succ]
    exact sum_sizes n _ (fun k hk => ih k (decayRow_lt hi hk))

/-- The same pivot, with a factor of 42 for the change of denominator. -/
def c : Nat := 42 * factC + 41
theorem c_pos : 1 ≤ c := by unfold c; omega

private theorem pivot_size {i : Nat} (hi : i < 94) (n : Nat) :
    4 * stot (n + 40 + 16) i ≤ (c + 1) * stot (n + 40) 24 := by
  have a := (compare_sizes (n + 40 + 16) i hi).1
  have b := le_C_pivot hi n
  have g := Nat.mul_le_mul_left (factC + 1) (compare_sizes (n + 40) 24 (by decide)).2
  have e : (factC + 1) * (42 * stot (n + 40) 24) = (c + 1) * stot (n + 40) 24 := by
    unfold c
    grind
  omega

/-- The existing lower bound for growth supplies as many atoms as needed. -/
private theorem enough (N B i : Nat) (hi : i < 94) (h3 : i ≠ 3) :
    B ≤ stot (N + 42 * B + 40 + 16) i := by
  have h : Br 1000 303 1 55 := inv_of_check (by decide +kernel)
  have h1 := br_large h (by decide) hi h3 (N + 42 * B + 1)
  have e : 55 + (N + 42 * B + 1) = N + 42 * B + 40 + 16 := by omega
  rw [e] at h1
  have h2 := (compare_sizes (N + 42 * B + 40 + 16) i hi).2
  omega

def Band (j Q d w n : Nat) := InvS j d (d + w) Q (2 * Q) n

private theorem Hcount (j Q n : Nat) :
    Q * scnt j n 3 = (if j = 3 then Q else 0) := by
  rw [scnt_3]
  split <;> simp

private theorem later {j Q d w N : Nat} (h : Band j Q d w N) :
    ∀ m, N ≤ m → Band j Q d w m :=
  invS_forever (Hcount j Q) (by split <;> omega) h

/-- Follow one chosen child. The other children obey the ordinary bounds because
the remaining non-hydrogen children can absorb all the hydrogen in the row. -/
private theorem one {j Q d w m i k : Nat} (h : Band j Q d w m) (hi : i < 94)
    (h3 : i ≠ 3) (hk : k ∈ decayRow i) (hk3 : k ≠ 3) :
    d * stot (m+1) i + Q * scnt j m k ≤ Q * scnt j (m+1) i + d * stot m k ∧
    Q * scnt j (m+1) i + (d+w) * stot m k ≤ (d+w) * stot (m+1) i + Q * scnt j m k := by
  obtain ⟨s,t,e⟩ := List.append_of_mem hk
  have r := rest_ok hi h3 hk3 e
  have hm : ∀ a ∈ s ++ t, a < 94 := by
    intro a ha
    apply decayRow_lt hi
    rw [e]
    rcases List.mem_append.mp ha with ha | ha
    · exact List.mem_append_left _ ha
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
  have l := srow_lower d Q (scnt j m) (stot m) (s ++ t) (stot_3 m)
    (fun a ha ha3 => (h a (hm a ha) ha3).1)
  have u := srow_upper (d+w) Q (2*Q) _ (scnt j m) (stot m) (s ++ t)
    (stot_3 m) (Hcount j Q m) (fun a ha ha3 => (h a (hm a ha) ha3).2)
  have ld := Nat.mul_le_mul_left d r
  have uq := Nat.mul_le_mul_left Q r
  have ub := Nat.mul_le_mul_right (cntH (s ++ t)) (show (if j = 3 then Q else 0) ≤ Q by
    split <;> omega)
  rw [stot_succ, scnt_succ, e, split_sum, split_sum]
  constructor <;> grind

private theorem along {j Q d w n : Nat} (h : Band j Q d w n) :
    ∀ t i, i < 94 → i ≠ 3 → path 24 t i = true →
      d * stot (n+t) i + Q * scnt j n 24 ≤ Q * scnt j (n+t) i + d * stot n 24 ∧
      Q * scnt j (n+t) i + (d+w) * stot n 24 ≤ (d+w) * stot (n+t) i + Q * scnt j n 24 := by
  intro t
  induction t with
  | zero =>
    intro i _ _ hp
    rw [path_zero] at hp
    rw [Nat.eq_of_beq_eq_true hp, Nat.add_zero]
    omega
  | succ t ih =>
    intro i hi h3 hp
    rw [path_succ] at hp
    obtain ⟨k, hk, hf⟩ := someK_true hp
    have hk3 : k ≠ 3 := by
      intro he
      subst k
      exact absurd (path_from_3 24 t hf) (by decide)
    have a := one (later h (n+t) (by omega)) hi h3 hk hk3
    have b := ih k (decayRow_lt hi hk) hk3 hf
    rw [← Nat.add_assoc]
    omega

/-- Narrow the band at the end opposite the pivot. Here b and x count all atoms,
while a and y count only the species being measured. K is one more than the
new width numerator per old unit. -/
private theorem moveLo (K Q d w b a x y : Nat) (hw : 1 ≤ w)
    (mid : (2*d + w) * b ≤ 2 * (Q * a))
    (h : d*x + Q*a ≤ Q*y + d*b) (hx : 4*x ≤ K*b) (big : 2*K*d + 2 ≤ x) :
    (K*d + w) * (x+2) ≤ K*Q*y := by
  have g : 2 * (d*x) + w*b ≤ 2 * (Q*y) := by grind
  have g1 := Nat.mul_le_mul_left K g
  have g2 := Nat.mul_le_mul_left w hx
  have g3 := Nat.mul_le_mul_left w big
  have g4 : w * (2*K*d) ≥ 2*K*d := Nat.le_mul_of_pos_left _ hw
  grind

private theorem moveHi (k Q d w b a x y : Nat) (hw : 1 ≤ w)
    (mid : 2 * (Q * a) ≤ (2*d + w) * b)
    (h : Q*y + (d+w)*b ≤ (d+w)*x + Q*a) (hx : 4*x ≤ (k+1)*b)
    (big : 2*(k+1)*Q ≤ x) :
    (k+1)*Q*y + 2*((k+1)*Q) ≤ ((k+1)*d + k*w)*x := by
  have g : 2 * (Q*y) + w*b ≤ 2 * ((d+w)*x) := by grind
  have g1 := Nat.mul_le_mul_left (k+1) g
  have g2 := Nat.mul_le_mul_left w hx
  have g3 := Nat.mul_le_mul_left w big
  have g4 : w * (2*(k+1)*Q) ≥ 2*(k+1)*Q := Nat.le_mul_of_pos_left _ hw
  grind

theorem contract {j Q d w N : Nat} (h : Band j Q d w N) (hw : 1 ≤ w) :
    ∃ d' N', Band j ((c+1)*Q) d' (c*w) N' := by
  let B := 2*(c+1)*d + 2*(c+1)*Q + 2
  let m := N + 42*B
  have hp : Band j Q d w (m+40) := later h _ (by unfold m; omega)
  have all := later hp (m+40+16) (by omega)
  have pp : ∀ i, i < 94 → i ≠ 3 → path 24 16 i = true := by
    intro i hi h3
    have a := List.all_eq_true.mp to_pivot i (List.mem_range.mpr hi)
    simpa [h3] using a
  have large : ∀ i, i < 94 → i ≠ 3 →
      2*(c+1)*d + 2 ≤ stot (m+40+16) i ∧ 2*(c+1)*Q ≤ stot (m+40+16) i := by
    intro i hi h3
    have a : B ≤ stot (m+40+16) i := enough N B i hi h3
    unfold B at a
    omega
  rcases Nat.le_total ((2*d+w)*stot (m+40) 24) (2*(Q*scnt j (m+40) 24)) with hl | hu
  · refine ⟨(c+1)*d+w, m+40+16, ?_⟩
    intro i hi h3
    have pathbounds := along hp 16 i hi h3 (pp i hi h3)
    refine ⟨moveLo (c+1) Q d w _ _ _ _ hw hl pathbounds.1 (pivot_size hi m) (large i hi h3).1, ?_⟩
    have up := Nat.mul_le_mul_left (c+1) (all i hi h3).2
    grind
  · refine ⟨(c+1)*d, m+40+16, ?_⟩
    intro i hi h3
    have pathbounds := along hp 16 i hi h3 (pp i hi h3)
    refine ⟨?_, moveHi c Q d w _ _ _ _ hw hu pathbounds.2 (pivot_size hi m) (large i hi h3).2⟩
    have low := Nat.mul_le_mul_left (c+1) (all i hi h3).1
    grind

theorem repeat_contract (j s : Nat) :
    ∃ d N, Band j ((c+1)^s) d (c^s*3) N := by
  induction s with
  | zero =>
    refine ⟨0, 0, ?_⟩
    intro i hi h3
    rw [stot_zero, scnt_zero]
    split <;> decide
  | succ s ih =>
    obtain ⟨d,N,h⟩ := ih
    have pos : 1 ≤ c^s*3 := Nat.mul_pos (Nat.pow_pos c_pos) (by decide)
    obtain ⟨d',N',b⟩ := contract h pos
    refine ⟨d',N',?_⟩
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm ((c+1)^s), Nat.mul_comm (c^s), Nat.mul_assoc c]
    exact b

private theorem small (k : Nat) : k * (c^(3*k*c)*3) ≤ (c+1)^(3*k*c) := by
  have h := bernoulli c (3*k*c)
  have e : c^(3*k*c) * (c+3*k*c) = c^(3*k*c)*(1+3*k)*c := by grind
  rw [e] at h
  have aux := Nat.le_of_mul_le_mul_right h c_pos
  have le : k * (c^(3*k*c)*3) ≤ c^(3*k*c)*(1+3*k) := by grind
  exact Nat.le_trans le aux

/-- For each common species and every positive k, a single rational interval of
width 1/k works on every sufficiently late day, uniformly in the starting word.
For k = 0 the upper inequality is vacuous, as in growth_limit. -/
theorem share_limit (j : Nat) (hj : j < 92) (k : Nat) :
    ∃ N Q P : Nat, 0 < Q ∧
    ∀ u : List Nat, u ≠ [] → u ≠ [2,2] → ∀ n, N ≤ n →
    ∃ es, Cut (day n u) es ∧
      P * es.length ≤ Q * occ (species j) es ∧
      k * (Q * occ (species j) es) ≤ (k * P + Q) * es.length := by
  let s := 3*k*c
  let Q := (c+1)^s
  let w := c^s*3
  obtain ⟨d,N,h⟩ := repeat_contract j s
  refine ⟨N+24,Q,d,Nat.pow_pos (by omega),?_⟩
  intro u hu h22 n hn
  obtain ⟨es,hc,cond⟩ := shares_of_inv N u hu h22 n hn
  have bd := cond j d (d+w) Q (2*Q) _ hj (Hcount j Q) (by split <;> omega) h
  refine ⟨es,hc,bd.1,?_⟩
  have hw : k*w ≤ Q := small k
  have a := Nat.mul_le_mul_left k bd.2
  have b := Nat.mul_le_mul_right es.length hw
  grind

end ShareLimit

#print axioms ShareLimit.share_limit
