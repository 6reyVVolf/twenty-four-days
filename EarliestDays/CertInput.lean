/-
The exact extra constraint needed here is on successive even positions
of day one. They are symbols from different consecutive runs of the seed.
Only after forming runs of day one can outside symbols be represented by 4.
-/
import CertDefs
open LookAndSay
namespace SharpDays

abbrev Runs := List (Nat × Nat)
def rep (x : Nat) := cond (small x) x 4

theorem rep_small {x : Nat} (h : small x = true) : rep x = x := by simp [rep,h]
theorem rep_big {x : Nat} (h : small x = false) : rep x = 4 := by simp [rep,h]
theorem rep_dif {x y : Nat} (h : x ≠ y) : dif (rep x) (rep y) = true := by
  cases hx : small x with
  | false => rw [rep_big hx]; rfl
  | true =>
    rw [rep_small hx]
    cases hy : small y with
    | false => rw [rep_big hy]; exact dif_ne (small_4 hx)
    | true => rw [rep_small hy]; exact dif_ne h

-- The grammar without the two exceptions.
def Legal (g : G) : Runs → Prop
  | [] => g.1 = 1
  | (c,d) :: rs => can g c (rep d) = true ∧ Legal (stepG g c (rep d)) rs

def Accept (g : G) : Runs → Prop
  | [] => endG g = true
  | (c,d) :: rs => can g c (rep d) = true ∧ Accept (stepG g c (rep d)) rs

theorem rl_legal (ps : Runs) : ∀ c d p dp last m, alt d ps →
    (c=1 ∧ p=0) ∨ (c=2 ∧ p=1) →
    dif (rep d) dp = true → dif (rep d) last = true →
    Legal (p,dp,last,m) (rl c d (flat ps)) := by
  induction ps with
  | nil =>
    intro c d p dp last m _ hc hd he
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [rl,Legal,can,stepG,touch,nxt,okc,hd,he]
  | cons r ps ih =>
    obtain ⟨a,b⟩ := r
    intro c d p dp last m ha hc hd he
    obtain ⟨hb,ha⟩ := ha
    rw [flat_cons]
    by_cases had : a = d
    · subst a
      rw [rl_cons_same,rl_cons_diff _ _ hb,Legal]
      rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨by simp [can,touch,okc,hd,he],
          ih 1 b 0 (rep d) (rep d) _ ha (Or.inl ⟨rfl,rfl⟩) (rep_dif hb) (rep_dif hb)⟩
      · exact ⟨by simp [can,touch,okc,hd,he],
          ih 1 b 0 (rep d) (rep d) _ ha (Or.inl ⟨rfl,rfl⟩) (rep_dif hb) (rep_dif hb)⟩
    · rw [rl_cons_diff _ _ had,Legal]
      have A : can (p,dp,last,m) c (rep d) = true ∧ nxt p c = 1 ∧ touch p c = true := by
        rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [can,touch,okc,nxt,hd,he]
      refine ⟨A.1, ?_⟩
      simp only [stepG,A.2.1,A.2.2,Bool.cond_true]
      by_cases hba : b = a
      · subst b
        rw [rl_cons_same]
        exact ih 2 a 1 (rep d) (rep d) _ ha (Or.inr ⟨rfl,rfl⟩) (rep_dif had) (rep_dif had)
      · rw [rl_cons_diff _ _ hba, Legal]
        exact ⟨by simp [can,okc,touch,rep_dif had],
          ih 1 b 0 (rep a) (rep d) _ ha (Or.inl ⟨rfl,rfl⟩) (rep_dif hba) (rep_dif hb)⟩

theorem day2_legal (u : List Nat) : Legal initG (runs (look u)) := by
  rw [look_flat]
  cases u with
  | nil => rfl
  | cons x u =>
    obtain ⟨c,ps,e,a⟩ := rl_alt u 1 x
    show Legal initG (runs (flat (rl 1 x u)))
    rw [e,flat_cons]
    show Legal initG (rl 1 c (x :: flat ps))
    by_cases hx : x = c
    · subst c
      rw [rl_cons_same]
      exact rl_legal ps 2 x 1 0 0 0 a (Or.inr ⟨rfl,rfl⟩) (dif_0 _) (dif_0 _)
    · rw [rl_cons_diff _ _ hx,Legal]
      exact ⟨by simp [initG,can,touch,okc,dif_0],
        rl_legal ps 1 x 0 (rep c) 0 _ a (Or.inl ⟨rfl,rfl⟩) (rep_dif hx) (dif_0 _)⟩

theorem finish2 (rs : Runs) : ∀ g : G, g.2.2.2 = 2 → Legal g rs → Accept g rs := by
  induction rs with
  | nil =>
    intro g hm he
    change g.1 = 1 at he
    simp [Accept,endG,hm,he]
  | cons r rs ih =>
    obtain ⟨c,d⟩ := r
    intro g hm h
    rw [Legal] at h
    rw [Accept]
    exact ⟨h.1, ih _ (by simp [stepG,hm]) h.2⟩

theorem day2_accept (u : List Nat) (hu : u ≠ []) (h22 : u ≠ [2,2]) :
    Accept initG (runs (look u)) := by
  have A := day2_legal u
  have e : day 2 u = flat (runs (look u)) := look_flat (look u)
  generalize runs (look u) = rs at e A ⊢
  cases rs with
  | nil => exact False.elim (hu (day_eq_nil 2 e))
  | cons r rs =>
    obtain ⟨c,d⟩ := r
    rw [Accept]
    rw [Legal] at A
    refine ⟨A.1,?_⟩
    cases rs with
    | nil =>
      apply finish2 _ _ _ A.2
      have h : ¬ (c = 2 ∧ rep d = 2) := by
        rintro ⟨rfl,hd⟩
        cases sd : small d with
        | false => rw [rep_big sd] at hd; contradiction
        | true =>
          rw [rep_small sd] at hd
          subst d
          exact h22 (day_eq_22 2 e)
      simp [stepG,initG,h]
    | cons r rs =>
      obtain ⟨c',d'⟩ := r
      rw [Accept]
      obtain ⟨_,ha⟩ := A
      rw [Legal] at ha
      refine ⟨ha.1,finish2 _ _ ?_ ha.2⟩
      have nz : (stepG initG c (rep d)).2.2.2 ≠ 0 := by
        simp only [stepG]
        cases (initG.2.2.2.beq 0 && c.beq 2 && (rep d).beq 2) <;> decide
      change (cond ((stepG initG c (rep d)).2.2.2.beq 0 && c'.beq 2 && (rep d').beq 2) 1 2) = 2
      simp [nz]

end SharpDays
