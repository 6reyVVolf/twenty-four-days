import LookAndSay.Constant
import LookAndSay.Limit
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conway's constant and the growth of look-and-say strings

This file extends the Lean sources from 6reyVVolf/twenty-four-days at
359721b2cc415f4508012173633b9d43d456b7f9. It uses mathlib v4.37.0.

The main result is `LookAndSay.ConwayProof.conway_growth`.
The stronger uniform limit is `growth_uniform`. The exact minimal polynomial
is `conway_minpoly`. All names below are in `LookAndSay.ConwayProof`.

The proof uses the original gain recurrence and the original integer bounds.
All finite certificates are checked by kernel reduction.
-/

set_option autoImplicit false

/-!
## From the original coefficient list to a polynomial

All rings use the very same integer list in LookAndSay.Polynomial.
The first entry is the constant coefficient.
-/

open Polynomial
namespace LookAndSay.ConwayProof

/-- Horner evaluation in any commutative ring, lowest coefficient first. -/
def value {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a :: t => (a : R) + x * value x t

/-- Conway's polynomial, obtained directly from the checked list. -/
noncomputable def poly (R : Type*) [CommRing R] : R[X] := value X conway

theorem value_hom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (t : List ℤ) : f (value x t) = value (f x) t := by
  induction t with
  | nil => simp [value]
  | cons a t ih => simp only [value, map_add, map_mul, map_intCast, ih]

theorem map_poly {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (poly R).map f = poly S := by
  change (mapRingHom f) (value X conway) = _
  rw [value_hom]
  simp [poly]

theorem aeval_poly {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (x : S) :
    aeval x (poly R) = value x conway := by
  change (aeval x : R[X] →ₐ[R] S).toRingHom (value X conway) = _
  rw [value_hom]
  simp

theorem eval_poly {R : Type*} [CommRing R] (x : R) :
    (poly R).eval x = value x conway := by
  change (evalRingHom x) (value X conway) = _
  rw [value_hom]
  simp

theorem value_append {R : Type*} [CommRing R] (x : R) (s t : List ℤ) :
    value x (s ++ t) = value x s + x ^ s.length * value x t := by
  induction s with
  | nil => simp [value]
  | cons a s ih => rw [List.cons_append, value, value, ih, List.length_cons, pow_succ]; ring

private theorem shape_snoc (R : Type*) [CommRing R] [Nontrivial R] (s : List ℤ) :
    (value (X : R[X]) (s ++ [1])).Monic ∧
    (value (X : R[X]) (s ++ [1])).natDegree = s.length := by
  induction s with
  | nil => simp [value]
  | cons a s ih =>
    rw [List.cons_append, value, ← C_eq_intCast, List.length_cons]
    have hd : (X * value (X : R[X]) (s ++ [1])).natDegree = s.length + 1 := by
      rw [natDegree_X_mul ih.1.ne_zero, ih.2]
    refine ⟨(monic_X.mul ih.1).add_of_right (lt_of_le_of_lt degree_C_le ?_), ?_⟩
    · exact natDegree_pos_iff_degree_pos.mp (by rw [hd]; exact Nat.succ_pos _)
    · rw [natDegree_C_add, hd]

theorem poly_shape (R : Type*) [CommRing R] [Nontrivial R] :
    (poly R).Monic ∧ (poly R).natDegree = 71 := by
  have h := shape_snoc R conway.dropLast
  have hlast : conway.dropLast ++ [1] = conway := by decide +kernel
  rw [hlast, List.length_dropLast, conway_shape.1] at h
  exact h

end LookAndSay.ConwayProof

/-!
## Convergence of the length ratios and the polynomial equation
-/

open Filter Topology Polynomial
namespace LookAndSay.ConwayProof
noncomputable section

/-- Day n is the denominator day. -/
def ratio (u : List ℕ) (n : ℕ) : ℝ := (len (n+1) u : ℝ) / len n u

/-- The cutoff is independent of the initial word. -/
def UniformLimit (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ u : List ℕ, u ≠ [] → u ≠ [2,2] →
    ∀ n : ℕ, N ≤ n → dist (ratio u n) L < ε

theorem length_pos (u : List ℕ) (hu : u ≠ []) (n : ℕ) : 0 < (len n u : ℝ) :=
  Nat.cast_pos.mpr (List.length_pos_iff.mpr (day_ne n u hu))

/-- Put the integer bounds of growth_limit into one short closed real interval. -/
private theorem short_interval (ε : ℝ) (he : 0 < ε) :
    ∃ (N : ℕ) (a b : ℝ), b - a < ε ∧
      ∀ u : List ℕ, u ≠ [] → u ≠ [2,2] → ∀ n ≥ N, a ≤ ratio u n ∧ ratio u n ≤ b := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  obtain ⟨N,Q,P,hQ,H⟩ := growth_limit (k+1)
  have hp : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have ht : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨N, P / (Q : ℝ), (((k : ℝ) + 1) * P + Q) / (((k : ℝ) + 1) * Q), ?_, ?_⟩
  · convert hk using 1
    field_simp
    ring
  intro u hu h22 n hn
  obtain ⟨A,B⟩ := H u hu h22 n hn
  have h := length_pos u hu n
  unfold ratio
  constructor
  · rw [div_le_div_iff₀ hp h, mul_comm _ (Q : ℝ)]
    exact_mod_cast A
  · rw [div_le_div_iff₀ h (mul_pos ht hp), mul_comm, mul_assoc]
    exact_mod_cast B

private theorem close_in_interval {a b x y ε : ℝ} (h : b - a < ε)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) : dist x y < ε := by
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem uniform_exists : ∃ L : ℝ, UniformLimit L := by
  have hc : CauchySeq (ratio [1]) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,a,b,h,H⟩ := short_interval ε he
    have B := H [1] (by decide) (by decide)
    exact ⟨N, fun m hm n hn => close_in_interval h (B m hm) (B n hn)⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, ?_⟩
  intro ε he
  obtain ⟨N,a,b,h,H⟩ := short_interval ε he
  have B := H [1] (by decide) (by decide)
  have ha : a ≤ L := ge_of_tendsto hL ((eventually_ge_atTop N).mono fun n hn => (B n hn).1)
  have hb : L ≤ b := le_of_tendsto hL ((eventually_ge_atTop N).mono fun n hn => (B n hn).2)
  exact ⟨N, fun u hu ht n hn => close_in_interval h (H u hu ht n hn) ⟨ha,hb⟩⟩

theorem UniformLimit.tendsto {L : ℝ} (h : UniformLimit L) (u : List ℕ)
    (hu : u ≠ []) (ht : u ≠ [2,2]) : Tendsto (ratio u) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨N,H⟩ := h ε he
  exact ⟨N, H u hu ht⟩

theorem UniformLimit.one_lt {L : ℝ} (h : UniformLimit L) : 1 < L := by
  have H := h.tendsto [1] (by decide) (by decide)
  have lower : (1303 : ℝ) / 1000 ≤ L := by
    apply ge_of_tendsto H
    filter_upwards [eventually_ge_atTop 79] with n hn
    rw [ratio, div_le_div_iff₀ (by norm_num) (length_pos _ (by decide) _), mul_comm _ (1000 : ℝ)]
    exact_mod_cast (growth_3 [1] (by decide) (by decide) n hn).1
  exact lt_of_lt_of_le (by norm_num) lower

/-- A finite linear combination of gains divided by the current length. -/
private def normalized (u : List ℕ) (c : List ℤ) (n : ℕ) : ℝ :=
  (comb c (fun m => gain m u) n : ℝ) / len n u

private theorem normalized_cons (u : List ℕ) (hu : u ≠ []) (a : ℤ) (c : List ℤ) (n : ℕ) :
    normalized u (a::c) n = (a : ℝ) * (ratio u n - 1) +
      ratio u n * normalized u c (n+1) := by
  have h0 := (length_pos u hu n).ne'
  have h1 := (length_pos u hu (n+1)).ne'
  simp only [normalized, ratio, comb, gain, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_natCast]
  field_simp

/-- Taking the limit term by term yields the extra factor L - 1 from the gains. -/
private theorem normalized_limit (u : List ℕ) (hu : u ≠ []) {L : ℝ}
    (hL : Tendsto (ratio u) atTop (𝓝 L)) (c : List ℤ) :
    Tendsto (normalized u c) atTop (𝓝 ((L-1) * value L c)) := by
  induction c with
  | nil =>
    have hzero : normalized u [] = fun _ => 0 := by funext n; simp [normalized, comb]
    rw [hzero, value, mul_zero]
    exact tendsto_const_nhds
  | cons a c ih =>
    have h := (tendsto_const_nhds.mul (hL.sub_const 1) :
      Tendsto (fun n => (a : ℝ) * (ratio u n - 1)) atTop (𝓝 (a * (L-1))))
    have ht := hL.mul (ih.comp (tendsto_add_atTop_nat 1))
    rw [value, show (L - 1) * ((a : ℝ) + L * value L c) =
      (a : ℝ) * (L - 1) + L * ((L - 1) * value L c) by ring]
    apply (h.add ht).congr'
    exact Eventually.of_forall fun n => (normalized_cons u hu a c n).symm

/-- The recurrence forces any limiting ratio other than 1 to be a root. -/
theorem root_of_tendsto (u : List ℕ) (hu : u ≠ []) {L : ℝ} (h1 : L ≠ 1)
    (hL : Tendsto (ratio u) atTop (𝓝 L)) : aeval L (poly ℚ) = 0 := by
  have hz : Tendsto (normalized u conway) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 24] with n hn
    simp [normalized, length_recurrence u n hn]
  have h := tendsto_nhds_unique (normalized_limit u hu hL conway) hz
  rw [aeval_poly]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h1)

end
end LookAndSay.ConwayProof

/-!
## The unique positive root

Translate the polynomial and its reciprocal by 1. The reciprocal has strictly
negative translated coefficients. The original has a single sign change.
-/

open Polynomial
namespace LookAndSay.ConwayProof

/-- Coefficients of a + (1 + X) p, where s gives the coefficients of p. -/
private def bump : ℤ → List ℤ → List ℤ
  | a, [] => [a]
  | a, b :: s => (a + b) :: bump b s

private def shift : List ℤ → List ℤ
  | [] => []
  | a :: s => bump a (shift s)

private theorem value_bump (x : ℝ) (a : ℤ) (s : List ℤ) :
    value x (bump a s) = a + (1 + x) * value x s := by
  induction s generalizing a with
  | nil => simp [value,bump]
  | cons b s ih => rw [bump, value, ih, value, Int.cast_add]; ring

private theorem value_shift (x : ℝ) (s : List ℤ) :
    value x (shift s) = value (1 + x) s := by
  induction s with
  | nil => rfl
  | cons a s ih => rw [shift, value_bump, ih, value]

/-- Use one more power than the degree so this also holds for an empty list. -/
private theorem reciprocal (x : ℝ) (hx : x ≠ 0) (s : List ℤ) :
    value x⁻¹ s.reverse * x ^ s.length = x * value x s := by
  induction s with
  | nil => simp [value]
  | cons a s ih =>
    rw [List.reverse_cons, value_append, List.length_reverse, List.length_cons,
      pow_succ, ← mul_assoc, add_mul, ih, mul_right_comm (_ ^ _) _ (x ^ _),
      inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hx)]
    simp only [value, mul_zero, add_zero, one_mul]
    ring

private theorem negative_value (x : ℝ) (hx : 0 ≤ x) (s : List ℤ)
    (h : ∀ a ∈ s, a < 0) (hs : s ≠ []) : value x s < 0 := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [List.forall_mem_cons] at h
    have ha : (a : ℝ) < 0 := by exact_mod_cast h.1
    have ht : value x s ≤ 0 := by
      by_cases e : s = []
      · simp [e, value]
      · exact (ih h.2 e).le
    rw [value]
    exact add_neg_of_neg_of_nonpos ha (mul_nonpos_of_nonneg_of_nonpos hx ht)

/-- A nonzero block of positive coefficients has a positive, nondecreasing value. -/
private theorem positive_block {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (s : List ℤ) (h : ∀ a ∈ s, 0 < a) (hs : s ≠ []) :
    0 < value x s ∧ value x s ≤ value y s := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    rw [List.forall_mem_cons] at h
    have ha : (0 : ℝ) < a := by exact_mod_cast h.1
    have ht : 0 ≤ value x s ∧ value x s ≤ value y s := by
      by_cases e : s = []
      · simp [e, value]
      · exact ⟨(ih h.2 e).1.le, (ih h.2 e).2⟩
    rw [value, value]
    exact ⟨add_pos_of_pos_of_nonneg ha (mul_nonneg hx ht.1),
      add_le_add_right (mul_le_mul hxy.le ht.2 ht.1 (hx.trans hxy.le)) _⟩

/-- Once the value is nonnegative, it is strictly positive at every larger argument.
Peeling off a negative constant term leaves a tail with strictly positive value. -/
private theorem one_change {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (lo hi : List ℤ) (hl : ∀ a ∈ lo, a < 0) (hh : ∀ a ∈ hi, 0 < a) (hne : hi ≠ [])
    (h : 0 ≤ value x (lo ++ hi)) :
    0 < value y (lo ++ hi) ∧ value x (lo ++ hi) ≤ value y (lo ++ hi) := by
  induction lo with
  | nil =>
    obtain ⟨hp,hm⟩ := positive_block hx hxy hi hh hne
    exact ⟨hp.trans_le hm,hm⟩
  | cons a lo ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.cons_append,value] at h
    have ha : (a : ℝ) < 0 := by exact_mod_cast hl.1
    have ht : 0 < value x (lo ++ hi) := by
      by_contra! e
      exact h.not_gt (add_neg_of_neg_of_nonpos ha (mul_nonpos_of_nonneg_of_nonpos hx e))
    have hm := (mul_lt_mul_of_pos_right hxy ht).trans_le
      (mul_le_mul_of_nonneg_left (ih hl.2 ht.le).2 (hx.trans hxy.le))
    rw [List.cons_append, value, value]
    have hlt := add_lt_add_right hm (a : ℝ)
    exact ⟨h.trans_lt hlt, hlt.le⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem one_lt_of_positive_root {x : ℝ} (hx : 0 < x) (h : aeval x (poly ℚ) = 0) :
    1 < x := by
  by_contra! hle
  have hi : 1 ≤ x⁻¹ := (one_le_inv₀ hx).mpr hle
  have hn : ∀ a ∈ shift conway.reverse, a < 0 := by decide +kernel
  have he : shift conway.reverse ≠ [] := by decide +kernel
  have hv := negative_value _ (sub_nonneg.mpr hi) _ hn he
  rw [value_shift, show 1 + (x⁻¹ - 1) = x⁻¹ by ring] at hv
  have hs := mul_neg_of_neg_of_pos hv (pow_pos hx conway.length)
  rw [aeval_poly] at h
  rw [reciprocal x hx.ne', h, mul_zero] at hs
  exact lt_irrefl _ hs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem larger_positive {x y : ℝ} (hx : 1 < x) (hxy : x < y)
    (h : aeval x (poly ℚ) = 0) : 0 < aeval y (poly ℚ) := by
  have hl : ∀ a ∈ (shift conway).take 17, a < 0 := by decide +kernel
  have hh : ∀ a ∈ (shift conway).drop 17, 0 < a := by decide +kernel
  have he : (shift conway).drop 17 ≠ [] := by decide +kernel
  have hm := one_change (sub_nonneg.mpr hx.le) (show x - 1 < y - 1 by linarith) _ _ hl hh he
  rw [List.take_append_drop, value_shift, value_shift, show 1 + (x - 1) = x by ring,
    show 1 + (y - 1) = y by ring] at hm
  rw [aeval_poly] at h ⊢
  exact (hm h.ge).1

theorem positive_root_unique {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : aeval x (poly ℚ) = 0) (k : aeval y (poly ℚ) = 0) : x = y := by
  rcases lt_trichotomy x y with e | e | e
  · exact False.elim ((larger_positive (one_lt_of_positive_root hx h) e h).ne' k)
  · exact e
  · exact False.elim ((larger_positive (one_lt_of_positive_root hy k) e k).ne' h)

end LookAndSay.ConwayProof

/-!
## Conway's constant and the common ratio limit

The definition uses only the polynomial. We identify the set of its positive
real roots as a singleton and obtain the ratio limit for all eligible seeds.
-/

open Polynomial Filter Topology
namespace LookAndSay.ConwayProof

/-- Conway's constant, specified independently of the look-and-say dynamics.
The positive root set is a singleton by `positive_root_iff`. -/
noncomputable def conwayConstant : ℝ :=
  sInf {x : ℝ | 0 < x ∧ aeval x (poly ℚ) = 0}

theorem eq_conwayConstant {x : ℝ} (hx : 0 < x) (h : aeval x (poly ℚ) = 0) :
    x = conwayConstant := by
  have hs : {y : ℝ | 0 < y ∧ aeval y (poly ℚ) = 0} = {x} := by
    ext y
    change (0 < y ∧ aeval y (poly ℚ) = 0) ↔ y = x
    exact ⟨fun ⟨hy,k⟩ => positive_root_unique hy hx k h, fun e => e.symm ▸ ⟨hx,h⟩⟩
  rw [conwayConstant, hs, csInf_singleton]

/-- The common ratio limit is the unique positive root of Conway's polynomial. -/
theorem conway_spec :
    (1 < conwayConstant ∧ aeval conwayConstant (poly ℚ) = 0) ∧ UniformLimit conwayConstant := by
  obtain ⟨L,hL⟩ := uniform_exists
  have hroot := root_of_tendsto [1] (by decide) hL.one_lt.ne'
    (hL.tendsto [1] (by decide) (by decide))
  rw [← eq_conwayConstant (zero_lt_one.trans hL.one_lt) hroot]
  exact ⟨⟨hL.one_lt,hroot⟩, hL⟩

theorem positive_root_iff (x : ℝ) :
    (0 < x ∧ aeval x (poly ℚ) = 0) ↔ x = conwayConstant := by
  refine ⟨fun ⟨hp,h⟩ => eq_conwayConstant hp h, ?_⟩
  rintro rfl
  exact ⟨zero_lt_one.trans conway_spec.1.1, conway_spec.1.2⟩

theorem growth_uniform : UniformLimit conwayConstant := conway_spec.2

/-- Consecutive length ratios converge to Conway's constant. -/
theorem growth_tendsto_conway (u : List ℕ) (hu : u ≠ []) (h22 : u ≠ [2,2]) :
    Tendsto (fun n : ℕ => (len (n + 1) u : ℝ) / len n u) atTop (𝓝 conwayConstant) :=
  growth_uniform.tendsto u hu h22

theorem conway_algebraic : IsAlgebraic ℚ conwayConstant :=
  ⟨poly ℚ, (poly_shape ℚ).1.ne_zero, conway_spec.1.2⟩

end LookAndSay.ConwayProof

/-!
## A modular computation with a proof of its meaning

The coefficient vectors are in increasing degree. Multiplication by the
indeterminate can create only one new leading term, which a single subtraction
of a multiple of the monic polynomial cancels. All computation is in the kernel.
-/

namespace LookAndSay.ConwayProof.ModFive
open Polynomial

/-- Subtract a multiple of a vector of the same length, reducing each output. -/
def subMul (a : ℤ) : List ℤ → List ℤ → List ℤ
  | c :: s, d :: t => ((c - a * d) % 5) :: subMul a s t
  | _, _ => []

/-- Cancel a term in degree 71 whenever the current vector has length 72. -/
def cancel (s : List ℤ) : List ℤ :=
  match s.drop 71 with
  | [a] => subMul a (s.take 71) (conway.take 71)
  | _ => s

/-- Replace X by X^5. -/
def spread : List ℤ → List ℤ
  | [] => []
  | a :: s => a :: 0 :: 0 :: 0 :: 0 :: spread s

noncomputable def reduce (s : List ℤ) : List ℤ :=
  List.rec [] (fun a _ r => cancel (a :: r)) s

noncomputable def orbit (s : List ℤ) (n : ℕ) : List ℤ :=
  Nat.rec s (fun _ r => reduce (spread r)) n

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

section Soundness
variable {R : Type*} [CommRing R] [CharP R 5] (x : R)

private theorem cast_mod (a : ℤ) : ((a % 5 : ℤ) : R) = (a : R) :=
  (CharP.intCast_eq_intCast_mod R 5 (a := a)).symm

theorem value_subMul (a : ℤ) (s t : List ℤ) (h : s.length = t.length) :
    value x (subMul a s t) = value x s - a * value x t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [value, subMul]
  | cons c s ih =>
    cases t with
    | nil => simp at h
    | cons d t =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      rw [subMul, value, cast_mod, ih _ h, value, value, Int.cast_sub, Int.cast_mul]
      ring

theorem value_cancel (hx : value x conway = 0) (s : List ℤ) :
    value x (cancel s) = value x s := by
  unfold cancel
  split
  · rename_i a ha
    have hs : s.take 71 ++ [a] = s := by rw [← ha, List.take_append_drop]
    have len : (s.take 71).length = 71 := by
      have := congrArg List.length ha
      rw [List.length_take, List.length_drop] at *
      simp only [List.length_cons, List.length_nil] at this
      omega
    have lenc : (conway.take 71).length = 71 := by decide +kernel
    have hc : conway.take 71 ++ [1] = conway := by decide +kernel
    have e := value_append x (s.take 71) [a]
    rw [hs, len] at e
    have e' := value_append x (conway.take 71) [1]
    rw [hc, hx, lenc] at e'
    simp only [value, Int.cast_one, mul_zero, add_zero, mul_one] at e e'
    rw [value_subMul x _ _ _ (len.trans lenc.symm), e, eq_neg_of_add_eq_zero_left e'.symm]
    ring
  · rfl

theorem value_reduce (hx : value x conway = 0) (s : List ℤ) :
    value x (reduce s) = value x s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change value x (cancel (a :: reduce s)) = _
    rw [value_cancel x hx, value, ih, value]

theorem value_spread (s : List ℤ) :
    value x (spread s) = value x s ^ 5 := by
  induction s with
  | nil => simp [value, spread]
  | cons a s ih =>
    have hcast : (a : R) ^ 5 = a := map_intCast (frobenius R 5) a
    rw [spread, value, value, value, value, value, ih, value,
      add_pow_char _ _ 5, hcast, mul_pow]
    simp only [Int.cast_zero]
    ring

theorem value_orbit (hx : value x conway = 0) (s : List ℤ) (n : ℕ) :
    value x (orbit s n) = value x s ^ 5 ^ n := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    change value x (reduce (spread (orbit s n))) = _
    rw [value_reduce x hx, value_spread, ih, pow_succ 5, pow_mul]

end Soundness

end LookAndSay.ConwayProof.ModFive

/-!
## Checkpoints for the Frobenius iteration

The vectors split a single long reduction into small kernel computations.
The validity of each transition is proved separately. No external computation
is assumed by the final theorem.
-/

namespace LookAndSay.ConwayProof.ModFive

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option Elab.async false

private def v0 : List ℤ :=
  [0,1]

private def v1 : List ℤ :=
  [0,0,0,0,0,1,0,0,0,0]

private def v2 : List ℤ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def v3 : List ℤ :=
  [1,4,4,3,0,0,4,2,1,3,0,3,4,1,3,3,3,3,4,2,1,0,0,0,2,1,2,1,2,3,0,0,1,3,0,1,4,4,4,0,3,0,1,0,3,2,1,4,2,2,2,3,0,2,4,1,4,1,4,0,4,4,3,4,0,2,4,1,3,4,3]

private def v4 : List ℤ :=
  [3,4,2,4,0,0,3,3,0,3,0,2,3,0,4,3,2,2,0,1,4,0,1,0,1,0,0,3,0,2,3,1,1,2,1,3,1,1,0,4,2,3,3,1,3,2,0,3,4,1,3,1,1,4,0,4,4,1,2,4,1,1,0,0,1,3,4,4,3,0,4]

private def v5 : List ℤ :=
  [1,0,1,1,3,1,2,2,1,1,3,3,0,0,4,3,3,0,3,2,2,3,3,2,2,0,1,0,3,4,0,4,1,0,1,4,2,2,2,0,2,1,3,4,0,1,2,3,4,1,0,0,3,4,1,4,0,1,2,1,3,0,0,2,4,2,1,4,3,0,1]

private def v6 : List ℤ :=
  [1,3,4,1,2,3,2,2,0,2,2,3,1,3,2,2,2,3,1,4,4,1,1,2,4,3,3,2,1,4,1,0,3,4,0,3,4,0,3,0,1,4,1,0,0,0,4,3,4,2,2,3,0,0,4,3,3,4,2,4,0,4,3,2,3,1,1,0,2,2,3]

private def v7 : List ℤ :=
  [1,4,2,1,0,0,0,1,4,2,4,1,0,3,2,0,1,4,0,2,0,3,1,3,1,1,4,2,4,2,2,4,4,2,4,3,0,3,4,1,3,1,1,0,4,1,0,1,3,1,0,0,3,1,4,3,4,0,2,2,2,2,2,0,1,3,3,0,3,3,1]

private def v8 : List ℤ :=
  [0,4,0,4,3,3,2,0,1,3,3,3,3,4,3,4,2,2,0,0,0,2,1,1,4,0,0,4,2,3,2,3,2,3,0,4,1,0,0,0,2,4,1,0,1,3,4,0,2,2,1,1,4,4,4,2,3,4,2,4,1,1,3,2,4,4,4,1,4,0,3]

private def v9 : List ℤ :=
  [3,3,3,0,2,3,0,3,0,2,3,2,1,2,4,1,3,3,0,1,4,0,1,1,3,4,2,0,3,0,1,0,0,4,1,0,2,1,3,3,3,4,4,0,2,4,3,3,1,3,3,0,2,3,4,4,2,0,1,1,2,4,4,0,0,0,1,3,2,1,3]

private def v10 : List ℤ :=
  [4,3,0,1,3,2,2,3,4,1,3,3,2,3,2,4,2,3,0,0,1,0,3,2,2,2,1,3,1,0,3,3,4,0,3,4,0,1,2,0,1,4,2,4,3,1,3,4,0,0,2,1,4,2,2,0,3,3,0,3,2,1,2,1,2,1,2,4,1,4,3]

private def v11 : List ℤ :=
  [2,0,2,0,4,2,0,3,3,4,2,3,2,0,0,1,0,4,2,4,4,3,4,2,1,4,4,4,2,1,2,1,2,3,1,4,1,1,0,3,0,1,4,3,4,1,4,1,2,2,3,2,0,3,2,1,1,1,1,1,3,4,2,2,1,2,4,2,1,3,0]

private def v12 : List ℤ :=
  [4,1,3,4,4,4,4,2,2,0,3,4,1,0,1,1,0,2,3,2,1,4,0,1,2,0,1,2,0,2,0,4,3,2,1,4,0,2,1,1,4,0,4,4,1,3,3,1,3,2,2,1,1,4,1,3,3,3,2,3,2,0,1,1,1,1,3,1,4,0,0]

private def v13 : List ℤ :=
  [4,1,4,2,3,2,3,3,2,2,2,3,0,0,0,4,1,2,0,1,0,2,4,3,0,4,2,4,0,1,1,2,3,1,2,1,0,4,1,0,0,0,3,0,2,1,3,2,2,2,3,2,2,1,1,0,0,4,4,2,4,2,3,2,4,2,2,4,0,2,0]

private def v14 : List ℤ :=
  [2,3,2,4,4,1,4,0,1,1,2,1,3,2,0,0,2,4,1,4,1,4,1,4,0,4,2,0,3,3,1,4,2,4,4,2,3,1,1,4,4,2,3,1,1,0,1,2,3,3,3,3,2,4,2,0,1,1,3,2,3,2,4,1,3,2,1,3,1,3,4]

private def v15 : List ℤ :=
  [2,2,2,2,1,2,1,4,0,2,0,4,0,2,3,3,0,0,3,4,0,2,2,0,3,1,4,1,2,3,0,4,3,0,4,0,4,4,0,4,1,2,2,2,3,0,1,0,1,1,1,2,3,2,4,2,2,3,1,2,0,2,1,1,4,3,0,4,1,4,1]

private def v16 : List ℤ :=
  [2,0,2,1,4,3,4,3,2,1,3,0,0,4,3,3,4,0,2,0,4,1,0,0,2,1,0,0,4,0,2,4,4,4,3,3,4,4,1,3,1,3,4,2,1,3,2,1,0,2,2,0,3,0,3,1,3,3,4,4,0,4,0,2,1,0,2,3,1,3,3]

private def v17 : List ℤ :=
  [3,3,3,4,2,2,3,4,2,0,4,3,3,2,2,1,2,2,3,0,0,2,2,1,2,1,1,0,3,4,0,1,2,1,0,3,0,0,2,3,3,2,1,0,1,2,4,4,2,2,2,4,4,2,0,1,0,2,0,3,4,2,1,0,2,0,0,4,1,0,2]

private def v18 : List ℤ :=
  [0,4,4,1,2,1,2,1,0,4,0,2,3,3,3,0,4,3,3,3,3,0,4,2,2,3,4,3,1,3,4,2,3,3,2,4,3,4,3,4,1,4,4,2,3,3,1,2,3,1,1,4,1,3,2,3,3,1,2,3,2,3,2,1,2,2,2,2,1,3,4]

private def v19 : List ℤ :=
  [0,0,0,1,2,4,2,2,0,4,1,2,2,2,3,3,4,0,2,3,4,1,1,4,2,1,3,4,0,4,2,0,0,3,4,2,0,3,0,3,0,2,4,2,4,2,2,1,1,1,2,4,3,0,1,3,3,3,4,1,4,3,0,4,0,2,3,2,2,3,1]

private def v20 : List ℤ :=
  [0,2,2,4,3,2,2,2,4,1,4,4,1,2,2,3,3,1,3,4,1,4,1,3,1,1,0,4,4,1,1,3,2,1,0,4,1,1,4,3,2,2,1,3,1,3,1,0,1,3,2,0,2,1,0,1,3,3,1,3,1,3,0,0,3,4,2,4,0,1,0]

private def v21 : List ℤ :=
  [2,4,1,4,3,3,2,0,1,0,4,4,2,2,2,0,4,3,2,1,0,0,4,3,2,3,1,4,3,2,4,2,0,0,2,1,1,3,0,3,0,1,3,2,4,1,1,3,4,0,1,2,3,4,1,0,4,3,3,1,3,0,4,1,4,1,3,0,4,1,1]

private def v22 : List ℤ :=
  [2,4,0,4,3,3,2,4,3,3,1,2,4,4,0,1,1,4,0,4,3,0,3,2,1,4,3,0,0,3,4,4,4,2,2,3,3,3,3,3,3,0,4,4,0,0,4,0,1,2,4,0,3,0,3,2,0,4,0,4,3,4,2,0,4,1,3,1,3,3,1]

private def v23 : List ℤ :=
  [3,4,3,4,1,1,3,4,1,2,3,0,2,3,2,1,4,2,1,2,3,4,1,2,4,1,0,4,4,2,1,0,1,4,1,2,0,1,3,2,0,3,4,1,4,2,4,0,0,0,1,0,1,3,4,0,4,2,2,0,1,3,1,1,0,4,3,1,3,2,2]

private def v24 : List ℤ :=
  [0,2,4,1,1,0,0,1,0,2,4,1,2,0,3,2,0,2,0,1,0,3,1,2,4,2,0,0,3,0,0,4,3,3,2,1,1,3,1,2,1,2,2,4,2,1,1,4,3,1,4,0,0,3,0,3,0,2,2,1,1,3,3,1,3,0,1,2,1,1,0]

private def v25 : List ℤ :=
  [1,4,3,4,1,1,4,1,0,4,0,3,3,3,2,0,3,1,4,2,3,1,4,3,0,1,4,4,4,4,2,4,4,0,1,1,1,4,1,4,4,3,2,3,2,1,2,1,1,2,4,1,0,2,2,1,3,1,3,1,1,0,0,1,3,3,2,1,3,4,1]

private def v26 : List ℤ :=
  [2,1,1,2,1,4,1,3,2,2,4,1,0,0,3,4,2,3,3,2,4,0,2,3,3,0,0,1,1,1,1,0,3,2,0,1,3,2,2,2,1,0,4,3,0,4,4,0,3,3,4,4,2,2,1,2,3,1,1,1,3,4,0,3,3,2,1,2,2,2,1]

private def v27 : List ℤ :=
  [1,1,0,0,2,3,4,0,2,0,1,4,4,2,2,0,3,1,4,0,1,0,4,1,4,2,2,0,3,3,3,1,3,3,3,4,3,0,3,4,4,0,4,4,2,3,3,4,4,1,0,0,1,2,0,1,0,0,0,4,4,2,1,2,2,3,4,3,1,0,2]

private def v28 : List ℤ :=
  [2,3,0,4,3,3,0,4,3,0,1,0,2,4,3,3,4,3,3,0,2,4,3,0,3,1,3,0,0,3,3,4,4,4,1,0,3,1,1,2,4,1,2,0,0,0,4,2,0,0,2,2,4,0,2,1,4,1,2,2,2,0,0,2,4,2,4,1,4,2,4]

private def v29 : List ℤ :=
  [0,3,4,1,1,2,3,1,1,4,0,4,1,0,1,1,1,2,1,2,3,4,2,4,1,0,2,0,1,4,1,1,4,3,4,4,1,3,0,3,2,0,2,2,4,1,4,0,0,3,4,3,4,3,1,2,0,4,2,2,2,3,0,4,3,2,1,2,1,1,4]

private def v30 : List ℤ :=
  [3,4,0,3,2,4,1,3,4,1,0,0,1,0,1,4,4,0,0,1,0,2,0,3,2,3,0,1,2,0,3,0,1,0,1,0,3,4,4,0,1,2,3,4,3,2,2,4,4,3,2,2,2,1,1,0,3,4,3,0,0,3,3,4,2,3,4,0,3,1,4]

private def v31 : List ℤ :=
  [0,1,3,2,2,0,3,4,4,2,2,2,3,3,1,3,2,4,2,3,0,3,2,1,2,4,2,2,0,2,4,1,3,1,4,2,3,3,2,2,3,1,2,0,0,3,4,1,3,1,3,4,2,4,0,3,3,0,1,1,3,0,3,4,4,1,4,0,2,3,0]

private def v32 : List ℤ :=
  [3,0,1,3,2,1,4,1,3,1,3,0,3,2,0,2,3,0,3,4,0,2,4,0,4,1,3,0,0,0,2,2,4,1,3,1,0,4,0,4,0,0,1,2,2,4,1,1,2,1,0,4,2,2,4,2,0,2,4,4,1,0,0,1,2,0,2,0,1,2,0]

private def v33 : List ℤ :=
  [4,4,2,1,0,1,2,4,2,4,1,3,1,1,4,4,3,1,2,1,2,4,0,3,1,1,3,4,1,4,1,4,0,2,3,0,3,2,1,4,4,3,0,0,2,2,0,0,3,1,2,1,2,3,4,4,4,0,0,4,4,0,4,1,2,0,2,0,0,2,1]

private def v34 : List ℤ :=
  [3,0,2,0,1,0,4,1,0,3,0,2,0,1,2,2,4,2,3,4,0,2,2,3,2,3,2,3,0,1,3,3,2,2,1,1,1,0,1,2,2,3,4,3,4,2,2,3,0,4,0,3,3,1,0,1,4,2,1,2,2,0,0,4,1,3,3,3,3,1,2]

private def v35 : List ℤ :=
  [3,2,1,0,0,1,3,4,4,2,4,3,3,4,4,3,2,0,2,3,0,3,4,2,3,0,2,3,1,2,3,2,1,1,0,2,1,3,1,2,1,3,2,1,2,1,1,2,1,0,1,4,2,3,3,2,4,3,2,1,2,2,2,2,2,3,1,4,3,1,4]

private def v36 : List ℤ :=
  [1,0,1,2,2,0,1,4,0,0,2,0,3,4,3,4,0,1,1,2,4,2,4,2,1,3,3,4,1,4,0,1,3,0,2,3,4,2,1,1,1,4,4,4,2,4,4,1,1,1,0,3,1,2,2,4,0,0,4,3,2,4,1,2,4,4,3,3,0,2,4]

private def v37 : List ℤ :=
  [2,4,3,4,3,3,1,1,4,4,3,1,4,3,2,0,4,4,2,1,3,1,0,2,0,0,0,1,3,2,4,4,1,3,0,3,4,3,2,4,0,3,1,2,2,0,4,1,1,3,1,0,2,0,1,3,2,4,0,0,3,3,1,2,4,3,1,1,0,0,4]

private def v38 : List ℤ :=
  [0,3,4,0,2,0,4,3,2,2,0,4,4,1,4,2,1,3,0,2,1,3,4,3,0,3,2,2,2,2,2,1,1,4,0,4,0,0,0,0,3,0,0,2,4,0,0,1,4,1,3,0,0,0,3,2,3,3,4,4,4,1,4,2,0,1,1,4,1,1,1]

private def v39 : List ℤ :=
  [1,0,2,1,0,4,3,1,0,2,2,2,1,1,4,0,1,0,4,0,0,1,0,3,3,4,4,1,1,2,3,4,4,3,3,0,1,1,0,3,1,4,3,3,3,3,1,0,0,2,4,0,2,4,4,0,3,1,0,2,2,3,0,2,0,2,0,4,4,4,1]

private def v40 : List ℤ :=
  [0,1,0,1,2,2,0,1,4,3,1,4,3,1,3,4,0,1,1,2,2,2,1,3,1,1,0,1,2,0,1,0,3,3,3,3,1,0,0,2,3,1,3,0,0,1,0,3,4,0,3,2,3,0,3,1,1,0,3,3,2,3,4,2,4,4,0,1,1,3,0]

private def v41 : List ℤ :=
  [2,0,3,4,1,2,3,2,2,1,1,2,1,2,0,2,3,3,3,3,0,2,1,3,1,0,4,1,1,0,2,1,0,0,4,3,2,2,0,1,3,2,3,2,4,0,2,1,3,1,1,2,0,0,0,0,1,4,2,0,3,1,1,1,2,0,1,3,3,3,1]

private def v42 : List ℤ :=
  [0,4,4,4,0,4,0,3,2,3,3,2,0,4,3,4,0,4,1,1,3,4,0,3,3,2,2,1,0,2,4,3,1,4,4,3,2,2,0,3,0,4,1,2,1,2,3,1,0,3,4,2,1,4,0,2,4,2,3,0,2,1,3,1,4,0,1,2,1,4,4]

private def v43 : List ℤ :=
  [0,3,2,1,1,4,2,1,4,1,0,4,1,1,3,4,3,1,3,2,1,2,0,3,0,0,4,1,0,0,0,4,4,2,4,0,4,4,1,1,1,0,0,0,0,3,2,4,4,2,0,2,4,0,4,1,2,1,2,0,4,1,3,4,0,3,4,0,2,3,3]

private def v44 : List ℤ :=
  [2,2,4,3,3,2,1,1,0,0,1,0,2,1,3,1,4,3,4,4,3,0,3,0,4,3,3,3,2,1,1,3,4,1,2,4,2,2,3,0,0,1,3,0,3,4,1,3,4,0,0,3,4,1,0,1,3,0,3,0,0,2,4,3,4,1,1,0,1,3,2]

private def v45 : List ℤ :=
  [3,0,3,2,1,1,3,0,2,3,3,0,1,0,3,0,0,2,3,2,2,3,3,2,1,0,4,3,4,2,4,4,1,0,3,1,3,2,0,0,3,0,4,3,3,4,0,2,2,2,0,1,3,4,3,1,3,4,4,3,1,2,0,3,0,1,2,3,0,2,3]

private def v46 : List ℤ :=
  [0,2,1,0,4,0,0,1,4,4,0,4,0,0,4,1,0,3,0,4,2,0,4,3,4,1,1,4,2,3,1,0,1,0,2,3,2,1,3,3,4,0,2,1,1,1,0,4,4,2,1,2,3,2,3,3,4,0,3,4,1,4,3,0,2,2,4,3,3,4,4]

private def v47 : List ℤ :=
  [3,1,2,4,0,2,0,2,1,2,0,4,0,4,0,0,0,4,3,0,0,0,4,2,4,0,1,4,4,3,4,4,2,3,4,0,4,1,1,3,4,3,2,0,3,1,4,3,3,1,0,1,1,3,1,4,2,0,2,2,1,1,3,3,4,4,1,4,2,3,1]

private def v48 : List ℤ :=
  [1,4,1,3,4,0,3,0,1,3,4,1,0,3,4,2,1,2,4,3,1,4,0,4,0,2,0,1,1,4,0,3,1,2,2,2,2,0,3,4,4,0,4,4,1,4,1,3,3,0,4,3,4,2,0,3,0,3,2,2,1,0,1,3,0,4,1,0,0,0,1]

private def v49 : List ℤ :=
  [2,4,1,0,2,2,4,4,4,2,4,4,4,3,3,2,2,4,1,4,0,0,3,4,1,3,1,1,0,1,1,0,3,2,0,2,3,2,2,3,3,0,4,0,3,3,0,3,4,0,4,0,0,3,4,0,4,0,0,3,1,3,0,3,3,3,2,4,3,0,3]

private def v50 : List ℤ :=
  [3,2,3,4,1,0,3,1,4,4,3,2,3,3,2,4,2,3,2,0,3,4,3,0,4,3,4,0,1,0,1,1,2,4,2,0,2,0,4,2,1,1,2,4,3,2,0,2,2,2,4,3,1,1,0,4,2,2,1,4,0,4,1,1,3,2,4,2,3,1,2]

private def v51 : List ℤ :=
  [4,3,3,1,0,4,1,4,2,3,1,0,2,2,1,2,4,0,1,4,1,0,4,3,1,3,4,3,2,1,1,0,3,2,0,2,2,4,0,3,1,4,0,1,3,2,0,1,4,0,4,4,3,2,4,0,3,4,2,3,1,2,2,2,1,4,1,3,3,2,2]

private def v52 : List ℤ :=
  [3,2,0,2,2,3,0,0,4,3,3,0,4,2,4,0,1,1,2,1,3,1,2,0,1,1,3,4,3,3,2,4,3,0,2,0,0,1,3,2,4,3,4,4,3,0,2,0,4,4,4,1,3,4,1,1,3,0,2,1,2,3,3,1,1,4,1,3,2,4,0]

private def v53 : List ℤ :=
  [0,3,4,4,1,2,4,0,0,4,0,0,4,1,1,0,1,3,4,0,2,3,3,2,0,0,0,0,3,0,2,1,2,4,2,0,0,4,3,3,4,0,2,0,0,0,1,4,1,2,3,3,0,3,4,2,0,3,4,2,1,3,4,4,2,3,2,0,0,0,3]

private def v54 : List ℤ :=
  [3,1,2,2,4,4,0,3,4,0,0,3,1,1,1,0,1,2,2,0,2,2,4,1,0,0,4,3,0,1,2,1,3,3,1,2,4,1,2,3,1,4,4,2,1,4,1,4,1,3,3,4,1,2,4,2,0,2,3,2,2,1,0,1,4,4,2,4,3,0,3]

private def v55 : List ℤ :=
  [1,0,4,0,0,1,3,1,3,0,4,0,2,4,0,3,3,4,3,2,4,3,4,1,1,0,2,1,4,3,3,1,2,4,4,4,4,4,4,1,2,3,4,4,0,1,0,3,1,2,0,4,3,0,3,2,3,3,1,0,0,1,4,1,3,0,0,3,0,4,3]

private def v56 : List ℤ :=
  [0,1,2,1,0,0,1,1,3,1,0,4,1,0,2,0,1,1,2,4,0,0,4,2,0,1,3,2,2,4,3,2,2,0,3,4,1,1,0,2,1,2,3,2,2,0,3,0,0,3,3,0,1,1,2,4,4,0,1,1,1,2,4,4,4,4,2,4,4,1,3]

private def v57 : List ℤ :=
  [1,0,3,3,4,4,2,1,4,3,3,4,2,0,0,1,1,1,3,3,2,0,1,2,2,4,2,0,0,2,1,1,0,2,3,2,1,4,0,3,4,2,3,2,2,2,2,0,2,2,2,2,4,1,0,0,2,3,3,2,1,1,4,3,3,1,2,1,1,0,2]

private def v58 : List ℤ :=
  [2,3,1,0,4,0,0,0,4,4,2,1,0,0,0,1,3,3,2,0,3,2,3,4,1,3,3,2,3,0,1,2,3,4,0,3,2,4,4,2,0,3,2,0,1,1,2,2,2,1,2,3,0,2,0,3,1,3,4,2,3,2,4,0,0,4,0,4,1,0,3]

private def v59 : List ℤ :=
  [4,3,0,0,2,4,2,0,2,1,2,3,2,4,4,4,1,3,3,1,4,4,2,3,4,1,1,1,3,0,0,1,3,1,0,4,3,2,1,0,2,2,1,2,0,4,2,3,3,1,1,3,1,4,1,0,2,1,0,2,3,0,3,1,0,0,4,1,3,0,0]

private def v60 : List ℤ :=
  [1,1,3,3,0,0,4,3,1,4,4,3,4,2,0,4,1,4,4,0,4,3,2,4,1,4,4,0,2,0,2,4,1,3,0,2,0,3,4,2,0,0,0,1,3,2,1,0,1,1,0,2,3,2,2,1,2,4,2,3,4,4,0,0,3,1,1,3,1,2,4]

private def v61 : List ℤ :=
  [0,4,0,3,4,2,3,2,3,0,0,1,1,4,0,2,3,1,4,4,3,3,1,3,3,2,0,2,4,0,2,2,0,3,3,2,4,2,4,2,2,3,1,4,2,0,2,4,4,1,4,0,1,2,1,4,1,0,0,2,4,2,1,2,2,0,3,2,0,4,4]

private def v62 : List ℤ :=
  [2,4,3,3,2,1,0,3,1,4,0,2,1,2,4,2,1,1,0,2,4,4,2,3,1,1,2,4,4,3,2,1,0,1,2,4,1,2,3,1,3,1,1,4,4,3,3,0,1,2,2,4,2,3,2,0,4,0,1,2,3,3,1,3,2,4,3,2,2,4,1]

private def v63 : List ℤ :=
  [1,2,1,2,4,1,2,2,1,1,3,4,0,2,2,0,2,0,4,4,1,4,0,2,0,0,2,2,2,3,4,3,2,2,2,1,0,1,3,0,1,1,3,1,3,4,2,3,4,0,4,4,1,4,1,1,2,4,4,3,3,2,2,0,1,0,3,3,0,1,1]

private def v64 : List ℤ :=
  [4,3,0,2,4,0,1,3,3,0,3,3,3,4,2,4,0,4,4,1,0,1,3,3,4,0,2,1,4,2,1,1,2,0,0,1,4,2,0,1,0,1,2,4,0,1,3,4,2,3,0,4,0,1,4,1,0,0,4,1,0,1,0,4,4,1,0,3,4,3,1]

private def v65 : List ℤ :=
  [4,3,0,0,4,2,4,4,1,3,2,4,0,0,0,0,3,3,4,3,3,3,4,3,4,0,1,3,4,2,2,3,1,1,4,2,1,1,3,2,2,3,0,3,3,3,0,1,2,0,0,4,3,4,1,0,4,0,0,2,0,3,1,1,3,1,3,3,2,2,2]

private def v66 : List ℤ :=
  [0,1,2,1,4,0,2,3,2,0,2,4,2,2,2,1,3,2,4,3,0,3,0,4,2,3,3,0,2,0,0,0,0,1,2,1,0,4,2,3,4,0,0,1,3,2,4,0,4,0,2,0,2,2,2,1,2,2,4,3,0,4,1,2,0,1,1,0,0,4,0]

private def v67 : List ℤ :=
  [1,3,3,0,4,0,0,1,0,3,4,3,4,0,4,3,2,3,4,3,0,2,0,0,0,0,3,0,3,0,1,1,2,3,1,3,2,1,1,0,2,1,1,0,4,2,2,3,2,3,3,1,4,4,3,4,4,4,4,3,3,3,4,4,3,3,4,3,4,3,3]

private def v68 : List ℤ :=
  [2,3,2,4,3,1,0,0,3,0,2,1,2,4,2,2,2,1,1,0,0,2,3,0,4,1,0,1,1,1,0,2,2,1,2,3,2,3,1,3,3,1,2,1,4,4,1,4,0,1,2,0,1,2,4,0,3,4,4,3,0,0,3,2,2,0,3,0,3,1,1]

private def v69 : List ℤ :=
  [3,3,1,0,2,4,2,0,0,3,4,2,0,0,4,3,0,3,2,4,1,0,0,4,0,3,3,1,2,0,3,4,0,0,1,2,0,0,2,2,3,2,4,2,4,2,1,2,0,4,4,0,3,0,2,4,2,2,1,4,2,1,0,1,0,1,4,1,1,0,0]

private def v70 : List ℤ :=
  [2,3,2,0,1,3,0,4,3,3,2,4,3,3,0,4,3,1,0,4,3,3,2,1,4,0,4,4,0,3,0,1,1,1,4,0,1,2,1,0,2,0,2,4,2,2,0,0,1,4,2,2,1,3,1,1,1,0,0,3,0,3,1,1,3,3,3,2,0,0,2]

private def v71 : List ℤ :=
  [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private theorem step0 : orbit v0 1 = v1 := by decide +kernel

private theorem step1 : orbit v1 1 = v2 := by decide +kernel

private theorem step2 : orbit v2 1 = v3 := by decide +kernel

private theorem step3 : orbit v3 1 = v4 := by decide +kernel

private theorem step4 : orbit v4 1 = v5 := by decide +kernel

private theorem step5 : orbit v5 1 = v6 := by decide +kernel

private theorem step6 : orbit v6 1 = v7 := by decide +kernel

private theorem step7 : orbit v7 1 = v8 := by decide +kernel

private theorem step8 : orbit v8 1 = v9 := by decide +kernel

private theorem step9 : orbit v9 1 = v10 := by decide +kernel

private theorem step10 : orbit v10 1 = v11 := by decide +kernel

private theorem step11 : orbit v11 1 = v12 := by decide +kernel

private theorem step12 : orbit v12 1 = v13 := by decide +kernel

private theorem step13 : orbit v13 1 = v14 := by decide +kernel

private theorem step14 : orbit v14 1 = v15 := by decide +kernel

private theorem step15 : orbit v15 1 = v16 := by decide +kernel

private theorem step16 : orbit v16 1 = v17 := by decide +kernel

private theorem step17 : orbit v17 1 = v18 := by decide +kernel

private theorem step18 : orbit v18 1 = v19 := by decide +kernel

private theorem step19 : orbit v19 1 = v20 := by decide +kernel

private theorem step20 : orbit v20 1 = v21 := by decide +kernel

private theorem step21 : orbit v21 1 = v22 := by decide +kernel

private theorem step22 : orbit v22 1 = v23 := by decide +kernel

private theorem step23 : orbit v23 1 = v24 := by decide +kernel

private theorem step24 : orbit v24 1 = v25 := by decide +kernel

private theorem step25 : orbit v25 1 = v26 := by decide +kernel

private theorem step26 : orbit v26 1 = v27 := by decide +kernel

private theorem step27 : orbit v27 1 = v28 := by decide +kernel

private theorem step28 : orbit v28 1 = v29 := by decide +kernel

private theorem step29 : orbit v29 1 = v30 := by decide +kernel

private theorem step30 : orbit v30 1 = v31 := by decide +kernel

private theorem step31 : orbit v31 1 = v32 := by decide +kernel

private theorem step32 : orbit v32 1 = v33 := by decide +kernel

private theorem step33 : orbit v33 1 = v34 := by decide +kernel

private theorem step34 : orbit v34 1 = v35 := by decide +kernel

private theorem step35 : orbit v35 1 = v36 := by decide +kernel

private theorem step36 : orbit v36 1 = v37 := by decide +kernel

private theorem step37 : orbit v37 1 = v38 := by decide +kernel

private theorem step38 : orbit v38 1 = v39 := by decide +kernel

private theorem step39 : orbit v39 1 = v40 := by decide +kernel

private theorem step40 : orbit v40 1 = v41 := by decide +kernel

private theorem step41 : orbit v41 1 = v42 := by decide +kernel

private theorem step42 : orbit v42 1 = v43 := by decide +kernel

private theorem step43 : orbit v43 1 = v44 := by decide +kernel

private theorem step44 : orbit v44 1 = v45 := by decide +kernel

private theorem step45 : orbit v45 1 = v46 := by decide +kernel

private theorem step46 : orbit v46 1 = v47 := by decide +kernel

private theorem step47 : orbit v47 1 = v48 := by decide +kernel

private theorem step48 : orbit v48 1 = v49 := by decide +kernel

private theorem step49 : orbit v49 1 = v50 := by decide +kernel

private theorem step50 : orbit v50 1 = v51 := by decide +kernel

private theorem step51 : orbit v51 1 = v52 := by decide +kernel

private theorem step52 : orbit v52 1 = v53 := by decide +kernel

private theorem step53 : orbit v53 1 = v54 := by decide +kernel

private theorem step54 : orbit v54 1 = v55 := by decide +kernel

private theorem step55 : orbit v55 1 = v56 := by decide +kernel

private theorem step56 : orbit v56 1 = v57 := by decide +kernel

private theorem step57 : orbit v57 1 = v58 := by decide +kernel

private theorem step58 : orbit v58 1 = v59 := by decide +kernel

private theorem step59 : orbit v59 1 = v60 := by decide +kernel

private theorem step60 : orbit v60 1 = v61 := by decide +kernel

private theorem step61 : orbit v61 1 = v62 := by decide +kernel

private theorem step62 : orbit v62 1 = v63 := by decide +kernel

private theorem step63 : orbit v63 1 = v64 := by decide +kernel

private theorem step64 : orbit v64 1 = v65 := by decide +kernel

private theorem step65 : orbit v65 1 = v66 := by decide +kernel

private theorem step66 : orbit v66 1 = v67 := by decide +kernel

private theorem step67 : orbit v67 1 = v68 := by decide +kernel

private theorem step68 : orbit v68 1 = v69 := by decide +kernel

private theorem step69 : orbit v69 1 = v70 := by decide +kernel

private theorem step70 : orbit v70 1 = v71 := by decide +kernel


/-- Combine successive ranges of a single iteration. -/
private theorem joinSteps {v w : List ℤ} {i j : ℕ}
    (h : orbit v0 i = v) (e : orbit v j = w) : orbit v0 (i + j) = w := by
  rw [← e, ← h]
  clear e h
  induction j with
  | zero => rfl
  | succ j ih =>
    change reduce (spread (orbit v0 (i + j))) = reduce (spread (orbit (orbit v0 i) j))
    rw [ih]

/-- After 71 fifth powers the result is X, with zeros through degree 70. -/
theorem orbit_check : orbit [0,1] 71 = [0,1] ++ List.replicate 69 0 := by
  have h1 := step0
  have h2 := joinSteps h1 step1
  have h3 := joinSteps h2 step2
  have h4 := joinSteps h3 step3
  have h5 := joinSteps h4 step4
  have h6 := joinSteps h5 step5
  have h7 := joinSteps h6 step6
  have h8 := joinSteps h7 step7
  have h9 := joinSteps h8 step8
  have h10 := joinSteps h9 step9
  have h11 := joinSteps h10 step10
  have h12 := joinSteps h11 step11
  have h13 := joinSteps h12 step12
  have h14 := joinSteps h13 step13
  have h15 := joinSteps h14 step14
  have h16 := joinSteps h15 step15
  have h17 := joinSteps h16 step16
  have h18 := joinSteps h17 step17
  have h19 := joinSteps h18 step18
  have h20 := joinSteps h19 step19
  have h21 := joinSteps h20 step20
  have h22 := joinSteps h21 step21
  have h23 := joinSteps h22 step22
  have h24 := joinSteps h23 step23
  have h25 := joinSteps h24 step24
  have h26 := joinSteps h25 step25
  have h27 := joinSteps h26 step26
  have h28 := joinSteps h27 step27
  have h29 := joinSteps h28 step28
  have h30 := joinSteps h29 step29
  have h31 := joinSteps h30 step30
  have h32 := joinSteps h31 step31
  have h33 := joinSteps h32 step32
  have h34 := joinSteps h33 step33
  have h35 := joinSteps h34 step34
  have h36 := joinSteps h35 step35
  have h37 := joinSteps h36 step36
  have h38 := joinSteps h37 step37
  have h39 := joinSteps h38 step38
  have h40 := joinSteps h39 step39
  have h41 := joinSteps h40 step40
  have h42 := joinSteps h41 step41
  have h43 := joinSteps h42 step42
  have h44 := joinSteps h43 step43
  have h45 := joinSteps h44 step44
  have h46 := joinSteps h45 step45
  have h47 := joinSteps h46 step46
  have h48 := joinSteps h47 step47
  have h49 := joinSteps h48 step48
  have h50 := joinSteps h49 step49
  have h51 := joinSteps h50 step50
  have h52 := joinSteps h51 step51
  have h53 := joinSteps h52 step52
  have h54 := joinSteps h53 step53
  have h55 := joinSteps h54 step54
  have h56 := joinSteps h55 step55
  have h57 := joinSteps h56 step56
  have h58 := joinSteps h57 step57
  have h59 := joinSteps h58 step58
  have h60 := joinSteps h59 step59
  have h61 := joinSteps h60 step60
  have h62 := joinSteps h61 step61
  have h63 := joinSteps h62 step62
  have h64 := joinSteps h63 step63
  have h65 := joinSteps h64 step64
  have h66 := joinSteps h65 step65
  have h67 := joinSteps h66 step66
  have h68 := joinSteps h67 step67
  have h69 := joinSteps h68 step68
  have h70 := joinSteps h69 step69
  have h71 := joinSteps h70 step70
  exact h71

end LookAndSay.ConwayProof.ModFive

/-!
## Irreducibility over the rationals

An irreducible divisor over the field with five elements has degree dividing 71.
A direct test at the five residues excludes degree 1. Monicity then lets us
lift irreducibility to the integers and apply Gauss's lemma.
-/

open Polynomial
namespace LookAndSay.ConwayProof
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem value_zeros {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    value x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, value, ih, mul_zero, Int.cast_zero, add_zero]

private theorem fixed_by_frobenius {R : Type*} [CommRing R] [CharP R 5] (x : R)
    (hx : value x conway = 0) : x ^ 5 ^ 71 = x := by
  have h := ModFive.value_orbit x hx [0,1] 71
  rw [ModFive.orbit_check, value_append, value_zeros] at h
  simpa only [value, Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one, zero_add] using h.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem no_root_mod_five (x : ZMod 5) : ¬ (poly (ZMod 5)).IsRoot x := by
  have hc : ∀ n ∈ List.range 5, value (n : ZMod 5) conway ≠ 0 := by decide +kernel
  have h := hc x.val (List.mem_range.mpr (ZMod.val_lt x))
  rw [ZMod.natCast_zmod_val] at h
  rw [IsRoot.def, eval_poly]
  exact h

theorem irreducible_mod_five : Irreducible (poly (ZMod 5)) := by
  have hd := (poly_shape (ZMod 5)).2
  obtain ⟨g, hg, hgC⟩ := exists_irreducible_of_natDegree_pos
    (f := poly (ZMod 5)) (by rw [hd]; decide)
  let : Fact (Irreducible g) := ⟨hg⟩
  let : CharP (AdjoinRoot g) 5 := CharP.of_ringHom_of_ne_zero (AdjoinRoot.of g) 5 (by decide)
  have hroot : value (AdjoinRoot.root g) conway = 0 := by
    rw [← aeval_poly (R := ZMod 5), AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hgC
  have hf : g ∣ X ^ Nat.card (ZMod 5) ^ 71 - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X,
      Nat.card_eq_fintype_card, ZMod.card]
    exact sub_eq_zero.mpr (fixed_by_frobenius _ hroot)
  have hdeg := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hf
  rcases (Nat.dvd_prime (show Nat.Prime 71 by decide)).mp hdeg with h | h
  · obtain ⟨x,hx⟩ := exists_root_of_natDegree_eq_one h
    exact False.elim (no_root_mod_five x (hx.dvd hgC))
  · exact (associated_of_dvd_of_natDegree_le hgC (poly_shape _).1.ne_zero
      (by rw [hd,h])).irreducible hg

theorem irreducible_Q : Irreducible (poly ℚ) := by
  have hi : Irreducible (poly ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 5)) _ (poly_shape _).1
    rw [map_poly]
    exact irreducible_mod_five
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (poly_shape ℤ).1.isPrimitive).mp hi
  rw [map_poly] at h
  exact h

end LookAndSay.ConwayProof

/-!
## The minimal polynomial and the complete growth theorem
-/

open Filter Topology Polynomial
namespace LookAndSay.ConwayProof

/-- The original monic polynomial is the minimal polynomial over ℚ. -/
theorem conway_minpoly : minpoly ℚ conwayConstant = poly ℚ :=
  (minpoly.eq_of_irreducible_of_monic irreducible_Q conway_spec.1.2 (poly_shape ℚ).1).symm

/-- The algebraic degree of Conway's constant over ℚ is exactly 71. -/
theorem conway_degree : (minpoly ℚ conwayConstant).natDegree = 71 := by
  rw [conway_minpoly, (poly_shape ℚ).2]

/-- A single statement of the positive root characterization, the algebraic degree
and the limit for every nonempty seed other than 22. -/
theorem conway_growth :
    (∀ x : ℝ, (0 < x ∧ aeval x (poly ℚ) = 0) ↔ x = conwayConstant) ∧
    IsAlgebraic ℚ conwayConstant ∧
    (minpoly ℚ conwayConstant).natDegree = 71 ∧
    ∀ u : List ℕ, u ≠ [] → u ≠ [2,2] →
      Tendsto (fun n : ℕ => (len (n + 1) u : ℝ) / len n u) atTop (𝓝 conwayConstant) :=
  ⟨positive_root_iff, conway_algebraic, conway_degree, growth_tendsto_conway⟩

end LookAndSay.ConwayProof

/-!
## A numerical check on the same real number

The original day-2002 inequalities give a closed interval for the limit.
Degree 71 excludes either rational endpoint.
-/

open Filter Topology Polynomial
namespace LookAndSay.ConwayProof

theorem conway_ne_fraction (p q : ℕ) : conwayConstant ≠ (p : ℝ) / q := by
  intro he
  have hd : (minpoly ℚ conwayConstant).natDegree = 1 := by
    apply minpoly.natDegree_eq_one_iff.mpr
    refine ⟨(p : ℚ) / q, ?_⟩
    rw [map_div₀, map_natCast, map_natCast, ← he]
  rw [conway_degree] at hd
  contradiction

private theorem limit_between (p q : ℕ) (hq : 0 < q)
    (H : ∀ n ≥ 2002, p * len n [1] ≤ q * len (n+1) [1] ∧
      q * len (n+1) [1] ≤ (p+1) * len n [1]) :
    (p : ℝ) / q < conwayConstant ∧ conwayConstant < ((p + 1 : ℕ) : ℝ) / q := by
  have hL := growth_tendsto_conway [1] (by decide) (by decide)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · apply lt_of_le_of_ne _ (conway_ne_fraction p q).symm
    apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop 2002] with n hn
    rw [div_le_div_iff₀ hq' (length_pos [1] (by decide) n), mul_comm _ (q : ℝ)]
    exact_mod_cast (H n hn).1
  · apply lt_of_le_of_ne _ (conway_ne_fraction (p+1) q)
    apply le_of_tendsto hL
    filter_upwards [eventually_ge_atTop 2002] with n hn
    rw [div_le_div_iff₀ (length_pos [1] (by decide) n) hq', mul_comm _ (q : ℝ)]
    exact_mod_cast (H n hn).2

/-- Integer part followed by the first 100 decimal digits, truncated. -/
def first100 : ℕ :=
  13035772690342963912570991121525518907307025046594048757548613906285508878524615571268157668644252255

theorem conway_bounds_100 :
    (first100 : ℝ) / 10^100 < conwayConstant ∧ conwayConstant < (first100 + 1 : ℝ) / 10^100 := by
  have h := limit_between first100 (10^100) (by decide)
    (growth_100 [1] (by decide) (by decide))
  simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using h

end LookAndSay.ConwayProof

/-! ## Axiom checks

A change to the reported axioms of any of the following results fails the build.
-/

/-- info: 'LookAndSay.ConwayProof.positive_root_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.positive_root_iff

/-- info: 'LookAndSay.ConwayProof.growth_tendsto_conway' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.growth_tendsto_conway

/-- info: 'LookAndSay.ConwayProof.growth_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.growth_uniform

/-- info: 'LookAndSay.ConwayProof.irreducible_Q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.irreducible_Q

/-- info: 'LookAndSay.ConwayProof.conway_minpoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.conway_minpoly

/-- info: 'LookAndSay.ConwayProof.conway_degree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.conway_degree

/-- info: 'LookAndSay.ConwayProof.conway_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.conway_growth

/-- info: 'LookAndSay.ConwayProof.conway_bounds_100' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LookAndSay.ConwayProof.conway_bounds_100
