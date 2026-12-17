import ConwayGrowth

/-!
# Check the statement against the original definitions

The type of `growth_from_original_data` uses the original `day` and `conway`
and standard mathlib operations. In particular it spells out the indexed sum
for the polynomial and the actual lengths of the two consecutive words.
-/

open Filter Topology Polynomial
namespace LookAndSay
open ConwayProof

private theorem eval_indexed {R : Type*} [CommRing R] (x : R) (s : List ℤ) :
    value x s = ∑ i ∈ Finset.range s.length, ((s[i]?.getD 0 : ℤ) : R) * x^i := by
  induction s with
  | nil => simp [value]
  | cons a s ih =>
    rw [value, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      pow_zero, mul_one]
    rw [add_comm]
    apply congrArg (· + (a : R))
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

theorem growth_from_original_data :
    ∃ L : ℝ,
      (∀ x : ℝ, (0 < x ∧
        (∑ i ∈ Finset.range 72, ((conway[i]?.getD 0 : ℤ) : ℝ) * x^i) = 0) ↔ x = L) ∧
      IsAlgebraic ℚ L ∧
      minpoly ℚ L =
        (∑ i ∈ Finset.range 72, C ((conway[i]?.getD 0 : ℤ) : ℚ) * X^i) ∧
      (minpoly ℚ L).natDegree = 71 ∧
      ∀ u : List ℕ, u ≠ [] → u ≠ [2,2] →
        Tendsto (fun n : ℕ => ((day (n+1) u).length : ℝ) / (day n u).length)
          atTop (𝓝 L) := by
  refine ⟨conwayConstant, ?_, conway_algebraic, ?_, conway_degree, growth_tendsto_conway⟩
  · intro x
    have h := positive_root_iff x
    rw [aeval_poly, eval_indexed, conway_shape.1] at h
    exact h
  · rw [conway_minpoly, poly, eval_indexed, conway_shape.1]
    simp only [C_eq_intCast]

#print axioms growth_from_original_data
#print axioms ConwayProof.growth_tendsto_conway
#print axioms ConwayProof.growth_uniform
#print axioms ConwayProof.positive_root_iff
#print axioms ConwayProof.irreducible_Q
#print axioms ConwayProof.conway_degree
#print axioms ConwayProof.conway_bounds_100

end LookAndSay
