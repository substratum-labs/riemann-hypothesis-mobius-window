import Mathlib

open scoped BigOperators

example {α : Type*} (s : Finset α) (f : α → ℝ) (q : ℝ) (hq : q ≤ 0) :
    (∑ a ∈ s, ∑ b ∈ s, q * f a * f b) ≤ 0 := by
  calc
    (∑ a ∈ s, ∑ b ∈ s, q * f a * f b) =
        q * (∑ a ∈ s, f a) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two, mul_assoc]
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _)

example : (1 / 12 : ℚ) + 2 * (5 / 12) - 1 / 6 = 3 / 4 := by norm_num
example : (1 / 12 : ℚ) + 5 / 12 = 1 / 2 := by norm_num
example : (1 / 12 : ℚ) + 1 / 2 = 7 / 12 := by norm_num
