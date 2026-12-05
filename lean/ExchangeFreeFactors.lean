import Mathlib

example (left right weight : ℝ) (partition : left + right = 1) :
    weight = weight * left + weight * right := by
  rw [← mul_add, partition, mul_one]

example (A j z n slack : ℝ) (hA : 0 ≤ A) (hj : 0 ≤ j)
    (factorization : n = A * j * z) (orientation : j ≤ slack * z) :
    A * j ^ 2 ≤ slack * n := by
  calc
    A * j ^ 2 = (A * j) * j := by ring
    _ ≤ (A * j) * (slack * z) :=
      mul_le_mul_of_nonneg_left orientation (mul_nonneg hA hj)
    _ = slack * n := by rw [factorization]; ring

example :
    (2 : ℚ) * (4979/100000) - 76/1000 = 2358/100000 ∧
    (7/10 : ℚ) + 4/100000 + 375/10000 + 249/20000 + 1/10^8 < 3/4 ∧
    (8/100000 : ℚ)^2 / (2/10^7) > 3/100 ∧
    (2 : ℚ)/(4*10^7)*900^2 > 51/2000 := by norm_num
