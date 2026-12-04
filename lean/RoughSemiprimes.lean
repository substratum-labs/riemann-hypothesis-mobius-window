import Mathlib

theorem sieve_arithmetic :
    (16 / 25 : ℚ) / (3 / 16) = 256 / 75 ∧
    3 < (256 / 75 : ℚ) ∧ (256 / 75 : ℚ) < 4 ∧
    (2 / (16 / 25) : ℚ) * (1 + (256 / 75 - 3)^2 / 4) = 23461 / 7200 := by
  norm_num

theorem logarithm_thresholds :
    (68 / 25 : ℚ)^3 * (12 / 11) < (3 / 16) / (17 / 2000) ∧
    (11 / 4 : ℚ)^3 < ((3 / 16) - (17 / 2000)) / (17 / 2000) ∧
    (11 / 4 : ℚ)^5 < ((3 / 16) / (4 * (17 / 2000)))^3 := by
  norm_num

theorem exact_margin :
    (37 / 12 : ℚ)^2 / 2 - 37 / 12 - 5 / 6 + 733 / 2000 + 625 / 1944 -
      3 / 13 - 23461 / 7200 + 2 = 224707 / 6318000 ∧
    0 < (224707 / 6318000 : ℚ) := by
  norm_num

theorem quadratic_lower_bound (x : ℝ) (hx : 37 / 12 ≤ x) :
    (37 / 12 : ℝ)^2 / 2 - 37 / 12 ≤ x^2 / 2 - x := by
  have hleft : 0 ≤ x - 37 / 12 := sub_nonneg.mpr hx
  have hright : 0 ≤ x + 37 / 12 - 2 := by linarith
  nlinarith only [mul_nonneg hleft hright]
