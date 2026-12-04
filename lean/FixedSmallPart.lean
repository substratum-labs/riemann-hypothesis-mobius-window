import Mathlib

example : (4 / 25 : ℚ) + 11 / 400 = 3 / 16 := by norm_num

example : (81 / 125 : ℚ) - 17 / 30 - (13 / 30) * (3 / 16) = 1 / 12000 := by
  norm_num

example : (1 / 2500 : ℚ) < (1 / 20) * (1 / 100) := by norm_num

example : (1 / 2500 : ℚ) < (1 / 20) * (4 / 25) := by norm_num

example :
    (7 / 10 : ℚ) + 3 / 20 + (81 / 125 / 2 - 1) * (3 / 20 - 1 / 500)
      = 11718 / 15625 := by
  norm_num

example : (11718 / 15625 : ℚ) < 3 / 4 := by norm_num

example (s : ℤ) : s * (-1) = -(s * ((-1) * (-1))) := by ring
