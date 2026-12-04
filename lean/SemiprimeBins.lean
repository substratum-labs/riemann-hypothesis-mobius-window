import Mathlib

example : (81 : ℚ) / 125 - 17 / 30 - (13 / 30) * (3 / 16) = 1 / 12000 := by
  norm_num

example : (3 : ℚ) / 16 = 2 * (3 / 32) := by
  norm_num

example : ((3 : ℚ) / 16) / ((1 - 3 / 16) * (3 / 32)) = 32 / 13 := by
  norm_num

example : (32 : ℚ) / 13 < 5 / 2 := by
  norm_num

example : (7 : ℚ) / 10 + 3 / 20 + (81 / 250 - 1) * (3 / 20 - 1 / 500) =
    11718 / 15625 := by
  norm_num

example : (11718 : ℚ) / 15625 < 3 / 4 := by
  norm_num

example : (81 : ℚ) / 125 - 16 / 25 = 1 / 125 := by
  norm_num

example : ((3 : ℚ) / 32) / (17 / 2000) > (11 / 4) ^ 2 := by
  norm_num
