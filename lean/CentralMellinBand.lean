import Mathlib

example :
    ((11 : ℚ)/10)^2 + 4 = 521/100 ∧
    ((2 : ℚ)/3)^2 + 4 = 40/9 ∧
    (521 : ℚ)/100 * (40/9) < (16/3)^2 := by norm_num

example :
    (7 : ℚ)/10 + (3/20)*(1/6) + (9/50)*(1/3)^2 = 149/200 ∧
    (31 : ℚ)/40 - (9/50)*(1/2)^2 = 73/100 ∧
    (9 : ℚ)/50*(2/5)^2 = 18/625 ∧
    (31 : ℚ)/40 - 18/625 < 3/4 := by norm_num

theorem filterSplit (kernel filter : ℝ) :
    kernel = kernel * filter + kernel * (1 - filter) := by ring

example : (1 : ℚ)/80 / (347/1000) = 25/694 ∧ 1 - (25 : ℚ)/694 = 669/694 := by
  norm_num
