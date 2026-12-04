import Mathlib

example : (748 : ℚ) / 1000 = 7/10 + (148/1000)/2 + 13 * (148/1000 - 15/100) := by norm_num
example : (748 : ℚ) / 1000 = 7/10 + 14 * (15/100) - (27/2) * (152/1000) := by norm_num
example : (749 : ℚ) / 1000 = 7/10 + 15/100 - (148/1000)/2 - 27/1000 := by norm_num
example (p d r k : ℕ) : (p*d)^2*r*k = d^2*r*(p^2*k) := by ring
