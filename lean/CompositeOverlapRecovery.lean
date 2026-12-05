import Mathlib

example (C F beta E xiT xiL r x y : ℝ) (hE : E ≠ 0)
    (band : C+F+2*beta+2*E+xiT+xiL = 75/1000-r/2)
    (hx : x = (C-F-beta-xiT)/E) (hy : y = (2*E+beta+xiT+F-39/1000)/E) :
    x+2*y = 2-(3/1000+beta+xiL+r/2)/E := by
  rw [hx, hy]
  field_simp
  linarith

example : (76/100 : ℚ) - (8/100000)/(25/100000) = 44/100 ∧
    (347/1000 : ℚ) - 15/100 - 251/10000 - 1004/100000 = 16186/100000 ∧
    (16186/100000 : ℚ) > 15/100 ∧
    (2 - 1/50 : ℚ)* (1255/100000) < 2505/100000 := by norm_num

example (E beta r : ℚ) (hE : 2/10000 ≤ E) (hb : 0 ≤ beta)
    (h : 2*beta+2*E+r/2 ≤ 251/10000) :
    E+r ≤ 496/10000 := by
  linarith

example :
    (2 : ℚ)-4/3-(8/100000)/(15/100000)-4/100 > 9/100 ∧
    (347/1000 : ℚ)-15/100-251/10000-1255/100000 > 15/100 := by
  norm_num
