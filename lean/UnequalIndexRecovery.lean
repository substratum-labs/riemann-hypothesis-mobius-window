import Mathlib

example (C F beta E xiT xiL r x y : ℝ) (hE : E ≠ 0)
    (band : C+F+2*beta+2*E+xiT+xiL = 75/1000-r/2)
    (hx : x = (C-F-beta-xiT)/E) (hy : y = (2*E+beta+xiT+F-39/1000)/E) :
    x+2*y = 2-(3/1000+beta+xiL+r/2)/E := by
  rw [hx, hy]
  field_simp
  linarith

example (stepT stepL iT iL : ℕ) :
    (stepT*iT, stepL*iL) = ((stepL*iL, stepT*iT).2, (stepL*iL, stepT*iT).1) := by
  rfl

example (w gT gL : ℝ) : w*gT*gL+(1-w)*gL*gT = gT*gL := by ring

example (x y k : ℚ) (hx : x ≤ 1)
    (h : x + 2*y ≤ 1762/1000) (hk : k ≤ 43/100) :
    539/1000 ≤ 2-x-y-4/50 ∧ 53/100 ≤ 1-k-2/50 := by
  constructor <;> linarith

example :
    (2155/1000000 : ℚ)/(51/10000) < 43/100 ∧
    (8/100000 : ℚ)/(2/10000) < 43/100 ∧
    (2 : ℚ)*(53/100) > 105/100 := by norm_num

example :
    (30+123/10+127/10 : ℚ)/1000 + (5/2)*(8/1000) = 75/1000 ∧
    (700/1000 : ℚ) + 55/1000 > 3/4 := by norm_num

example : (3 : ℚ) * (1/9 + 1/6) < 1 ∧
    (11/1000 : ℚ) - 9/1000 > 8/100000 ∧
    ((123+127 : ℚ)/10000) + 12/1000 < 38/1000 := by
  norm_num
