import Mathlib

theorem outerPhases (p q prodFreq ratioFreq height : ℝ) :
    prodFreq * (p + q) + ratioFreq * (q - p) - height * (p + q) / 2 =
      (prodFreq - ratioFreq - height / 2) * p +
      (prodFreq + ratioFreq - height / 2) * q := by ring

theorem outerLengths {U V e f d : ℝ}
    (he : e ≠ 0) (hf : f ≠ 0) (hd : d ≠ 0) :
    U / (e*d) * (V / (f*d)) = U*V / ((e*f)*d^2) := by
  field_simp

example :
    (347 : ℚ)/1000 - 51/1000 - 3/100 = 266/1000 ∧
    (1 : ℚ)/10 < 266/1000 ∧
    (31 : ℚ)/40 - 13/500 = 749/1000 ∧
    (31 : ℚ)/40 - 3/100 = 149/200 ∧
    (749 : ℚ)/1000 < 3/4 := by norm_num
