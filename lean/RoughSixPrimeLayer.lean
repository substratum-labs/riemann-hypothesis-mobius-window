import Mathlib

theorem sixPrimeResidual
    (n3 n4 n5 n6 old3 old5 d4 d5 d6 spare border : ℝ)
    (joint : old3 + old5 ≤ spare)
    (first : d4 ≥ n3 - old3 - border)
    (second : d5 ≤ n4 - d4 + border)
    (third : d6 ≥ n5 - old5 - d5 - border) :
    n6 - d6 ≤ n6 - n5 + n4 - n3 + spare + 3 * border := by
  linarith

theorem fifthPrimeResidual
    (n3 n4 n5 d4 d5 border : ℝ)
    (first : d4 ≤ n3 + border)
    (second : n4 - d4 - border ≤ d5) :
    n5 - d5 ≤ n5 - n4 + n3 + 2 * border := by
  linarith

example :
    (17 : ℚ)/30 + (13/30)*(74/100) < 111/125 ∧
    (74 : ℚ)/500 > 1 - 111/125 ∧
    1 - ((1 : ℚ) - 111/125)/(1/6) = 41/125 ∧
    (2 : ℚ)/15 < 41/125 ∧
    (7498668 : ℚ)/10000000 < 3/4 := by norm_num
