import Mathlib

theorem shortFactorExpansion {R : Type*} [CommRing R] (a b c : R)
    (h : a * b = 1) :
    b * (1 - a * c)^2 = b - 2*c + a*c^2 := by
  calc
    _ = b - 2*(a*b)*c + a*(a*b)*c^2 := by ring
    _ = _ := by rw [h]; ring

example :
    (31 : ℚ)/40 - 51/2000 = 1499/2000 ∧
    (7 : ℚ)/10 + (1/20 - 1/100000) + 1/10^8 < 3/4 ∧
    (3 : ℚ)/40 + 1/1000 - (1/20 - 1/100000) = 2601/100000 := by norm_num
