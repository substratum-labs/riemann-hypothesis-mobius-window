import Mathlib

theorem taggedSigns (a b r₁ r₂ : ℝ)
    (h₁ : r₁ ^ 2 = 1) (h₂ : r₂ ^ 2 = 1) :
    (r₁ * a) * (r₂ * b) * (r₁ * r₂) = a * b := by
  calc
    _ = a * b * (r₁ ^ 2 * r₂ ^ 2) := by ring
    _ = _ := by rw [h₁, h₂]; ring

theorem removeSignedBlock (block comp goal : ℝ) (hn : block ≤ 0) (hc : comp ≤ goal) :
    block + comp ≤ goal := by
  linarith

example :
    (3 : ℚ)/20 - 1/10000 = 1499/10000 ∧
    (7 : ℚ)/10 + 3/40 + 1/20000 = 15501/20000 ∧
    (15501 : ℚ)/20000 > 3/4 ∧
    (15 : ℚ)/4 < 4 ∧
    (3 : ℚ)/4 * 27 > 3 := by norm_num

example (a b g : ℝ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) :
    -(g * a * b) < 0 := by
  exact neg_neg_of_pos (mul_pos (mul_pos hg ha) hb)
