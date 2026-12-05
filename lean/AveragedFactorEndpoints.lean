import Mathlib

theorem twoDistinctCutoffs {R : Type*} [CommRing R] (m oneSeq a c : R)
    (h : m * oneSeq = 1) :
    m * (1 - oneSeq*a) * (1 - oneSeq*c) =
      m - a - c + oneSeq*a*c := by
  calc
    _ = m - (m*oneSeq)*a - (m*oneSeq)*c + (m*oneSeq)*oneSeq*a*c := by ring
    _ = _ := by rw [h]; ring

example :
    (49_790 : ℚ)/1_000_000 - 1/1000 > 2*(20/1000 : ℚ) ∧
    (1 : ℚ)/10000^2 / (2/10^7) = 1/20 ∧
    (1 : ℚ)/10^9*(6000-900)^2 > 51/2000 ∧
    (2 : ℚ)/(3*10^7)*900^2 > 51/2000 ∧
    (31 : ℚ)/40 - 51/2000 = 1499/2000 := by norm_num
