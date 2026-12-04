import Mathlib

theorem remainingRowLowerBound (block matched rest budget : ℝ)
    (decomp : block = matched + rest) (charged : matched ≤ budget) :
    block - budget ≤ rest := by
  linarith

example (zeta gamma power : ℝ) (hz : zeta < 0) (hg : 0 < gamma)
    (hp : 0 < power) :
    0 < zeta * (2 - (1/4 : ℝ)) * (1/4 - 1/2) * (1 - 1/4) *
      ((3/4 - 1/4)/(7 - 1/4)) * gamma * power / (1/4) := by
  have h : 0 < -zeta := neg_pos.mpr hz
  have nonzero : 0 < -zeta * gamma * power := mul_pos (mul_pos h hg) hp
  nlinarith only [nonzero]

example : (7 : ℚ)/10 + 3/40 - 3/4 = 1/40 ∧
    (3 : ℚ)/40 / (1/2500) - 1 = 373/2 := by norm_num
