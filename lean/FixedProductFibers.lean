import Mathlib

def smallPrimeWeight (slot : Fin 3) : ℤ :=
  if slot = 2 then 1 else -1

example :
    ∑ i : Fin 3, ∑ j : Fin 3,
      (if i = 2 ∧ j = 2 then 0 else smallPrimeWeight i * smallPrimeWeight j) = 0 := by
  simp [Fin.sum_univ_three, smallPrimeWeight]

example (b d : ℝ) (hb : 1 / 2 ≤ b) (hd : 1 / 2 ≤ d) :
    4 ≤ 2 * b + 2 * b + 2 * d + 2 * d := by linarith

example :
    (268 : ℚ)/10000 > 25335/1000000 ∧
    (202 : ℚ)/10000 > 20/1000 ∧
    ((268 + 202 : ℚ)/10000) > 40/1000 ∧
    ((210 + 202 : ℚ)/10000) > 25335/1000000 ∧
    ((202 + 70 : ℚ)/10000) > 25335/1000000 ∧
    ((210 - 268 - 70 : ℚ)/10000) < -1/1000 ∧
    ((202 + 70 - 268 : ℚ)/10000) > 0 ∧
    ((268 + 210 + 202 + 70 : ℚ)/10000) = 75/1000 := by norm_num

example :
    (2 : ℚ) / (6 * 10^7) * 900^2 > 51 / 2000 ∧
    (775 / 1000 : ℚ) + 1 / 10^8 - 20 * (19 / 10000) < 3 / 4 ∧
    (2 / 1000 : ℚ) + 75 / 1000000 + 8 / 100000 = 2155 / 1000000 := by
  norm_num

example {z q b : ℝ} (hq : 0 < q) (h : z = q * b) (s : ℝ)
    (upper : z < q * s) : b < s := by
  rw [h] at upper
  exact (mul_lt_mul_iff_of_pos_left hq).mp upper

example (onlyQ onlyR common : ℤ)
    (hq : onlyQ ^ 2 = 1) (hr : onlyR ^ 2 = 1) (hc : common ^ 2 = 1) :
    (onlyQ * onlyR * common) * (onlyQ * common) * (onlyR * common) = common := by
  calc
    _ = onlyQ ^ 2 * onlyR ^ 2 * common ^ 2 * common := by ring
    _ = common := by rw [hq, hr, hc]; ring

example : (775 / 1000 : ℚ) + 1 / 10^8 + 1 / 10^5
    - (3 / 2) * (17 / 1000) < 3 / 4 := by norm_num
