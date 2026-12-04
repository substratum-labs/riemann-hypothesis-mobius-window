import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem markEnd (n incoming exterior spare : ℝ) (hn : 0 ≤ n)
    (hi : incoming ≤ 2 * 13 * 64 * n)
    (he : exterior ≤ 2 * 6 * n)
    (hs : (16384 : ℝ) * (35/100) * (n/2) ≤ spare) :
    incoming + exterior ≤ spare := by linarith

theorem quarticEnd (n missedT missedB exterior spare : ℝ) (hn : 0 ≤ n)
    (ht : missedT ≤ 2 * 13 * 64 * n)
    (hb : missedB ≤ 2 * 6 * 32768 * n)
    (he : exterior ≤ 50 * n)
    (hs : (2097152 : ℝ) * (60/100) * (n/2) ≤ spare) :
    missedT + missedB + exterior ≤ spare := by linarith

theorem markComponent (lower tUpper incoming b exterior donors requests : ℝ)
    (hd : lower - tUpper - incoming ≤ donors)
    (hr : requests ≤ b + exterior)
    (hm : incoming + exterior ≤ lower - tUpper - b) :
    requests ≤ donors := by linarith

theorem quartetComponent (odd q t b usedT usedB fringeT fringeB exterior requests : ℝ)
    (ht : t - fringeT ≤ usedT) (hb : b - fringeB ≤ usedB)
    (hr : requests ≤ q - usedT - usedB + exterior)
    (hm : fringeT + fringeB + exterior ≤ odd - q + t) :
    requests ≤ odd - b := by linarith

theorem fifthEnd (n : ℝ) (hn : 0 ≤ n) :
    2 * 20 * n ≤ (2048 : ℝ) * (8/100) * (n/2) := by linarith

theorem signedPair (fd fe slope displacement bound : ℝ)
    (hd : 0 ≤ slope * displacement)
    (ht : |fe - fd - slope * displacement| ≤ bound) :
    fd - fe ≤ bound := by
  have hl := (abs_le.mp ht).1
  linarith

example :
    (83/100 : ℚ) - 17/30 - (13/30)*(3/5) = 1/300 ∧
    (2 : ℚ)/3 * (122/120) < 83/100 ∧
    (3 : ℚ)/16 < 19/100 ∧ (54 : ℚ)/100 < 55/100 ∧
    (39 : ℚ)/100 < 1-3/5 ∧
    (17/20 : ℚ) + (1499/10000)*(33/100-1) = 749567/1000000 ∧
    (749567 : ℚ)/1000000 < 3/4 := by norm_num

example :
    (2 : ℚ)*13*64 + 2*6 = 1676 ∧
    (2 : ℚ)*13*64 + 2*6*32768 + 2*25 = 394930 ∧
    (2048 : ℚ)*(8/100)/2 = 8192/100 ∧
    (1028 : ℚ)/100 + 336/100 - 1354/100 = 1/10 ∧
    (4 : ℚ)*(18/100) > 3/5 ∧
    (19 : ℚ)/100 < 1 - 4*(19/100) := by norm_num
