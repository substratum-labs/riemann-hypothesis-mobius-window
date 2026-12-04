import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem tripleEnd (n : ℝ) (hn : 0 ≤ n) :
    13 * (2 * n) ≤ 32 * (2 * (n / 2)) := by linarith

theorem quarticEnd (n missed exterior spare : ℝ) (hn : 0 ≤ n)
    (hm : missed ≤ 64 * 13 * (2 * n)) (he : exterior ≤ 25 * (2 * n))
    (hs : 8192 * ((3/5 : ℝ) * (n/2)) ≤ spare) :
    missed + exterior ≤ spare := by linarith

theorem component (odd whole triples used requests strip outside : ℝ)
    (hMargin : whole ≤ odd + triples - strip - outside)
    (hUsed : triples - strip ≤ used)
    (hRequests : requests ≤ whole - used + outside) :
    requests ≤ odd := by linarith

theorem signedPair (fd fe slope displacement bound : ℝ)
    (hd : 0 ≤ slope * displacement)
    (ht : |fe - fd - slope * displacement| ≤ bound) :
    fd - fe ≤ bound := by
  have hl := (abs_le.mp ht).1
  linarith

example : (83/100 : ℝ) - 17/30 - (13/30)*(3/5) = 1/300 := by norm_num
example : (17/20 : ℝ) + (1499/10000)*(33/100-1) = 749567/1000000 := by norm_num
example : (17/20 : ℝ) + (1/20)*(83/100) - 1499/10000 = 7416/10000 := by norm_num

example :
    (3 : ℚ)/4 * (123/120) < 83/100 ∧
    (39 : ℚ)/100 < 1 - 3/5 ∧
    (3 : ℚ)/16 < 19/100 ∧
    (1243 : ℚ)/100 - 1032/100 = 211/100 ∧
    (1408 : ℚ)/100 + 450/100 - 1788/100 = 7/10 ∧
    (749567 : ℚ)/1000000 < 3/4 := by norm_num
