import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

-- All variables in the exponent bounds are logarithms to base Y.
theorem adaptiveBaseExpense (u : ℝ) :
    (0.85 : ℝ) + 0.66*u - max (2*u) 0.1499 ≤ 0.749567 := by
  rcases le_total (2*u) (0.1499 : ℝ) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem adaptiveLowExpense (u : ℝ) :
    (0.85 : ℝ) + 2*(0.0248 + u/2) - u - max (2*u) 0.1499 ≤ 0.7497 := by
  have h : (0.1499 : ℝ) ≤ max (2*u) 0.1499 := le_max_right _ _
  linarith

theorem adaptiveHighExpense (u : ℝ) :
    (2.8 : ℝ) + 2*(-1.0252 + 14.5*u) - 29*u = 0.7496 := by linarith

private def quinticHeight (a : ℝ) :=
  min 0.97 (max 0.83 (max (0.5 + 62*a) (14.5 - 2563*a)))

theorem adaptiveHeightLower {a low high height : ℝ}
    (ha : low ≤ a) (hb : a ≤ high) (cap : height ≤ 0.97)
    (branch : height ≤ 0.83 ∨ height ≤ 0.5 + 62*low ∨ height ≤ 14.5 - 2563*high) :
    height ≤ quinticHeight a := by
  unfold quinticHeight
  apply le_min cap
  rcases branch with h | h | h
  · exact h.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    linarith

example (a : ℝ) (ha : 0.00525 ≤ a) (hb : a ≤ 0.00530) :
    (0.916 : ℝ) ≤ quinticHeight a := by
  apply adaptiveHeightLower ha hb
  · norm_num
  · right
    right
    norm_num

example :
    (0.85 : ℚ) + 0.97/20 - 0.1499 = 0.7486 ∧
    (0.749567 : ℚ) < 0.7497 ∧ (0.7496 : ℚ) < 0.7497 ∧ (0.7497 : ℚ) < 3/4 ∧
    (17 : ℚ)/30 + (13/30)*0.925 < 0.97 ∧
    (13.50 : ℚ) + 3.23 - 15.49 = 1.24 ∧
    (2 : ℚ)*24 < 2048*1.2/2 ∧
    (1 : ℚ)/(2500*0.006) = 1/15 ∧
    (1 : ℚ)/(2500*0.0053) = 4/53 := by norm_num
