import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum

private def expense (d : ℚ) : ℚ :=
  17/20 + (33/50)*d - max (2*d) (1499/10000)

theorem expense_max (d : ℚ) : expense d ≤ 749567/1000000 := by
  unfold expense
  rcases le_total (2*d) (1499/10000) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

theorem expense_attained : expense (1499/20000) = 749567/1000000 := by
  norm_num [expense, max_def]

example :
    (83 : ℚ)/100 - 17/30 - (13/30)*(3/5) = 1/300 ∧
    (39 : ℚ)/100 < 1 - 3/5 ∧
    (17 : ℚ)/20 + (1/20)*(83/100) - 1499/10000 = 7416/10000 ∧
    (7 : ℚ)/10 + (3/20)*14 - 27*(19/250) = 187/250 := by
  norm_num

theorem two_neighbor_capacity
    {left right donors : Type*} [Fintype left] [Fintype right] [Fintype donors]
    {mass demand slack errLeft errRight errReserve : ℝ}
    (hm : 0 ≤ mass)
    (hl : (Fintype.card left : ℝ) ≤ (demand + errLeft) * mass)
    (hr : (Fintype.card right : ℝ) ≤ (demand + errRight) * mass)
    (hd : (2*demand + slack - errReserve) * mass ≤ (Fintype.card donors : ℝ))
    (he : errLeft + errRight + errReserve ≤ slack) :
    Nonempty ((left ⊕ right) ↪ donors) := by
  have hmargin := mul_nonneg (sub_nonneg.mpr he) hm
  have h : (Fintype.card left : ℝ) + (Fintype.card right : ℝ) ≤
      (Fintype.card donors : ℝ) := by
    nlinarith only [hl, hr, hd, hmargin]
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_sum]
  exact_mod_cast h

example :
    ((1 : ℚ) + 9/80)/2 = 89/160 ∧
    (89 : ℚ)/160 < 14/25 ∧
    (3 : ℚ)/16 / 2 < 9/80 ∧
    (749567 : ℚ)/1000000 < 3/4 ∧
    (3461 : ℚ)/100 - 2*(1346/100-371/100+13/5) = 991/100 ∧
    (3041 : ℚ)/100 - 2*(1310/100-359/100+13/5) = 619/100 ∧
    (2705 : ℚ)/100 - 2*(1246/100-348/100+13/5) = 389/100 ∧
    (2430 : ℚ)/100 - 2*(1190/100-339/100+13/5) = 52/25 ∧
    (2173 : ℚ)/100 - 2*(1140/100-329/100+13/5) = 31/100 := by norm_num
