import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set

theorem curvatureZeroBetweenCritical {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hc : ContinuousOn (deriv g) (Icc a b))
    (ha : deriv g a = 0) (hb : deriv g b = 0) :
    ∃ c ∈ Ioo a b, deriv (deriv g) c = 0 :=
  exists_deriv_eq_zero hab hc (ha.trans hb.symm)

theorem favorableIncreasingPair {g : ℝ → ℝ} {d e : ℝ}
    (hde : d ≤ e) (hc : ContinuousOn g (Icc d e))
    (hd : DifferentiableOn ℝ g (interior (Icc d e)))
    (hp : ∀ t ∈ interior (Icc d e), 0 ≤ deriv g t) :
    g d - g e ≤ 0 := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc d e) hc hd hp
  exact sub_nonpos.mpr (hm ⟨le_rfl, hde⟩ ⟨hde, le_rfl⟩ hde)

theorem favorableDecreasingPair {g : ℝ → ℝ} {d e : ℝ}
    (hed : e ≤ d) (hc : ContinuousOn g (Icc e d))
    (hd : DifferentiableOn ℝ g (interior (Icc e d)))
    (hn : ∀ t ∈ interior (Icc e d), deriv g t ≤ 0) :
    g d - g e ≤ 0 := by
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc e d) hc hd hn
  exact sub_nonpos.mpr (hm ⟨le_rfl, hed⟩ ⟨hed, le_rfl⟩ hed)

theorem stationaryBoxExpense (u : ℝ) :
    (0.85 : ℝ) + 0.658*u - max (2*u) 0.1499 ≤ 0.7494171 := by
  rcases le_total (2*u) (0.1499 : ℝ) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

example :
    (3 : ℚ)*(443/500)-2 = 329/500 ∧
    (443 : ℚ)/500 - 17/30 - (13/30)*(73/100) = 3/1000 ∧
    (4 : ℚ)/5*(244/240) < 443/500 ∧
    (2403 : ℚ)/100 + 551/100 - 2303/100 = 651/100 ∧
    (2175 : ℚ)/100 + 502/100 - 2192/100 = 485/100 ∧
    (1980 : ℚ)/100 + 463/100 - 2058/100 = 385/100 ∧
    (7494171 : ℚ)/10000000 < 7497/10000 ∧
    (7497 : ℚ)/10000 < 3/4 := by norm_num
