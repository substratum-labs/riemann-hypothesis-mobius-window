import Mathlib

theorem upperFactorEnd {a c ell n Z : ℝ} (hc : 0 < c) (hl : 0 < ell)
    (hn : n = a * c * ell) :
    n ≤ Z * c * ell ↔ a ≤ Z := by
  rw [hn]
  constructor
  · intro h
    by_contra hza
    have hz : Z < a := lt_of_not_ge hza
    have ht := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hz hc) hl
    exact (not_lt_of_ge h) ht
  · intro h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) hl.le

theorem strictOrderEnd {a c ell n D : ℝ} (hc : 0 < c) (hl : 0 < ell)
    (hn : n = a * c * ell) :
    c * (c + D) * ell < n ↔ c + D < a := by
  rw [hn, mul_comm c (c + D)]
  constructor
  · intro h
    by_contra hca
    have ha : a ≤ c + D := le_of_not_gt hca
    have ht := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hc.le) hl.le
    exact (not_lt_of_ge ht) h
  · intro h
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hc) hl

example :
    (19 : ℚ)/500 + 119/10000 < 1/20 - 1/100000 ∧
    (7 : ℚ)/10 + (1/20 - 1/100000) + 1/10^8 < 3/4 ∧
    (3 : ℚ)/40 - 19/500 = 37/1000 ∧
    2*(37 : ℚ)/1000 < 3/40-1/20000 ∧
    (7 : ℚ)/10 + 37/1000 + 19/500 = 31/40 := by norm_num
