import Mathlib

theorem d_partner (d r p k : ℕ) (h : p ∣ d) :
    (d / p)^2 * r * (p^2 * k) = d^2 * r * k := by
  calc
    _ = (d / p * p)^2 * r * k := by ring
    _ = _ := by rw [Nat.div_mul_cancel h]

theorem r_partner (d r p k : ℕ) (h : p ∣ r) :
    d^2 * (r / p) * (p * k) = d^2 * r * k := by
  calc
    _ = d^2 * (r / p * p) * k := by ring
    _ = _ := by rw [Nat.div_mul_cancel h]

example : (1481 / 10000 : ℚ) > 3 / 20 - 1 / 500 := by norm_num
example : (1081 / 20000 : ℚ) > 1 / 20 := by norm_num
example : (3 / 20 : ℚ) - 1 / 1000 - 1 / 10000 - 2 / 2500 =
    1481 / 10000 := by norm_num
example : ((1481 / 10000 : ℚ) - 1 / 25) / 2 = 1081 / 20000 := by norm_num

example {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) + (∑ i ∈ s, -f i) = 0 := by
  rw [← Finset.sum_add_distrib]
  simp
