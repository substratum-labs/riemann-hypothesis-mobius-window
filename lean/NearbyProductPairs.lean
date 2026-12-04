import Mathlib

open scoped BigOperators

example : (16 : ℚ)/25 - 5/8 - (3/8)*(7/200) = 3/1600 := by norm_num
example : (1 : ℚ)/20 * (1/100) > 1/2500 := by norm_num
example : (7 : ℚ)/10 + 3/20 - (17/25)*(3/20 - 1/500) = 9367/12500 := by norm_num
example : (9367 : ℚ)/12500 < 3/4 := by norm_num

example {ι : Type*} (pairs : Finset ι) (sign prime semiprime : ι → ℝ) :
    (∑ i ∈ pairs, sign i * prime i) +
      (∑ i ∈ pairs, (-sign i) * semiprime i) =
    ∑ i ∈ pairs, sign i * (prime i - semiprime i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
