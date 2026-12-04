import Mathlib

open scoped BigOperators

theorem coprimeMaskPrimePower (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1),
      ((-1 : ℤ) ^ i) * (if n - i ≤ 1 then 1 else 0)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h : (∑ i ∈ Finset.range n,
        (-1 : ℤ) ^ i * (if n.succ - i ≤ 1 then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hn : i < n := Finset.mem_range.mp hi
      have hi' : ¬ n.succ - i ≤ 1 := by omega
      simp [hi']
    rw [h]
    simp [pow_succ]

theorem splitOnePrimeOfSieve (inSieve : Bool) (muPrime : ℤ) :
    (if inSieve then muPrime else 0) + (if inSieve then 0 else muPrime) =
      muPrime := by
  cases inSieve <;> simp

example :
    (7 : ℚ)/10 + (1499/20000) - 400/10000 = 14699/20000 ∧
    (7 : ℚ)/10 + 3/40 - (1/20)/2 = 3/4 ∧
    (7 : ℚ)/10 + (3/20)/3 = 3/4 ∧
    (7 : ℚ)/10 + 14*(3/20) - 27*(19/250) = 187/250 := by norm_num
