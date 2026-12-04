import Mathlib

open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

theorem fullGridFiniteReindex
    {ι κ : Type*} (tags : Finset ι) (points : Finset κ)
    (c : ι → ℝ) (v : ι → κ → ℝ) :
    (∑ k ∈ points, ∑ a ∈ tags, c a * v a k) =
      ∑ a ∈ tags, c a * (∑ k ∈ points, v a k) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.mul_sum]

theorem prime_power_prefix {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ j ∈ Finset.range n, μ (p ^ j)) = if n = 1 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | n
    · simp
    rw [moebius_apply_prime_pow hp (Nat.succ_ne_zero n)]
    rcases n with _ | n <;> simp

theorem gridCompensation (short added total : ℝ)
    (h : short + added = total) (ht : 0 < total) :
    added = -short + total ∧ -short < added := by
  constructor <;> linarith

example (E moment uniformDensity : ℝ)
    (hE : 0 < E) (hm : moment < 0) (hd : 0 < uniformDensity) :
    0 < -(E * moment * uniformDensity) := by
  exact neg_pos.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hE hm) hd)

example : (31 : ℚ)/40 - 3/4 = 1/40 ∧ (27 : ℚ)/4 > 3 := by norm_num
