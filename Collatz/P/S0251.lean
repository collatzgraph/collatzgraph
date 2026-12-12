import Collatz.S.S0251

open Collatz

/-- Apply the first-passage test one step before the first visit to 1.
A collision in that prefix would bring the visit forward. -/
theorem Collatz.P.S0251 : Collatz.S.S0251 := by
  intro passage n s hn hit first
  cases s with
  | zero =>
    simp only [oddCount, pow_zero, mul_one]
    omega
  | succ k =>
    have sep : ∀ i j : ℕ, i < j → j ≤ k → T^[i] n ≠ T^[j] n := by
      intro i j ij jk eq
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j ≤ k + 1 by omega)
      apply first (d + i) (by omega)
      rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply,
        show d + j = k + 1 by omega, hit]
    have prev : 2 ^ k < n * 3 ^ oddCount T n k := by
      by_contra! le
      exact first k (by omega) (passage n k hn sep le)
    have up : oddCount T n k ≤ oddCount T n (k+1) := by
      rw [oddCount]
      exact Nat.le_add_right _ _
    rw [pow_succ', mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left
      (prev.trans_le (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide) up)))
      (by decide)
