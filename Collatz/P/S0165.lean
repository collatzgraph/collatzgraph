import Collatz.S.S0165
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0165 : Collatz.S.S0165 := by
  intro cst growth n k hn drop first
  apply growth n k hn
  · have h : 2 ^ k * T^[k] n < 2 ^ k * n :=
      Nat.mul_lt_mul_of_pos_left drop (by positivity)
    rw [Loop.T003_proved.1 n k] at h
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) h)
  · intro j hj
    apply le_of_not_gt
    intro crossed
    obtain ⟨i, hi, lower⟩ := cst n j hn crossed
    exact lower.not_ge (first i (lt_of_le_of_lt hi hj))
