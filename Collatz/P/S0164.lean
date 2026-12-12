import Collatz.S.S0164
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0164 : Collatz.S.S0164 := by
  intro cst glide n k hn crossed first
  have before : ∀ j, j < k → n ≤ T^[j] n := by
    intro j hj
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 ^ j by positivity)
    rw [Loop.T003_proved.1 n j]
    exact (Nat.mul_le_mul_right n (first j hj)).trans (Nat.le_add_right _ _)
  obtain ⟨j, hj, drop⟩ := cst n k hn crossed
  have same : j = k := le_antisymm hj (le_of_not_gt fun lt => drop.not_ge (before j lt))
  subst j
  exact glide n k hn drop before
