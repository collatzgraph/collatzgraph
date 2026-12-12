import Collatz.S.S0177
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0177 : Collatz.S.S0177 := by
  intro cst n hn
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, _, drop⟩ := cst n k hn hk
    exact ⟨j, drop⟩
  · rintro ⟨j, drop⟩
    have h : 2 ^ j * T^[j] n < 2 ^ j * n :=
      Nat.mul_lt_mul_of_pos_left drop (by positivity)
    rw [Loop.T003_affine n j] at h
    exact ⟨j, Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) h)⟩
