import Collatz.S.S0299
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0299 : Collatz.S.S0299 := by
  intro bound m p hm hp ret low
  have exists_cross : ∃ j : ℕ, 3 ^ oddCount T m j < 2 ^ j :=
    ⟨p, ((Loop.T003_proved.2 m p hm hp).mp ret).1⟩
  rcases bound m p (Nat.find exists_cross) hm hp ret low (Nat.find_spec exists_cross)
    (fun i hi => le_of_not_gt (Nat.find_min exists_cross hi)) with one | ⟨long, le, big⟩
  · exact Or.inl one
  · exact Or.inr ⟨lt_of_lt_of_le long le, lt_of_lt_of_le big (Nat.pow_le_pow_left le 15)⟩
