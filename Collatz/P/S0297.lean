import Collatz.S.S0297
import Collatz.P.S0022
import Collatz.P.S0008
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0297 : Collatz.S.S0297 := by
  intro m p k hm hp ret low cross before
  by_cases one : m = 1
  · exact Or.inl one
  have two : 2 ≤ m := by omega
  have long : 100000 < k := by
    by_contra! small
    obtain ⟨i, _, drop⟩ := Collatz.P.S0022 m k two small cross
    exact drop.not_ge (low i)
  have stop : k ≤ p :=
    le_of_not_gt fun lt => ((Loop.T003_proved.2 m p hm hp).mp ret).1.not_ge (before p lt)
  refine Or.inr ⟨long, stop, ?_⟩
  by_contra! big
  obtain ⟨i, _, drop⟩ := Collatz.P.S0008 m k two (by omega) big cross
  exact drop.not_ge (low i)
