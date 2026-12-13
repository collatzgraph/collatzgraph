import Collatz.S.S0298
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0298 : Collatz.S.S0298 := by
  intro short large m p k hm hp ret low cross before
  by_cases one : m = 1
  · exact Or.inl one
  have two : 2 ≤ m := by omega
  have long : 100000 < k := by
    by_contra! small
    obtain ⟨i, _, drop⟩ := short m k two small cross
    exact drop.not_ge (low i)
  refine Or.inr ⟨long, ?_, ?_⟩
  · exact le_of_not_gt fun lt => ((Loop.T003_proved.2 m p hm hp).mp ret).1.not_ge (before p lt)
  · by_contra! big
    obtain ⟨i, _, drop⟩ := large m k two (by omega) big cross
    exact drop.not_ge (low i)
