import Collatz.S.S0188
import Collatz.Known.Sol.T003

open Collatz

theorem Collatz.P.S0188 : Collatz.S.S0188 := by
  intro short large m p hm hp cyc least
  by_cases h : m = 1
  · exact Or.inl h
  have hm2 : 2 ≤ m := by omega
  have cross := ((Loop.T003_proved.2 m p hm hp).mp cyc).1
  right
  constructor
  · by_contra! small
    obtain ⟨j, _, drop⟩ := short m p hm2 small cross
    exact drop.not_ge (least j)
  · by_contra! big
    obtain ⟨j, _, drop⟩ := large m p hm2 hp big cross
    exact drop.not_ge (least j)
