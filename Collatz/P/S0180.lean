import Collatz.S.S0180

theorem Collatz.P.S0180 : Collatz.S.S0180 := by
  intro weak n hn _ minimum k
  apply le_of_not_gt
  intro crossed
  obtain ⟨j, drop⟩ := (weak n hn).mp ⟨k, crossed⟩
  exact drop.not_ge (minimum j)
