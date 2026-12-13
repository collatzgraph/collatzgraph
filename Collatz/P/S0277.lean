import Collatz.S.S0277

theorem Collatz.P.S0277 : Collatz.S.S0277 := by
  intro late cst n j hn cross up
  obtain ⟨i, ij, down⟩ := cst n j hn.le cross
  exact le_of_not_gt fun big => up.not_gt (late n i j big ij down cross)
