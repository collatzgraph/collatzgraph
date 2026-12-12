import Collatz.S.S0179

theorem Collatz.P.S0179 : Collatz.S.S0179 := by
  intro sufficient verified bounded dichotomy allBounded
  have goal := sufficient verified (bounded.mpr allBounded)
  exact (dichotomy.1.mp goal).1
