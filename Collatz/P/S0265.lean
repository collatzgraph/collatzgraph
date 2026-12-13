import Collatz.S.S0265

/-- At these heads S0002 supplies exactly the finite-time witness
that the exclusion principle S0263 requires. -/
theorem Collatz.P.S0265 : Collatz.S.S0265 := by
  intro finite exclude m k e odd large heavy bound below above
  exact (exclude m k e odd large (finite m (by omega)) heavy bound below above).elim
