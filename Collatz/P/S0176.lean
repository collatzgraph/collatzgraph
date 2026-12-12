import Collatz.S.S0176

theorem Collatz.P.S0176 : Collatz.S.S0176 := by
  intro weak finiteStopping dichotomy
  exact dichotomy.2.mpr fun n hn => (weak n hn).mp (finiteStopping n hn)
