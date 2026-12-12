import Collatz.S.S0189
import Collatz.Known.Sol.T001

theorem Collatz.P.S0189 : Collatz.S.S0189 :=
  fun goal => (Collatz.Loop.T001_proved.1.mp goal).1
