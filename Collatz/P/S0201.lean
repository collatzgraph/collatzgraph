import Collatz.S.S0201
import Collatz.P.S0200
import Collatz.P.S0185
import Collatz.P.S0094
import Collatz.Known.Sol.T001

theorem Collatz.P.S0201 : Collatz.S.S0201 :=
  fun finiteHeads noCycles =>
    Collatz.P.S0185 noCycles (Collatz.P.S0200 finiteHeads)
      Collatz.P.S0094 Collatz.Loop.T001_proved
