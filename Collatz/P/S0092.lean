import Collatz.S.S0092
import Collatz.P.S0008
import Collatz.P.S0025
import Collatz.P.S0041
import Collatz.P.S0046

theorem Collatz.P.S0092 : Collatz.S.S0092 :=
  fun drops => Collatz.P.S0025 (Collatz.P.S0046 Collatz.P.S0041 drops) Collatz.P.S0008
